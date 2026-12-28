package familyblob

import (
	"bytes"
	"compress/flate"
	"crypto/sha256"
	"encoding/binary"
	"fmt"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"

	"github.com/euc-ai/xugo/prover/proof"
	"github.com/euc-ai/xugo/prover/solver/refuter"
)

func fixture() *proof.CNFCache {
	return &proof.CNFCache{
		RecordedMembers:    []string{"a", "b"},
		MemberCapabilities: map[string]*proof.CapabilityList{"a": {}, "b": {}},
		MemberRows:         map[string]*proof.RowList{"a": {Certificates: []string{"c"}, Plans: []string{"p"}}, "b": {}},
		MemberDeps:         map[string]*proof.EntryList{"a": {Names: []string{"d"}}},
		MemberUnfolds:      map[string]*proof.EntryList{"a": {}},
		Entries:            map[string]*refuter.CNFRefuteProofProto{"c": {}},
		Plans:              map[string]*proof.ByConditionPlanProto{"p": {}},
	}
}

func programs(t *testing.T, names ...string) []byte {
	t.Helper()
	c := fixture()
	rows := new(FamilyProofs)
	for _, name := range names {
		if err := rows.Put(c, name, "key", 2, []byte("proof of "+name), nil); err != nil {
			t.Fatal(err)
		}
	}
	b, err := rows.Encode()
	if err != nil {
		t.Fatal(err)
	}
	return b
}

func TestFamilyProofs(t *testing.T) {
	raw := programs(t, "b", "a")
	if !bytes.Equal(raw, programs(t, "a", "b", "a")) {
		t.Fatal("order or duplicate changed the recording")
	}
	f, err := DecodeProofs(raw)
	if err != nil {
		t.Fatal(err)
	}
	c := fixture()
	c.ExactKeys = map[string]string{"alias": "c"}
	if err := f.Check(c, "a", "key"); err != nil {
		t.Fatal(err)
	}
	if f.Check(c, "a", "different") == nil || f.Check(c, "other", "key") == nil {
		t.Fatal("missing or stale proof accepted")
	}
	for _, change := range []func(*proof.CNFCache){
		func(c *proof.CNFCache) { delete(c.MemberRows, "a") },
		func(c *proof.CNFCache) { delete(c.Entries, "c") },
		func(c *proof.CNFCache) { delete(c.MemberUnfolds, "a") },
		func(c *proof.CNFCache) { c.MemberDeps["a"].Names = nil },
		func(c *proof.CNFCache) { c.MemberCapabilities["a"].Names = []string{"arith"} },
		func(c *proof.CNFCache) { c.Plans["p"].ConditionedGoalKey = "another" },
		func(c *proof.CNFCache) { c.RecordedMembers = []string{"b"} },
	} {
		c := fixture()
		change(c)
		f, err := DecodeProofs(raw)
		if err != nil {
			t.Fatal(err)
		}
		if f.Check(c, "a", "key") == nil {
			t.Fatal("stale record accepted")
		}
		if got := f.Prune(c); !slices.Equal(got, []string{"a"}) {
			t.Fatalf("pruned %v", got)
		}
		b, err := f.Encode()
		if err != nil || !bytes.Equal(b, programs(t, "b")) {
			t.Fatal("unrelated proof changed")
		}
	}
	f.Members["a"].Program[0] ^= 1
	b, err := f.Encode()
	if err != nil {
		t.Fatal(err)
	}
	if _, err := DecodeProofs(b); err == nil {
		t.Fatal("accepted damaged program")
	}
}

// TestPackedProgram: a row holds its program packed, and Unpack gives
// the program back. A stream shorter or longer than the length it
// states is refused, and so is a row that states none. Putting what a
// row already says leaves the row as it is.
func TestPackedProgram(t *testing.T) {
	c := fixture()
	program := bytes.Repeat([]byte("an instruction and its operands "), 400)
	rows := new(FamilyProofs)
	if err := rows.Put(c, "a", "key", 2, program, nil); err != nil {
		t.Fatal(err)
	}
	row := rows.Members["a"]
	if len(row.Program) >= len(program)/4 {
		t.Fatalf("a program of %d bytes is stored in %d", len(program), len(row.Program))
	}
	if got, err := row.Unpack(); err != nil || !bytes.Equal(got, program) {
		t.Fatalf("unpacked %d bytes, %v", len(got), err)
	}
	stream := row.Program[len(binary.AppendUvarint(nil, uint64(len(program)))):]
	for wanted, stored := range map[string][]byte{
		"no stated length": nil,
		"shorter":          append(binary.AppendUvarint(nil, uint64(len(program)+1)), stream...),
		"longer":           append(binary.AppendUvarint(nil, uint64(len(program)-1)), stream...),
		"shorter than":     row.Program[:len(row.Program)-3],
	} {
		_, err := (&MemberProof{Program: stored}).Unpack()
		if err == nil || !strings.Contains(err.Error(), wanted) {
			t.Fatalf("%s: %v", wanted, err)
		}
	}

	// A row packed by other means is kept while it says the same.
	other := binary.AppendUvarint(nil, uint64(len(program)))
	var buf bytes.Buffer
	w, err := flate.NewWriter(&buf, flate.NoCompression)
	if err != nil {
		t.Fatal(err)
	}
	w.Write(program)
	w.Close()
	row.Program = append(other, buf.Bytes()...)
	row.Checksum = row.checksum("a")
	if err := rows.Put(c, "a", "key", 2, program, nil); err != nil || rows.Members["a"] != row {
		t.Fatalf("an unchanged row was replaced, %v", err)
	}
	if err := rows.Put(c, "a", "key", 2, append(program, 0), nil); err != nil || rows.Members["a"] == row {
		t.Fatalf("a changed program left the row, %v", err)
	}
}

// TestSourceDigestInChecksum: a row without a source digest has the
// checksum of its other fields alone, so a stored row that carries
// none decodes. A digest moves the checksum, is kept by Encode,
// DecodeProofs and Prune, and a row whose digest was damaged is
// refused.
func TestSourceDigestInChecksum(t *testing.T) {
	c := fixture()
	program := []byte("proof of a")
	plain := new(FamilyProofs)
	if err := plain.Put(c, "a", "key", 2, program, nil); err != nil {
		t.Fatal(err)
	}
	h := sha256.New()
	fmt.Fprintf(h, "%q %q %d ", "a", "key", 2)
	h.Write(memberDigest(c, "a"))
	h.Write(pack(program))
	if !bytes.Equal(plain.Members["a"].Checksum, h.Sum(nil)) {
		t.Fatal("the checksum of a row without a source digest changed")
	}
	if plain.Members["a"].SourceDigest != nil {
		t.Fatal("a row no digest was given for carries one")
	}

	source := sha256.Sum256([]byte("source"))
	stamped := new(FamilyProofs)
	if err := stamped.Put(c, "a", "key", 2, program, source[:]); err != nil {
		t.Fatal(err)
	}
	if bytes.Equal(stamped.Members["a"].Checksum, plain.Members["a"].Checksum) {
		t.Fatal("a source digest left the checksum as it was")
	}
	other := sha256.Sum256([]byte("another source"))
	moved := new(FamilyProofs)
	if err := moved.Put(c, "a", "key", 2, program, other[:]); err != nil {
		t.Fatal(err)
	}
	if bytes.Equal(moved.Members["a"].Checksum, stamped.Members["a"].Checksum) {
		t.Fatal("two source digests have one checksum")
	}
	if err := stamped.Put(c, "b", "key", 2, program, source[:5]); err == nil {
		t.Fatal("accepted a truncated source digest")
	}

	raw, err := stamped.Encode()
	if err != nil {
		t.Fatal(err)
	}
	f, err := DecodeProofs(raw)
	if err != nil {
		t.Fatal(err)
	}
	if err := f.Check(c, "a", "key"); err != nil {
		t.Fatal(err)
	}
	if removed := f.Prune(c); len(removed) != 0 || !bytes.Equal(f.Members["a"].SourceDigest, source[:]) {
		t.Fatalf("pruned %v, source digest %x", removed, f.Members["a"].SourceDigest)
	}
	for _, damage := range []func(*MemberProof){
		func(p *MemberProof) { p.SourceDigest[0] ^= 1 },
		func(p *MemberProof) { p.SourceDigest = nil },
		func(p *MemberProof) { p.SourceDigest = p.SourceDigest[:5] },
	} {
		f, err := DecodeProofs(raw)
		if err != nil {
			t.Fatal(err)
		}
		damage(f.Members["a"])
		b, err := f.Encode()
		if err != nil {
			t.Fatal(err)
		}
		if _, err := DecodeProofs(b); err == nil {
			t.Fatal("accepted a row whose source digest was damaged")
		}
	}
}

func TestPublishFamilyFiles(t *testing.T) {
	dir := t.TempDir()
	path := filepath.Join(dir, "a.cnf.pb")
	before := Files{CNF: []byte("cnf"), Proofs: programs(t, "a")}
	if err := WriteFiles(path, Files{}, before); err != nil {
		t.Fatal(err)
	}
	info, err := os.Stat(path)
	if err != nil {
		t.Fatal(err)
	}
	after := Files{CNF: before.CNF, Proofs: programs(t, "a", "b")}
	if err := WriteFiles(path, before, after); err != nil {
		t.Fatal(err)
	}
	now, err := os.Stat(path)
	if err != nil || !os.SameFile(info, now) {
		t.Fatal("rewrote identical CNF")
	}
	// A directory at the CNF path forces the second rename to fail.
	if err := os.Rename(path, path+".saved"); err != nil {
		t.Fatal(err)
	}
	if err := os.Mkdir(path, 0755); err != nil {
		t.Fatal(err)
	}
	if err := WriteFiles(path, after, Files{CNF: []byte("new")}); err == nil {
		t.Fatal("rename succeeded")
	}
	if b, err := ReadProofs(path); err != nil || !bytes.Equal(b, after.Proofs) {
		t.Fatal("failed to restore proof file")
	}
}
