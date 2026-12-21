package familyblob

import (
	"bytes"
	"os"
	"path/filepath"
	"slices"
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
		if err := rows.Put(c, name, "key", 2, []byte("proof of "+name)); err != nil {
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
