package familyblob

import (
	"bytes"
	"compress/flate"
	"crypto/sha256"
	"encoding/binary"
	"errors"
	"fmt"
	"io"
	"maps"
	"os"
	"slices"
	"strings"

	"google.golang.org/protobuf/proto"

	"github.com/euc-ai/xugo/prover/proof"
	"github.com/euc-ai/xugo/prover/solver/refuter"
)

// ProofPath names the on-demand kernel programs for the embedded CNF file.
func ProofPath(path string) string { return strings.TrimSuffix(path, ".cnf.pb") + ".proof.pb" }

var stable = proto.MarshalOptions{Deterministic: true}

// memberDigest covers only what the member recorded, including the actual
// certificates and plans it names. Exact-key aliases accelerate lookup
// and can be added by an unrelated member without changing any proof.
func memberDigest(c *proof.CNFCache, name string) []byte {
	row := c.MemberRows[name]
	// A definition can have declared edges and no recorded inputs. Bind
	// absence explicitly so measuring it later invalidates this program.
	marked := slices.Contains(c.RecordedMembers, name)
	if row == nil && !marked && c.MemberCapabilities[name] == nil && c.MemberDeps[name] == nil && c.MemberUnfolds[name] == nil {
		sum := sha256.Sum256([]byte("unmeasured definition"))
		return sum[:]
	}
	if row == nil || c.MemberCapabilities[name] == nil || !marked {
		return nil
	}
	part := &proof.CNFCache{
		MemberRows:         map[string]*proof.RowList{name: row},
		MemberCapabilities: map[string]*proof.CapabilityList{name: c.MemberCapabilities[name]},
		Entries:            make(map[string]*refuter.CNFRefuteProofProto),
		Plans:              make(map[string]*proof.ByConditionPlanProto),
	}
	if v := c.MemberDeps[name]; v != nil {
		part.MemberDeps = map[string]*proof.EntryList{name: v}
	}
	if v := c.MemberUnfolds[name]; v != nil {
		part.MemberUnfolds = map[string]*proof.EntryList{name: v}
	}
	for _, k := range row.Certificates {
		if c.Entries[k] == nil {
			return nil
		}
		part.Entries[k] = c.Entries[k]
	}
	for _, k := range row.Plans {
		if c.Plans[k] == nil {
			return nil
		}
		part.Plans[k] = c.Plans[k]
	}
	b, err := stable.Marshal(part)
	if err != nil {
		panic(err)
	}
	sum := sha256.Sum256(b)
	return sum[:]
}

// maxProgram bounds what Unpack allocates for a row that states its
// own length.
const maxProgram = 1 << 30

// pack is a kernel program as a row stores it: its length, then its
// DEFLATE stream.
func pack(program []byte) []byte {
	var out bytes.Buffer
	out.Write(binary.AppendUvarint(nil, uint64(len(program))))
	w, err := flate.NewWriter(&out, flate.BestCompression)
	if err != nil {
		panic(err)
	}
	if _, err := w.Write(program); err != nil {
		panic(err)
	}
	if err := w.Close(); err != nil {
		panic(err)
	}
	return out.Bytes()
}

// Unpack returns the row's kernel program. The stream must hold the
// stated length and nothing more.
func (p *MemberProof) Unpack() ([]byte, error) {
	n, read := binary.Uvarint(p.Program)
	if read <= 0 || n > maxProgram {
		return nil, fmt.Errorf("a kernel program of no stated length")
	}
	r := flate.NewReader(bytes.NewReader(p.Program[read:]))
	program := make([]byte, n)
	if _, err := io.ReadFull(r, program); err != nil {
		return nil, fmt.Errorf("a kernel program shorter than the %d bytes it states: %w", n, err)
	}
	if more, err := r.Read(make([]byte, 1)); more != 0 || err != io.EOF {
		return nil, fmt.Errorf("a kernel program longer than the %d bytes it states", n)
	}
	return program, nil
}

// checksum detects damaged rows independently of the current CNF. Trust
// in the theorem comes from replaying the program through the kernel.
// A row with no source digest has the checksum of its other fields
// alone. A source digest is hashed over that sum.
func (p *MemberProof) checksum(name string) []byte {
	h := sha256.New()
	fmt.Fprintf(h, "%q %q %d ", name, p.Key, p.Roots)
	h.Write(p.CnfDigest)
	h.Write(p.Program)
	sum := h.Sum(nil)
	if len(p.SourceDigest) == 0 {
		return sum
	}
	h.Reset()
	h.Write(sum)
	h.Write([]byte(" source "))
	h.Write(p.SourceDigest)
	return h.Sum(nil)
}

// Put stores the program a source build of the member produced, packed.
// source is the SHA-256 digest of the Go source that was built, or nil
// for a program no source digest is known for. Check does not read it: a
// reader that holds the source compares the row's SourceDigest with it.
// A row that already says all of this is left as it is, whatever bytes
// packing the program again would give.
func (f *FamilyProofs) Put(c *proof.CNFCache, name, key string, roots int, data, source []byte) error {
	p := &MemberProof{Key: key, Roots: uint32(roots), CnfDigest: memberDigest(c, name), SourceDigest: source}
	if len(p.CnfDigest) == 0 || key == "" || roots < 1 || int(p.Roots) != roots || len(data) == 0 {
		return fmt.Errorf("%s: incomplete CNF record or proof", name)
	}
	if len(source) != 0 && len(source) != sha256.Size {
		return fmt.Errorf("%s: a source digest of %d bytes, want %d", name, len(source), sha256.Size)
	}
	if old := f.Members[name]; old != nil && old.Key == key && old.Roots == p.Roots &&
		bytes.Equal(old.CnfDigest, p.CnfDigest) && bytes.Equal(old.SourceDigest, source) {
		if stored, err := old.Unpack(); err == nil && bytes.Equal(stored, data) {
			return nil
		}
	}
	p.Program = pack(data)
	p.Checksum = p.checksum(name)
	if f.Members == nil {
		f.Members = make(map[string]*MemberProof)
	}
	f.Members[name] = p
	return nil
}

func (f *FamilyProofs) Check(c *proof.CNFCache, name, key string) error {
	p := f.Members[name]
	if p == nil || p.Key != key || !bytes.Equal(p.CnfDigest, memberDigest(c, name)) {
		return fmt.Errorf("%s: missing or stale kernel certificate, record this member", name)
	}
	return nil
}

// Prune invalidates exactly the rows whose CNF inputs changed or disappeared.
func (f *FamilyProofs) Prune(c *proof.CNFCache) (removed []string) {
	for name, p := range f.Members {
		if !bytes.Equal(p.CnfDigest, memberDigest(c, name)) {
			delete(f.Members, name)
			removed = append(removed, name)
		}
	}
	slices.Sort(removed)
	return removed
}

func (f *FamilyProofs) Encode() ([]byte, error) { return stable.Marshal(f) }

func DecodeProofs(data []byte) (*FamilyProofs, error) {
	f := new(FamilyProofs)
	if err := proto.Unmarshal(data, f); err != nil {
		return nil, err
	}
	for _, name := range slices.Sorted(maps.Keys(f.Members)) {
		p := f.Members[name]
		if name == "" || p == nil || p.Key == "" || p.Roots == 0 || len(p.Program) == 0 ||
			len(p.CnfDigest) != sha256.Size || len(p.SourceDigest) != 0 && len(p.SourceDigest) != sha256.Size ||
			!bytes.Equal(p.Checksum, p.checksum(name)) {
			return nil, fmt.Errorf("%s: damaged kernel certificate", name)
		}
	}
	return f, nil
}

// ReadProofs accepts an absent companion during incremental recording.
func ReadProofs(path string) ([]byte, error) {
	b, err := os.ReadFile(ProofPath(path))
	if errors.Is(err, os.ErrNotExist) {
		return nil, nil
	}
	if err == nil && len(b) == 0 {
		return nil, fmt.Errorf("%s: empty kernel certificate file", ProofPath(path))
	}
	return b, err
}

type Files struct {
	CNF, Proofs []byte
}

// WriteFiles requires the directory lock. Publish the embedded CNF last.
// Restore the companion if publication fails. Readers check the row
// binding even after an interrupted write between the two renames.
func WriteFiles(path string, before, after Files) error {
	changed := !bytes.Equal(before.Proofs, after.Proofs)
	save := func(data []byte) error {
		if len(data) == 0 {
			err := os.Remove(ProofPath(path))
			if errors.Is(err, os.ErrNotExist) {
				return nil
			}
			return err
		}
		return Write(ProofPath(path), data)
	}
	if changed {
		if err := save(after.Proofs); err != nil {
			return err
		}
	}
	if before.CNF == nil || !bytes.Equal(before.CNF, after.CNF) {
		if err := Write(path, after.CNF); err != nil {
			if changed {
				return errors.Join(err, save(before.Proofs))
			}
			return err
		}
	}
	return nil
}
