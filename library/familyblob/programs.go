package familyblob

import (
	"bytes"
	"crypto/sha256"
	"errors"
	"fmt"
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

// checksum detects damaged rows independently of the current CNF. Trust
// in the theorem comes from replaying the program through the kernel.
func (p *MemberProof) checksum(name string) []byte {
	h := sha256.New()
	fmt.Fprintf(h, "%q %q %d ", name, p.Key, p.Roots)
	h.Write(p.CnfDigest)
	h.Write(p.Program)
	return h.Sum(nil)
}

func (f *FamilyProofs) Put(c *proof.CNFCache, name, key string, roots int, data []byte) error {
	p := &MemberProof{Key: key, Roots: uint32(roots), Program: data, CnfDigest: memberDigest(c, name)}
	if len(p.CnfDigest) == 0 || key == "" || roots < 1 || int(p.Roots) != roots || len(data) == 0 {
		return fmt.Errorf("%s: incomplete CNF record or proof", name)
	}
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
			len(p.CnfDigest) != sha256.Size || !bytes.Equal(p.Checksum, p.checksum(name)) {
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
