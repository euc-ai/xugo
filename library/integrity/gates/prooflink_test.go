package gates

import (
	"crypto/sha256"
	"encoding/json"
	"flag"
	"fmt"
	"maps"
	"os"
	"os/exec"
	"path/filepath"
	"slices"
	"testing"
	"time"

	"github.com/euc-ai/xugo/core"
	"github.com/euc-ai/xugo/library/integrity/manifest"
	"github.com/euc-ai/xugo/library/integrity/policy"
	"github.com/euc-ai/xugo/library/internal/prooflink"
	"github.com/euc-ai/xugo/library/internal/replayplan"
	"github.com/euc-ai/xugo/library/registry"
)

var (
	planOutput      = flag.String("replay-plan", "", "write the advisory source check plan")
	replayOverlay   = flag.String("prooflink", "", "declaration overlay from library/cmd/prooflink")
	workerMiB       = flag.Int("prooflink-mib", 18, "target MiB of restored Go source per source worker")
	indexPath       = flag.String("prooflink-index", "", "coordinator inventory for this family child")
	indexDigest     = flag.String("prooflink-digest", "", "expected registry digest for this family child")
	inventoryOutput = flag.String("prooflink-inventory", "", "write this binary's registry inventory for the source check coordinator")
)

// The digest compares native registrations, including the original
// statement and declaration order. It never participates in a force.
// Omitted names the precise change of availability expected in a worker.
type linkInventory struct {
	Plan    *replayplan.Plan `json:",omitempty"`
	Digest  string
	Omitted map[string]string // entry name to family directory
	Stated  []core.PropKey    // alpha keys in registration order
}

func linkedInventory(t *testing.T, verifyKeys bool) linkInventory {
	t.Helper()
	graph, err := manifest.Build()
	if err != nil {
		t.Fatal(err)
	}
	if got := manifest.PolicyDigest(graph); got != policy.Digest {
		t.Fatalf("stale proof policy: got %s, want %s", got, policy.Digest)
	}
	omitted := map[string]string{}
	entries := registry.All()
	type identity struct {
		alpha core.PropKey
		key   string
	}
	ids := fanOut(entries, func(e *registry.ProofEntry) identity {
		st := e.UncachedStatement()
		id := identity{alpha: st.Prop.AlphaKey()}
		if verifyKeys {
			id.key = string(st.Key())
		}
		return id
	})
	stated := make([]core.PropKey, len(entries))
	for i, e := range entries {
		if verifyKeys && ids[i].key != e.Key {
			t.Fatalf("%s: declared key %s, statement key %s", e.Name, e.Key, ids[i].key)
		}
		stated[i] = ids[i].alpha
		if e.ProofOmitted() {
			omitted[e.Name] = familyRel(e.Family())
		}
	}
	return linkInventory{Digest: registryDigest(stated), Omitted: omitted, Stated: stated, Plan: inventoryPlan(t, graph, stated)}
}

// registryDigest binds the ordered statement keys to the native registry.
// A family child can recompute it without parsing every statement.
func registryDigest(stated []core.PropKey) string {
	h := sha256.New()
	fmt.Fprintln(h, policy.Digest)
	for _, f := range registry.Families() {
		fmt.Fprintf(h, "%q %q %x\n", f.Name, familyRel(f), sha256.Sum256(f.CNF))
	}
	for i, e := range registry.All() {
		fmt.Fprintf(h, "%q %q %q %q %q %q %q %q %q %t %t %t\n",
			familyRel(e.Family()), e.Name, e.Key, e.Source(), stated[i], e.Build.Headline, e.ServesAs,
			e.Defines(), e.DefinesType(), e.IsCard(), e.IsPostulate(), e.DepsRecorded())
	}
	return fmt.Sprintf("%x", h.Sum(nil))
}

// TestProofLinkInventory is a handshake with a freshly linked binary.
// The parent reads a new file for each binary and compares it to the plan.
func TestProofLinkInventory(t *testing.T) {
	if *inventoryOutput == "" {
		t.Skip("a source worker reports its inventory to its parent")
	}
	inv := linkedInventory(t, *replayOverlay != "")
	if inv.Plan != nil && *planOutput != "" {
		b, err := json.MarshalIndent(inv.Plan, "", "  ")
		if err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(*planOutput, append(b, '\n'), 0600); err != nil {
			t.Fatal(err)
		}
	}
	data, err := json.Marshal(inv)
	if err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(*inventoryOutput, data, 0600); err != nil {
		t.Fatal(err)
	}
	t.Logf("%d entries, %d bodies omitted, inventory %s", len(registry.All()), len(inv.Omitted), inv.Digest)
}

// The coordinator runs its normalization and graph checks in a child
// too. Those caches are gone before the first link starts.
func inspectInventory(t *testing.T, bin, inventory string, coordinator bool) linkInventory {
	t.Helper()
	args := []string{"-test.v", "-test.run=^TestProofLinkInventory$", "-prooflink-inventory", inventory}
	if coordinator {
		args = append(args, "-prooflink", *replayOverlay, "-replay-base", *replayBase)
	}
	inspect := exec.Command(bin, args...)
	start := time.Now()
	out, err := inspect.CombinedOutput()
	t.Logf("inventory %s: %s", filepath.Base(bin), time.Since(start))
	if err != nil {
		t.Fatalf("inventory of %s: %v\n%s", bin, err, out)
	}
	data, err := os.ReadFile(inventory)
	if err != nil {
		t.Fatal(err)
	}
	var got linkInventory
	if err := json.Unmarshal(data, &got); err != nil {
		t.Fatal(err)
	}
	return got
}

func (inv linkInventory) check(worker linkInventory, full map[string]bool) error {
	if inv.Digest == "" || inv.Digest != worker.Digest {
		return fmt.Errorf("worker registry differs from the coordinator: got %s, want %s", worker.Digest, inv.Digest)
	}
	if !slices.Equal(inv.Stated, worker.Stated) {
		return fmt.Errorf("worker statement index differs from the coordinator")
	}
	want := maps.Clone(inv.Omitted)
	for entry, dir := range want {
		if full[dir] {
			delete(want, entry)
		}
	}
	for entry, dir := range worker.Omitted {
		if want[entry] != dir || dir == "" {
			return fmt.Errorf("unexpected missing body %s in worker for %s", entry, dir)
		}
	}
	if len(worker.Omitted) != len(want) {
		return fmt.Errorf("worker omitted %d bodies, expected %d", len(worker.Omitted), len(want))
	}
	return nil
}

type replayLinks struct {
	root, work string
	base       prooflink.Overlay
	inventory  linkInventory
	workers    map[string]*replayWorker
}

type replayWorker struct {
	id     int
	dirs   []string
	binary string
}

// Each t.Run calls binary before t.Parallel. This serializes links,
// shares one binary across its assigned families and lets Go's own
// subtest selector skip batches with no requested family.
func planLinks(t *testing.T, self string, jobs []familyJob) *replayLinks {
	t.Helper()
	if *replayOverlay == "" {
		return nil
	}
	checkCorpusReachable(t)
	if t.Failed() {
		t.FailNow()
	}
	root, err := filepath.Abs(moduleRoot)
	if err != nil {
		t.Fatal(err)
	}
	base, err := prooflink.Read(root, *replayOverlay)
	if err != nil {
		t.Fatal(err)
	}
	p := &replayLinks{root: root, work: t.TempDir(), base: base, workers: map[string]*replayWorker{}}
	p.inventory = inspectInventory(t, self, p.indexFile(), true)
	if len(p.inventory.Omitted) == 0 {
		t.Fatal("-prooflink requires a coordinator built with the declaration overlay")
	}
	var dirs []string
	for _, job := range jobs {
		dirs = append(dirs, filepath.Join(root, "library", "proofs", filepath.FromSlash(familyRel(job.fam))))
	}
	batches, err := base.Batches(dirs, int64(*workerMiB)<<20)
	if err != nil {
		t.Fatal(err)
	}
	for i, batch := range batches {
		w := &replayWorker{id: i + 1, dirs: batch}
		for _, dir := range batch {
			p.workers[dir] = w
		}
	}
	t.Logf("prooflink: %d proofs omitted, %d families, %d batches, inventory %s", len(p.inventory.Omitted), len(dirs), len(batches), p.inventory.Digest)
	return p
}

func (p *replayLinks) binary(t *testing.T, fam *registry.Family) string {
	t.Helper()
	proofs := filepath.Join(p.root, "library", "proofs")
	w := p.workers[filepath.Join(proofs, filepath.FromSlash(familyRel(fam)))]
	if w == nil {
		t.Fatalf("unassigned family %s", fam.Name)
	}
	if w.binary != "" {
		return w.binary
	}
	prefix := filepath.Join(p.work, fmt.Sprintf("worker-%03d", w.id))
	file, bin, inventory := prefix+".json", prefix+".test", prefix+".inventory"
	overlay := p.base.WithBodies(w.dirs)
	if err := overlay.Write(file); err != nil {
		t.Fatal(err)
	}
	cmd := exec.Command("go", "test", "-c", "-tags=xugo_declarations", "-overlay", file, "-ldflags=-s -w", "-o", bin, ".")
	t.Logf("linking worker %d for %d families", w.id, len(w.dirs))
	start := time.Now()
	if out, err := cmd.CombinedOutput(); err != nil {
		t.Fatalf("link worker %d: %v\n%s", w.id, err, out)
	}
	t.Logf("worker %d build and link: %s", w.id, time.Since(start))
	if err := p.base.Verify(p.root, *replayOverlay); err != nil {
		t.Fatal(err)
	}
	got := inspectInventory(t, bin, inventory, false)
	full := map[string]bool{}
	for _, d := range w.dirs {
		rel, err := filepath.Rel(proofs, d)
		if err != nil {
			t.Fatal(err)
		}
		full[filepath.ToSlash(rel)] = true
	}
	if err := p.inventory.check(got, full); err != nil {
		t.Fatalf("worker %d: %v", w.id, err)
	}
	t.Logf("worker %d inventory verified, %d bodies restored", w.id, len(p.inventory.Omitted)-len(got.Omitted))
	w.binary = bin
	return bin
}

func (p *replayLinks) indexFile() string {
	return filepath.Join(p.work, "coordinator.inventory")
}
