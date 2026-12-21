package gates

import (
	"bytes"
	"context"
	"fmt"
	"os"
	"runtime/debug"
	"runtime/pprof"
	"sort"
	"sync"
	"testing"
	"time"

	"github.com/euc-ai/xugo/core"
	"github.com/euc-ai/xugo/library/familyblob"
	"github.com/euc-ai/xugo/library/integrity/manifest"
	"github.com/euc-ai/xugo/library/integrity/policy"
	"github.com/euc-ai/xugo/library/internal/proofcert"
	"github.com/euc-ai/xugo/library/registry"
	"github.com/euc-ai/xugo/library/serve"
	"github.com/euc-ai/xugo/prover/proof"
)

// TestReplayCertificates is the unconditional, read-only integrity gate.
// A selector for an authoring or audit command cannot narrow its coverage.
func TestReplayCertificates(t *testing.T) {
	checkCertificates(t, "family-verify", nil)
}

// TestProofCertificates serves the explicitly selected certificate tools.
func TestProofCertificates(t *testing.T) {
	mode := os.Getenv("XUGO_CERT_MODE")
	if mode == "" {
		t.Skip("use library/integrity/certificates.sh to select a certificate tool")
	}
	checkCertificates(t, mode, memberSelection(t, "XUGO_REPLAY_ONE", "XUGO_REPLAY_SCOPE"))
}

func checkCertificates(t *testing.T, mode string, scope map[string]bool) {
	dir := os.Getenv("XUGO_CERT_DIR")
	pin := os.Getenv("XUGO_CERT_PIN")
	familyMode := mode == "family-record" || mode == "family-verify"
	switch mode {
	case "source", "family-record", "family-verify":
	case "record":
		if dir == "" {
			t.Fatal("record needs XUGO_CERT_DIR")
		}
		if err := os.MkdirAll(dir, 0700); err != nil {
			t.Fatal(err)
		}
	case "verify":
		if dir == "" || pin == "" {
			t.Fatal("verify needs XUGO_CERT_DIR and a trusted XUGO_CERT_PIN")
		}
	default:
		t.Fatalf("unknown XUGO_CERT_MODE %q", mode)
	}
	if *replayOverlay != "" || os.Getenv(envSourceFamily) != "" {
		t.Fatal("run certificate checks outside a source-check coordinator or worker")
	}
	start := time.Now()
	entries := registry.All()

	var jobs []*registry.ProofEntry
	skipped := 0
	for _, e := range entries {
		if mode != "family-verify" && e.ProofOmitted() {
			t.Fatalf("missing body: %s", e.Name)
		}
		if scope != nil && !scope[e.Name] {
			continue
		}
		if e.ServedAsAxiom() {
			skipped++
			continue
		}
		jobs = append(jobs, e)
	}
	if len(jobs) == 0 {
		t.Fatal("no proofs selected")
	}
	store := proofcert.Store(dir)
	inputs := func() string {
		exe, err := os.Executable()
		if err != nil {
			t.Fatal(err)
		}
		sum, err := proofcert.Inputs(moduleRoot, exe)
		if err != nil {
			t.Fatal(err)
		}
		return sum
	}
	audit := proofcert.Audit{Members: map[string]proofcert.File{}}
	if !familyMode {
		audit.Inputs = inputs()
	}
	if mode == "verify" {
		var err error
		audit, err = store.Open(pin, audit.Inputs)
		if err != nil {
			t.Fatal(err)
		}
		for _, e := range jobs {
			f, ok := audit.Members[e.Name]
			if !ok || f.Key != e.Key || f.Roots < 1 {
				t.Fatalf("missing or stale proof for %s", e.Name)
			}
		}
		sort.SliceStable(jobs, func(i, j int) bool { return audit.Members[jobs[i].Name].Bytes > audit.Members[jobs[j].Name].Bytes })
	} else if path := os.Getenv("XUGO_REPLAY_HISTORY"); path != "" {
		history := loadHistory(t, path)
		cost := map[string]time.Duration{}
		for _, e := range jobs {
			cost[e.Name] = median(history.Members[e.Name])
		}
		sort.SliceStable(jobs, func(i, j int) bool { return cost[jobs[i].Name] > cost[jobs[j].Name] })
	}
	// The assumption check uses the recorded edges. Check the graph and
	// compiled policy before serving even one dependency from its statement.
	graph, err := manifest.Build()
	if err != nil {
		t.Fatal(err)
	}
	if manifest.PolicyDigest(graph) != policy.Digest {
		t.Fatal("stale proof policy")
	}
	var init replayInit
	init.prepare(t, false)
	init.log(t)
	keys := make([]core.PropKey, len(entries))
	for i, e := range entries {
		keys[i] = e.Statement().Prop.AlphaKey()
	}
	lookup := indexedStatements(entries, keys)
	limit := min(len(jobs), replayParallelism())
	t.Logf("mode=%s registered=%d selected=%d axioms=%d workers=%d prepare=%s", mode, len(entries), len(jobs), skipped, limit, time.Since(start))

	// One process-wide whistle hook for the whole batch. Worker-local
	// hooks would race and could miss a cut. Any cut prevents publication.
	whistle := openWhistleGate()
	defer whistle.close()
	runStart := time.Now()
	var size, roots int64
	for _, batch := range certificateBatches(jobs, familyMode) {
		programs := make([][]byte, len(batch))
		if mode == "family-verify" {
			loadFamilyPrograms(t, batch, programs, audit.Members)
		}
		results := runCertificateBatch(t, batch, lookup, mode, store, audit.Members, programs, limit)
		if n, cuts := whistle.fired(); n > 0 {
			t.Fatalf("replay fired the divergence whistle %d times: %s", n, cuts)
		}
		if t.Failed() {
			return
		}
		for i, f := range results {
			if f.Roots == 0 {
				t.Fatalf("no result for %s", batch[i].Name)
			}
			if mode == "record" {
				audit.Members[batch[i].Name] = f
			}
			roots += int64(f.Roots)
			size += int64(f.Bytes)
		}
		if mode == "family-record" {
			saveFamilyPrograms(t, batch, programs, results)
		}
	}
	runTime := time.Since(runStart)
	if !familyMode && inputs() != audit.Inputs {
		t.Fatal("replay inputs changed during verification")
	}
	if mode == "record" {
		pin, err = store.Publish(audit)
		if err != nil {
			t.Fatal(err)
		}
		t.Logf("XUGO_CERT_PIN=%s", pin)
	}
	t.Logf("complete mode=%s members=%d roots=%d bytes=%d replay=%s total=%s", mode, len(jobs), roots, size, runTime, time.Since(start))
}

// Group selected proofs by family. Retain programs for one batch and
// wait for all its kernel checks before publishing any of them.
func certificateBatches(jobs []*registry.ProofEntry, familyMode bool) [][]*registry.ProofEntry {
	if !familyMode {
		return [][]*registry.ProofEntry{jobs}
	}
	sort.SliceStable(jobs, func(i, j int) bool { return jobs[i].Family().Name < jobs[j].Family().Name })
	var batches [][]*registry.ProofEntry
	for len(jobs) > 0 {
		n := min(512, len(jobs))
		for n < len(jobs) && jobs[n-1].Family() == jobs[n].Family() {
			n++
		}
		batches = append(batches, jobs[:n])
		jobs = jobs[n:]
	}
	return batches
}

func checkEmbeddedCNF(t *testing.T, family *registry.Family) []byte {
	t.Helper()
	disk, err := os.ReadFile(familyPBPath(family))
	if err != nil {
		t.Fatal(err)
	}
	if !bytes.Equal(disk, family.CNF) || (len(disk) == 0 && familyHasReplayedProof(family)) {
		t.Fatalf("%s: empty or changed CNF, record the member and rebuild", family.Name)
	}
	return disk
}

// Definition doors can declare their edges without ever recording CNF
// rows. An ordinary proof must have its measured inputs for backfill.
func checkFamilyInputs(c *proof.CNFCache, e *registry.ProofEntry) error {
	if e.DepsRecorded() && !holdsRecord(c, e) {
		return fmt.Errorf("%s: incomplete CNF inputs, run the member recorder", e.Name)
	}
	return nil
}

type familyPrograms struct {
	cache *proof.CNFCache
	rows  *familyblob.FamilyProofs
}

func readFamilyPrograms(t *testing.T, f *registry.Family) *familyPrograms {
	t.Helper()
	raw, err := familyblob.ReadProofs(familyPBPath(f))
	if err != nil {
		t.Fatal(err)
	}
	checkEmbeddedCNF(t, f)
	rows, err := familyblob.DecodeProofs(raw)
	if err != nil {
		t.Fatalf("%s: %v", f.Name, err)
	}
	return &familyPrograms{cache: proof.DecodeCNFCache(f.CNF), rows: rows}
}

func (f *familyPrograms) member(e *registry.ProofEntry) (*familyblob.MemberProof, error) {
	if err := checkFamilyInputs(f.cache, e); err != nil {
		return nil, err
	}
	if err := f.rows.Check(f.cache, e.Name, e.Key); err != nil {
		return nil, err
	}
	return f.rows.Members[e.Name], nil
}

func loadFamilyPrograms(t *testing.T, jobs []*registry.ProofEntry, programs [][]byte, files map[string]proofcert.File) {
	var family *familyPrograms
	for i, e := range jobs {
		if i == 0 || jobs[i-1].Family() != e.Family() {
			family = readFamilyPrograms(t, e.Family())
		}
		p, err := family.member(e)
		if err != nil {
			t.Fatal(err)
		}
		programs[i] = p.Program
		files[e.Name] = proofcert.File{Key: e.Key, Roots: int(p.Roots), Bytes: len(p.Program)}
	}
}

// Re-read under the recorder's lock to preserve concurrent updates to
// other members. The strict run used exactly the linked CNF bytes.
func saveFamilyPrograms(t *testing.T, jobs []*registry.ProofEntry, programs [][]byte, results []proofcert.File) {
	for i := 0; i < len(jobs); {
		f := jobs[i].Family()
		func() {
			defer lockFamilyPB(t, f)()
			disk := checkEmbeddedCNF(t, f)
			r := beginRecording(t, familyPBPath(f), disk, disk)
			for i < len(jobs) && jobs[i].Family() == f {
				e := jobs[i]
				if err := checkFamilyInputs(r.cache, e); err != nil {
					t.Fatal(err)
				}
				if err := r.proofs.Put(r.cache, e.Name, e.Key, results[i].Roots, programs[i]); err != nil {
					t.Fatal(err)
				}
				i++
			}
			r.finish(t, recordDryRun(t))
		}()
	}
}

func runCertificateBatch(t *testing.T, jobs []*registry.ProofEntry, lookup statementLookup, mode string, store proofcert.Store, files map[string]proofcert.File, programs [][]byte, limit int) []proofcert.File {
	results := make([]proofcert.File, len(jobs))
	todo := make(chan int, len(jobs))
	for i := range jobs {
		todo <- i
	}
	close(todo)
	var wg sync.WaitGroup
	for range limit {
		wg.Go(func() {
			for i := range todo {
				e := jobs[i]
				begin := time.Now()
				f, err := checkCertificateMember(t, e, lookup, mode, store, files[e.Name], &programs[i])
				if err != nil {
					t.Errorf("%s: %v", e.Name, err)
					continue
				}
				results[i] = f
				t.Logf("verified %s roots=%d bytes=%d time=%s", e.Name, f.Roots, f.Bytes, time.Since(begin))
			}
		})
	}
	wg.Wait()
	return results
}

func checkCertificateMember(t *testing.T, e *registry.ProofEntry, lookup statementLookup, mode string, store proofcert.Store, file proofcert.File, program *[]byte) (result proofcert.File, err error) {
	watchdog := time.AfterFunc(entryDeadline, func() {
		fmt.Fprintf(os.Stderr, "certificate replay %s exceeded %s\n", e.Name, entryDeadline)
		pprof.Lookup("goroutine").WriteTo(os.Stderr, 1)
		os.Exit(2)
	})
	defer watchdog.Stop()
	defer func() {
		if r := recover(); r != nil {
			err = fmt.Errorf("panic: %v\n%s", r, debug.Stack())
		}
	}()

	var data []byte
	var rec replayRecord
	if mode == "family-verify" {
		data = *program
	} else if mode == "verify" {
		data, err = store.Load(file)
		if err != nil {
			return result, err
		}
	} else {
		if err = buildMember(t, e, lookup, &rec, mode == "family-record"); err != nil {
			return result, err
		}
		file.Roots = len(rec.roots)
		if mode == "source" {
			return file, nil
		}
		data = proofcert.Encode(e.Name, rec.roots)
	}
	certs, err := replayProgram(e, lookup, e.DepEntries(), registry.RecordedCapabilities(e), data, file.Roots)
	if err != nil {
		return result, err
	}
	if mode == "verify" || mode == "family-verify" {
		return file, nil
	}
	if err = proofcert.Compare(rec.roots, certs); err != nil {
		return result, err
	}
	if mode == "family-record" {
		*program = data
		file.Bytes = len(data)
		return file, nil
	}
	return store.Save(data, e.Key, len(certs))
}

// An import must be a current registration other than the target.
// The completed derivation is also checked against the dependency cone.
func certificateResolver(e *registry.ProofEntry, lookup statementLookup) proofcert.Resolve {
	trust := exceptSelf(lookup.contains, e.Statement().Prop)
	return func(p core.Prop, door core.AssumptionDoor) core.ThmCert {
		if !trust(p) {
			return core.ThmCert{}
		}
		switch door {
		case core.BoundaryDoor:
			root := core.Promise(p, func(core.Forcer) core.ThmCert { panic("untrusted certificate import") })
			cert, _ := core.ForceWithBoundary(context.Background(), root, trust)
			return cert
		case core.AxiomDoor:
			for _, dep := range lookup(p) {
				if dep.ServedAsAxiom() {
					return serve.EntryAxiom(dep)
				}
			}
		}
		return core.ThmCert{}
	}
}

func replayProgram(e *registry.ProofEntry, lookup statementLookup, edges []*registry.ProofEntry, capabilities []string, data []byte, roots int) ([]core.ThmCert, error) {
	certs, err := proofcert.Replay(data, e.Name, certificateResolver(e, lookup))
	if err != nil {
		return nil, err
	}
	if len(certs) == 0 || len(certs) != roots {
		return nil, fmt.Errorf("got %d roots, want %d", len(certs), roots)
	}
	if err = checkBuiltIdentity(e, certs[len(certs)-1]); err != nil {
		return nil, err
	}
	if err = checkAssumptions(e, edges, capabilities, certs, lookup); err != nil {
		return nil, err
	}
	return certs, nil
}

// TestLintFamilyProofs checks the bindings of all stored rows, including
// retired names. TestReplayCertificates requires and executes every proof.
func TestLintFamilyProofs(t *testing.T) {
	checked := 0
	for _, family := range lintFamilies(t) {
		path := familyPBPath(family)
		raw, err := familyblob.ReadProofs(path)
		if err != nil {
			t.Error(err)
			continue
		}
		if raw == nil {
			continue
		}
		rows, err := familyblob.DecodeProofs(raw)
		if err != nil {
			t.Errorf("%s: %v", familyblob.ProofPath(path), err)
			continue
		}
		cache := proof.DecodeCNFCache(family.CNF)
		for name := range rows.Members {
			e, ok := registry.ByName(name)
			if !ok || e.Family() != family || e.ServedAsAxiom() {
				t.Errorf("%s: retired proof for %s, GC the family", familyblob.ProofPath(path), name)
				continue
			}
			if err := checkFamilyInputs(cache, e); err != nil {
				t.Error(err)
			}
			if err := rows.Check(cache, name, e.Key); err != nil {
				t.Error(err)
			}
			checked++
		}
	}
	t.Logf("checked %d kernel certificate records", checked)
}
