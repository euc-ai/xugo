// source_check_test.go builds proof bodies and regenerates kernel
// certificates in memory. TestReplayCertificates checks persisted proofs.
// CORPUS-WIDE TRUST + ONE PROCESS PER CHUNK OF A FAMILY + PARALLEL
// CHUNKS via subprocess fanout.
//
// - CARDS. A member stated without a proof (registry.Family.Card) has
// no proof to build: its subtest is skipped, and a member citing it is
// served the card's axiom (resolveDep) — the corpus-wide trust below,
// made permanent for the cards. The cards gate checks what a card must
// be; `xugo cards` lists the frontier.
//
// - CORPUS-WIDE TRUST. An entry's force trusts every other
// entry's statement (settled via the trust boundary; their builders
// never run; self excluded). Every entry is kernel-verified by its own
// force, so trusting it by statement here is sound and
// bounds force at the corpus boundary instead of cascading through
// every transitive arith-foundation lemma pulled in by Arith() /
// NatBundle. An entry's statement is ProofEntry.Statement —
// elaborated once per process, no LibraryThms required.
//
// - ONE PROCESS PER CHUNK. A family's selected entries are cut, in
// registration order, into chunks (replayHistory.chunks): a chunk is
// closed at chunkBudget of estimated regeneration or at chunkEntries
// proofs, so a family within both is one chunk. Each chunk runs in a
// fresh copy of the family's assigned test binary
// (XUGO_SOURCE_FAMILY=<family>, XUGO_SOURCE_ENTRIES=<the chunk>),
// building its entries one after another.
// A process per chunk rather than per entry because the process
// floor — initializing the linked corpus, installing the lemma
// bundles — is several seconds, more than a typical entry's cost, and
// a chunk pays it once. Several processes for a long family rather than
// one because a process keeps derivations of the entries it has built:
// its live heap grows with its entries toward the memory limit
// (childEnv), and the family's later entries then take several times
// their own time. And a family's chunks run in parallel, as families do.
//
// What sharing a process means. A force bounded at the trust frontier
// settles every ROOT promise it reaches whose statement is trusted, and
// the cell stays settled for the rest of the process (core/force.go,
// _PromiseCell.force). The cells an entry's force reaches are its own
// fresh promises (resolveDep's) and the PROCESS-GLOBAL ones: the
// installed lemma bundles' cells, whose statements are foundation
// entries of this corpus. So an entry's force may find a global cell
// the warm-up or a sibling's force settled from its statement — a cell
// holding the entry's OWN statement among them, which its own frontier
// does not trust. The certificate says so either way: it carries every
// statement it was settled on, whichever force settled the cell and
// whenever, and the assumptions check below refuses a member whose
// certificate stands on its own statement or on anything outside its
// recorded edges. The order a family's entries build in therefore
// decides nothing.
//
// The lemma bundles are warmed first (warmBundles): every bundle field's
// root promise is settled under the same trust frontier before any
// entry's force runs, because core.deriveProp makes a derivation lazy
// the moment a dependency is an unforced promise, and in a fresh process
// every bundle field is one — the first arithmetic-heavy entry otherwise
// builds its whole proof as a lazy DAG retained until its force (eudoxus_slope.Mul
// alone: 4.4 s and a 1.4 GB live heap against 2 s and 200 MB warm). A
// field no corpus theorem backs fails the child by name
// (serve.WarmBundles).
//
// A hang still names its entry: a per-entry watchdog in the child
// writes the entry's failure and exits with every goroutine dumped
// (entryDeadline). A crash ends the chunk's process, and the entries
// it had not reached are reported NOT RUN, never green; the family's
// other chunks run on. A panic an
// entry's source check recovers (regenerateCertificate) fails that entry and the chunk
// goes on: a cell settles only with a completed certificate, so what
// a cut-short build leaves behind is kernel-backed or absent.
//
// - ASSUMPTIONS. A certificate lists the statements it stands on that
// no rule derived (core's ThmCert.Assumes): the dependencies the
// frontier trusted, the bundle roots the warm-up settled, a card's
// axiom. A member's certificates are held to its recorded
// edges by that list (checkAssumptions): each assumption is the
// statement of an entry in the member's dependency cone or in the
// foundation of a capability recorded there, never the member's own,
// never a TestThm. The dependency and capability records are what the
// build was observed to read; this is what the kernel saw it stand on,
// and an edge the record lacks fails here.
//
// - PARALLEL. t.Parallel() lets the parent fan out the chunks'
// subprocesses, at most replayParallelism() at once (half the machine's
// cores unless -test.parallel is given) whichever families they belong
// to, the chunk of the costliest estimate first (replayQueue.start).
// Every entry is still its own subtest
// under its family (`TestSourceCheck/<family path>/<entry>`): a child
// writes one record per entry and the parent turns the records of a
// family's children into its subtests, in registration order,
// so every -run spelling below selects exactly what it names.
//
// Why forcing is the real correctness check (not just Build + a contract
// assertion): forcing each section to a kernel certificate is what
// surfaces a circular dependency as a failure (a cycle cannot bottom out
// in kernel axioms).
//
// Self-contained. Every constant a proof mentions is an engine built-in
// or a chapter's mint (registry.ConstMetaManager); an entry proof's deps are
// the entries it declares, resolved here (resolveDep) and pre-loaded
// into env.LibraryThms.
//
// The corpus is chapter packages only (library/proofs/<domain>/<family>/, entry vars —
// pulled in via library/proofs/proofs.go's blank imports), all consumed through
// the central registry package. Every subtest is named
// <family>/<NAME>, and every entry's CNF cache is its FAMILY's shared
// blob (Family.CNF), installed env-side here before Build — proof
// files never call InstallCNFCache themselves (lint-enforced). The
// family recorder is the only recording path.
//
// Narrow to one proof (the parent reads the -run pattern's element at
// the entry's level and hands it to the family's children, so the first
// form checks that one entry and nothing around it):
//
//	go test -count=1 -v ./library/integrity/gates/ -run 'TestSourceCheck/<family>/<NAME>$'
//	# family-scoped: -run 'TestSourceCheck/<family>/'
//	# or by registered name, in this process:
//	XUGO_SOURCE_ONE=<name> go test -count=1 -v ./library/integrity/gates/ -run TestSourceCheck
//	# several entries, each alone, through the family children:
//	XUGO_SOURCE_ONE='<name>,<name>,…' go test -count=1 -v ./library/integrity/gates/ -run TestSourceCheck
//
// Narrow to what a LANDING can have affected — its families/entries plus
// every entry that cites them (see envSourceScope for why one hop
// is the whole coupling, and for the changes it does not cover):
//
//	XUGO_SOURCE_SCOPE='nat_num/nat_arith,sets/set_order' \
//	 go test -count=1 -v ./library/integrity/gates/ -run TestSourceCheck
//
// Unlike a -run filter, an unresolvable token here is FATAL rather than
// vacuous, and the selection size is logged — by t.Logf, so it prints
// only under -v.
package gates

import (
	"bytes"
	"context"
	"encoding/json"
	"flag"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"runtime"
	"runtime/debug"
	"runtime/pprof"
	"slices"
	"sort"
	"strconv"
	"strings"
	"sync"
	"testing"
	"time"
	"unicode"

	"github.com/euc-ai/xugo/core"
	"github.com/euc-ai/xugo/ext/prop"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/internal/proofcert"
	"github.com/euc-ai/xugo/library/registry"
	"github.com/euc-ai/xugo/library/serve"
	"github.com/euc-ai/xugo/library/serve/testenv"
	"github.com/euc-ai/xugo/prover/proof"
	"github.com/euc-ai/xugo/utils"
)

// envSourceOne names the entries to check, each alone: no consumer is
// added. One entry name checks that entry in this process — the door
// every author's one-member verify uses, and the one envDumpSteps reads.
// Several names, commas or whitespace between them (a family's name
// standing for its every member, as envSourceScope reads them), go
// through the parent's family children like any selection. A name that
// resolves to nothing is fatal.
const envSourceOne = "XUGO_SOURCE_ONE"

// envSourceFamily names the child-mode family to check: its entries in
// registration order, one process. The parent fanout's door, where
// envSourceEntries names the chunk.
const envSourceFamily = "XUGO_SOURCE_FAMILY"

// envSourceEntries, set alongside envSourceFamily, narrows the child to
// a comma-separated subset of the family's registered entry names — one
// chunk of what the parent's scope (envSourceScope) and the -run
// pattern's entry element select, applied child-side so a one-entry
// -run checks one entry and not the family around it. Unset means every
// entry.
const envSourceEntries = "XUGO_SOURCE_ENTRIES"

// envSourceResults, set alongside envSourceFamily, names the file the
// child appends one JSON line per entry to (replayRecord): `started`
// before the source build, then `ok` or `fail`. The parent reads it
// back into per-entry subtests, so an entry the child never finished —
// a crash, the watchdog — is reported as such, never as green.
const envSourceResults = "XUGO_SOURCE_RESULTS"

// entryDeadline bounds one entry's source check inside a chunk's process: the
// watchdog (checkFamilySource) names the hung entry. It is there to end
// a hang, and stands well above what a member takes: the heaviest is
// about 160 s on a developer machine beside the check's other children,
// and CI's runner is about four times slower (ciSlowdown). A one-entry
// run (envSourceOne) has the test binary's timeout.
const entryDeadline = 1200 * time.Second

// envDumpSteps, set alongside envSourceOne, prints the
// built member's proof tree — every node's ministep and goal, in
// preorder — the way the session's dump-section reads a lineage. It
// is the instrument that tells WHICH leaf of a member mints a key:
// the By step's description names its closer family, not whether the
// apply rung or the refuter closed the leaf, and the recorder's
// "recorded N CNF proto(s)" counts without locating.
const envDumpSteps = "XUGO_DUMP_STEPS"

// envSourceScope narrows the PARENT fanout to a subset of the
// corpus: a comma-separated list of family names ("nat_num/nat_arith") and/or
// registered entry names ("nat_arith.AddSym"). Each token is expanded with
// its DIRECT CONSUMERS — every entry whose dependencies (DepEntries,
// recorded or declared) include it.
//
// Why a subset is sound, and why one hop is enough. Under corpus-wide
// trust an entry reaches another entry ONLY through that entry's
// STATEMENT: resolveDep declares the dep's promise at its statement,
// which the frontier trusts, and ForceWithBoundary
// settles there without running the dep's builder. So a change to an
// entry's proof BODY is invisible to every other entry, and a change to
// its STATEMENT can only reach the entries that cite it. Those consumers'
// own statements are their own declarations and do not move when a dep's
// does — so the coupling does not propagate a second hop.
//
// The three changes this does NOT cover:
// framework edits (this harness, registry, family.go, prover/core/corpus);
// a change to the statement of an entry a serve bundle binds — the rows
// of the nat, real and int bundles alike: a consumer reaches such a row through a
// capability token, reads no entry for it, and this scope does
// not select it; and a policy-witness regeneration whose diff touches
// keys outside the landed members.
const envSourceScope = "XUGO_SOURCE_SCOPE"

// memberScopeFromEnv resolves envSourceScope into the set of
// registered entry names to check — nil meaning "the whole corpus".
// An unresolvable token is fatal rather than empty: a selection that
// silently matches nothing reports `ok` and reads as a pass, which is
// the documented footgun of the -run spelling this env var replaces.
func memberScopeFromEnv(t *testing.T, scopeEnv string) map[string]bool {
	spec := strings.TrimSpace(os.Getenv(scopeEnv))
	if spec == "" {
		return nil
	}
	all := registry.All()
	seeds := scopeEntries(t, scopeEnv, spec)
	selected := make(map[string]bool, len(seeds))
	for n := range seeds {
		selected[n] = true
	}
	consumers := 0
	for _, e := range all {
		if selected[e.Name] {
			continue
		}
		for _, d := range e.DepEntries() {
			if seeds[d.Name] {
				selected[e.Name] = true
				consumers++
				break
			}
		}
	}
	t.Logf("%s=%q → %d of %d entries (%d selected + %d direct consumers)",
		scopeEnv, spec, len(selected), len(all), len(seeds), consumers)
	return selected
}

// memberSelection is the set of entry names the parent checks: where
// one (oneEnv's value) is set, the entries it names, each alone;
// otherwise scopeEnv's selection, nil meaning the whole corpus.
// The two variables are never read together.
func memberSelection(t *testing.T, oneEnv, scopeEnv string) map[string]bool {
	one := strings.TrimSpace(os.Getenv(oneEnv))
	if one == "" {
		return memberScopeFromEnv(t, scopeEnv)
	}
	if os.Getenv(scopeEnv) != "" {
		t.Fatalf("%s and %s are both set: one selects the named entries alone, the other adds their consumers",
			oneEnv, scopeEnv)
	}
	named := scopeEntries(t, oneEnv, one)
	t.Logf("%s=%q → %d of %d entries, without their consumers", oneEnv, one, len(named), len(registry.All()))
	return named
}

// scopeEntries resolves a scope — family names and registered entry
// names, separated by commas or whitespace — into the set of entry
// names it names: a family's every member, an entry itself. env names
// the variable the scope was read from, for the refusals. An
// unresolvable token is fatal rather than empty, and so is a scope
// that names nothing.
func scopeEntries(t *testing.T, env, spec string) map[string]bool {
	t.Helper()
	all := registry.All()
	byFamily := make(map[string][]*registry.ProofEntry, 32)
	registered := make(map[string]bool, len(all))
	for _, e := range all {
		fam := e.Family().Name
		byFamily[fam] = append(byFamily[fam], e)
		registered[e.Name] = true
	}
	named := make(map[string]bool, len(all))
	// Tokens are separated by commas or whitespace — a family name has
	// neither, so both spellings read the same list.
	separator := func(r rune) bool { return r == ',' || unicode.IsSpace(r) }
	for _, tok := range strings.FieldsFunc(spec, separator) {
		if fam, ok := byFamily[tok]; ok {
			for _, e := range fam {
				named[e.Name] = true
			}
			continue
		}
		if registered[tok] {
			named[tok] = true
			continue
		}
		families := make([]string, 0, len(byFamily))
		for f := range byFamily {
			families = append(families, f)
		}
		sort.Strings(families)
		t.Fatalf("%s: %q is neither a family name nor a registered entry name "+
			"(tokens are separated by commas or whitespace; an entry name carries its family prefix — `nat_arith.AddSym`, not `AddSym`).\n"+
			"  families: %s", env, tok, strings.Join(families, " "))
	}
	if len(named) == 0 {
		t.Fatalf("%s=%q resolved to no entries", env, spec)
	}
	return named
}

// familyJob is a family's selected entries, in registration order, and
// the chunks its children check them in.
type familyJob struct {
	fam      *registry.Family
	batch    []*registry.ProofEntry
	chunks   []sourceChunk
	estimate time.Duration
}

// sourceChunk is one child's assignment: consecutive entries of a
// family's selection, and what checking them is estimated to cost.
type sourceChunk struct {
	batch    []*registry.ProofEntry
	estimate time.Duration
}

// TestSourceCheck is the explicit source gate. The ordinary integrity
// suite runs TestReplayCertificates without linking every proof body.
func TestSourceCheck(t *testing.T) {
	if *replayOverlay == "" && os.Getenv(envSourceFamily) == "" && os.Getenv(envSourceOne) == "" &&
		os.Getenv(envSourceScope) == "" && !strings.Contains(flag.Lookup("test.run").Value.String(), "TestSourceCheck") {
		t.Skip("run sh library/integrity/prooflink.sh source-check to regenerate certificates")
	}
	if len(registry.All()) == 0 {
		if *replayOverlay != "" {
			t.Fatal("empty prooflink registry")
		}
		t.Skip("no proofs yet")
	}

	// Child mode, one family: its entries in registration order, one
	// process. Read first: a family child inherits its parent's
	// environment, envSourceOne included.
	if name := os.Getenv(envSourceFamily); name != "" {
		if *replayOverlay != "" {
			t.Fatal("a source coordinator cannot run in family child mode")
		}
		checkFamilySource(t, name)
		return
	}

	// One entry named: check its source in this process — an author's
	// one-member verify. Several names go to the parent below.
	scope := memberSelection(t, envSourceOne, envSourceScope)
	one := strings.TrimSpace(os.Getenv(envSourceOne))
	if entry, single := registry.ByName(one); single && *replayOverlay == "" {
		// Whistle-free invariant — same contract as TestSourceCheck: no
		// stored proof may ever meet a divergence-whistle backstop. The
		// check is deferred, so the cuts are reported when the run
		// ends the test itself as well.
		whistle := openWhistleGate()
		defer func() {
			whistle.close()
			if n, cuts := whistle.fired(); n != 0 {
				t.Errorf("source check must be whistle-free; the divergence whistle fired %d time(s):%s", n, cuts)
			}
		}()
		checkOneSource(t, entry)
		return
	}

	// Parent mode: cut each family's selected entries into chunks and
	// run a worker per chunk. Each child checks its chunk and writes a
	// record per entry; the parent turns a family's records into
	// subtests.
	self, err := os.Executable()
	if err != nil {
		t.Fatalf("os.Executable: %v", err)
	}
	var jobs []familyJob
	inFamilies := 0
	for _, fam := range registry.Families() {
		inFamilies += len(fam.Entries())
		entryFilter := runPatternEntryFilter(t, fam)
		job := familyJob{fam: fam}
		for _, e := range fam.Entries() {
			if scope != nil && !scope[e.Name] {
				continue
			}
			if entryFilter != nil && !entryFilter.MatchString(e.Name) {
				continue
			}
			job.batch = append(job.batch, e)
		}
		if len(job.batch) == 0 {
			continue
		}
		jobs = append(jobs, job)
	}
	if inFamilies != len(registry.All()) {
		t.Fatalf("the families hold %d entries and the registry %d — an entry outside every family would go unchecked",
			inFamilies, len(registry.All()))
	}
	historyPath := os.Getenv("XUGO_REPLAY_HISTORY")
	history := loadHistory(t, historyPath)
	for i := range jobs {
		job := &jobs[i]
		job.chunks = history.chunks(job.fam, job.batch)
		for _, chunk := range job.chunks {
			job.estimate += chunk.estimate
		}
	}
	sort.SliceStable(jobs, func(i, j int) bool { return jobs[i].estimate > jobs[j].estimate })
	links := planLinks(t, self, jobs)
	queue := new(replayQueue)
	t.Cleanup(func() { queue.remember(t, history, historyPath) })
	limit := replayParallelism()
	for _, job := range jobs {
		job := job
		// A family's subtest is its FULL domain path (`-run
		// TestSourceCheck/nat_num/nat_arith`): -run matches the pattern's
		// /-separated parts against the subtest name's. The child env
		// vars take registered names, family prefix included —
		// registry.ByName is keyed on them and Family.Add prefixes every
		// entry, so a bare name reports "not in proof registry".
		ok := t.Run(job.fam.Name, func(t *testing.T) {
			worker := self
			if links != nil {
				worker = links.binary(t, job.fam)
			}
			tasks := make([]*replayTask, len(job.chunks))
			for i, chunk := range job.chunks {
				tasks[i] = prepareReplayChild(t, worker, job.fam, chunk, links)
			}
			queue.tasks = append(queue.tasks, tasks...)
			t.Parallel()
			queue.once.Do(func() { queue.start(limit) })
			for _, task := range tasks {
				<-task.done
			}
			job.report(t, tasks)
		})
		if !ok && links != nil {
			// A link or inventory check failed before t.Parallel.
			return
		}
	}
}

// defaultReplayParallelism is how many workers run at once when
// -test.parallel is not given: half the machine's cores, at least one.
// Memory bounds the fan-out before cores do — a child's peak heap is most
// of a gigabyte (childEnv's GOGC=400 headroom), and fourteen children on
// a 14-core, 24 GB machine drove it into memory compression — and other
// sessions on the same machine share that memory.
func defaultReplayParallelism() int {
	return max(runtime.NumCPU()/2, 1)
}

// replayParallelism is how many workers the parent runs at
// once: -test.parallel when it was given (`go test -parallel N`),
// the smaller of the implicit test limit and defaultReplayParallelism otherwise.
func replayParallelism() int {
	// The dispatcher also honors the implicit test limit when Go
	// schedules fewer parallel tests than the machine has cores.
	n := min(defaultReplayParallelism(), flag.Lookup("test.parallel").Value.(flag.Getter).Get().(int))
	flag.Visit(func(f *flag.Flag) {
		if f.Name == "test.parallel" {
			n = f.Value.(flag.Getter).Get().(int)
		}
	})
	return n
}

// childEnv is the environment every source worker runs under. A child's
// heap is mostly the linked corpus, and at the default GOGC the
// collector is about half of its CPU. GOGC=400 buys that back for a
// doubled peak heap — measured on one family's 14-way per-entry fan-out:
// 37% less CPU, 31% less wall; the heaviest member's peak RSS 0.6 →
// 1.2 GB — and the memory limit caps what a child accumulates across
// its entries and what a pathological member reaches. A child whose
// live heap nears the limit collects without rest, on every core the
// machine has, and its entries take several times their own time. What
// a child accumulates is the arithmetic decisions' memos
// (prover/solver/omega, the domains' constraint memos), whose entries
// carry their kernel derivations in a process that records them: half
// a gigabyte over eighty entries of the heaviest statements, on a base
// of a third of one. The chunks (replayHistory.chunks) keep a child
// short of that. A member whose own build passes the limit — three
// gigabytes live, for the largest — pays the collector whatever the
// child held before it.
func childEnv(pairs ...string) []string {
	return append(append(os.Environ(), pairs...), "GOGC=400", "GOMEMLIMIT=2GiB")
}

// prepareReplayChild assigns a chunk of a family to the family's binary.
// The child's timeout is a backstop only: the watchdog inside it names a
// hung entry at entryDeadline.
func prepareReplayChild(t *testing.T, self string, fam *registry.Family, chunk sourceChunk, links *replayLinks) *replayTask {
	resultsPath := filepath.Join(t.TempDir(), "results.jsonl")
	names := make([]string, len(chunk.batch))
	for i, e := range chunk.batch {
		names[i] = e.Name
	}
	args := []string{
		"-test.run", "^TestSourceCheck$",
		"-test.timeout", (time.Duration(len(chunk.batch)+1) * entryDeadline).String(),
	}
	if links != nil {
		args = append(args, "-prooflink-index", links.indexFile(), "-prooflink-digest", links.inventory.Digest)
	}
	if testing.Verbose() {
		args = append(args, "-test.v")
	}
	cmd := exec.Command(self, args...)
	cmd.Env = childEnv(
		envSourceFamily+"="+fam.Name,
		envSourceEntries+"="+strings.Join(names, ","),
		envSourceResults+"="+resultsPath,
	)
	return &replayTask{cmd: cmd, path: resultsPath, estimate: chunk.estimate, done: make(chan struct{})}
}

// report turns the records of a family's children, tasks[i] the child
// of job.chunks[i], into the family's per-entry subtests, in
// registration order.
func (job familyJob) report(t *testing.T, tasks []*replayTask) {
	records := make(map[string]replayRecord, len(job.batch))
	child := make(map[string]*replayTask, len(job.batch))
	for i, task := range tasks {
		chunk := job.chunks[i]
		if len(tasks) > 1 {
			t.Logf("child %d of %d: entries=%d", i+1, len(tasks), len(chunk.batch))
		}
		t.Logf("estimated=%s queue=%s child=%s", chunk.estimate, task.wait, task.elapsed)
		task.records = readReplayResults(t, task.path, chunk.batch)
		for _, e := range chunk.batch {
			child[e.Name] = task
			if rec, ok := task.records[e.Name]; ok {
				records[e.Name] = rec
			}
		}
		for _, e := range chunk.batch {
			if init := task.records[e.Name].Init; init != nil {
				init.log(t)
				break
			}
		}
		if task.err != nil {
			t.Errorf("family %s: child failed: %v\n%s", job.fam.Name, task.err, task.output.Bytes())
		}
	}
	for _, e := range job.batch {
		e := e
		t.Run(e.Name, func(t *testing.T) {
			if e.ServedAsAxiom() {
				t.Skip("stated without a proof (a card, or the postulate), served as its axiom")
			}
			rec, ok := records[e.Name]
			runErr := child[e.Name].err
			switch {
			case !ok:
				t.Errorf("source check for %s (%s): NOT RUN — the family child exited before reaching it (%v)",
					e.Name, e.Key, runErr)
			case rec.State == "started":
				t.Errorf("source check for %s (%s): the family child died while building it (%v); its output is on the family's failure",
					e.Name, e.Key, runErr)
			case rec.State == "fail":
				t.Errorf("source check for %s (%s) failed: %s (%s)", e.Name, e.Key, rec.Error, rec.Timing)
			default:
				t.Logf("regenerated %s roots=%d bytes=%d %.2fs first=%t %s", rec.Entry, rec.RootCount, rec.ProgramBytes, rec.Seconds, rec.Init != nil, rec.Timing)
			}
		})
	}
}

// checkFamilySource is the family child's entry: look up the family,
// select its entries, and check them in registration order, a watchdog
// per entry and a record per entry.
func checkFamilySource(t *testing.T, name string) {
	var init replayInit
	if ns, err := strconv.ParseInt(os.Getenv("XUGO_SOURCE_START"), 10, 64); err == nil {
		init.Process = time.Since(time.Unix(0, ns))
	}
	var fam *registry.Family
	for _, f := range registry.Families() {
		if f.Name == name {
			fam = f
			break
		}
	}
	if fam == nil {
		t.Fatalf("%s=%q: not a registered family (the full name — `nat_num/nat_arith`)", envSourceFamily, name)
	}
	var only map[string]bool
	if spec := os.Getenv(envSourceEntries); spec != "" {
		only = make(map[string]bool)
		for _, n := range strings.Split(spec, ",") {
			only[n] = true
		}
	}
	results := openReplayResults(t)
	defer results.close()
	lookup := init.prepare(t, *indexPath != "" || *indexDigest != "")
	init.log(t)
	first := &init
	// Prooflink workers check the selected programs against the checkout.
	// A direct authoring check can also exercise a new, unsaved proof.
	var saved *familyPrograms
	if *indexPath != "" {
		saved = readFamilyPrograms(t, fam)
	}

	for _, e := range fam.Entries() {
		if only != nil && !only[e.Name] {
			continue
		}
		e := e
		if e.ServedAsAxiom() {
			// A card or the postulate has no proof to build: it is
			// served as its axiom to every member citing it (resolveDep),
			// the parent reports it skipped, and the cards gate checks
			// what a card must be.
			t.Run(e.Name, func(t *testing.T) {
				t.Skip("stated without a proof (a card, or the postulate), served as its axiom")
			})
			continue
		}
		t.Run(e.Name, func(t *testing.T) {
			results.write(replayRecord{Entry: e.Name, Key: e.Key, State: "started"})
			watchdog := time.AfterFunc(entryDeadline, func() {
				results.write(replayRecord{Entry: e.Name, Key: e.Key, State: "fail",
					Error: fmt.Sprintf("exceeded %s", entryDeadline)})
				fmt.Fprintf(os.Stderr, "source check for %s (%s): exceeded %s — the family child exits; every goroutine follows\n",
					e.Name, e.Key, entryDeadline)
				pprof.Lookup("goroutine").WriteTo(os.Stderr, 1)
				os.Exit(2)
			})
			defer watchdog.Stop()

			// Whistle-free invariant, attributed to the entry.
			whistle := openWhistleGate()
			defer whistle.close()

			var failures []string
			start := time.Now()
			rec := replayRecord{Entry: e.Name, Key: e.Key, State: "ok", Init: first}
			err := regenerateCertificate(t, e, lookup, &rec, saved)
			seconds := time.Since(start).Seconds()
			if err != nil {
				failures = append(failures, err.Error())
			}
			if n, cuts := whistle.fired(); n != 0 {
				failures = append(failures, fmt.Sprintf(
					"source check must be whistle-free; the divergence whistle fired %d time(s):%s", n, cuts))
			}
			rec.Seconds = seconds
			first = nil
			if len(failures) > 0 {
				rec.State, rec.Error = "fail", strings.Join(failures, "\n")
				t.Errorf("source check for %s (%s) failed: %s (%s)", e.Name, e.Key, rec.Error, rec.Timing)
			}
			results.write(rec)
		})
	}
}

// corpusFrontier is the trust frontier: a statement some entry states.
// Each entry is kernel-verified by its own force, in its family's
// process, so trusting it by statement is sound and bounds
// force at the corpus boundary; self is excluded inside regenerateCertificate
// (exceptSelf). A statement is elaborated once per process
// (ProofEntry.Statement), needs no LibraryThms, and is the form a cited
// entry's promise is declared at (resolveDep), so the one statement per
// entry is the whole boundary. A full build reads every statement here.
// Prooflink children use the verified index to read just the candidates
// on demand. Both compare the complete statement on a key hit.
func corpusFrontier() func(core.Prop) bool { return fullStatements().contains }

func fullStatements() statementLookup {
	for _, e := range registry.All() {
		e.Statement()
	}
	return registry.EntriesStating
}

// exceptSelf is frontier without the statement of top, the theorem the
// member under verification built: the member runs its own work, and
// every other entry is verified by its own force.
func exceptSelf(frontier func(core.Prop) bool, top core.Prop) func(core.Prop) bool {
	return func(s core.Prop) bool { return frontier(s) && !s.AlphaEquals(top) }
}

// runPatternEntryFilter returns the -run pattern's element at the
// family's entry level, compiled, or nil when the pattern stops before
// it. Go matches a -run pattern element by element against a subtest
// name's /-separated parts (testing/match.go; splitRegexp is its
// splitter), and the parent hands the entry element to the family's
// child so `-run 'TestSourceCheck/<family path>/<entry>$'` checks that
// entry and nothing around it. Go filters the reporting subtests by the
// same element, so a disagreement between the two readings would show
// as a NOT RUN entry, never a silent pass.
func runPatternEntryFilter(t *testing.T, fam *registry.Family) *regexp.Regexp {
	f := flag.Lookup("test.run")
	if f == nil || f.Value.String() == "" {
		return nil
	}
	elems := splitRegexp(f.Value.String())
	level := 1 + len(strings.Split(fam.Name, "/")) // TestSourceCheck / <family parts> / <entry>
	if level >= len(elems) {
		return nil
	}
	re, err := regexp.Compile(elems[level])
	if err != nil {
		t.Fatalf("-run %q: element %q: %v", f.Value.String(), elems[level], err)
	}
	return re
}

// splitRegexp splits a -run pattern at the slashes outside brackets and
// parentheses — Go's own splitter (testing/match.go), so an alternation
// spanning a slash reads here as it does there.
func splitRegexp(s string) []string {
	a := make([]string, 0, strings.Count(s, "/"))
	cs := 0
	cp := 0
	for i := 0; i < len(s); {
		switch s[i] {
		case '[':
			cs++
		case ']':
			if cs--; cs < 0 { // An unmatched ']' is legal.
				cs = 0
			}
		case '(':
			if cs == 0 {
				cp++
			}
		case ')':
			if cs == 0 {
				cp--
			}
		case '\\':
			i++
		case '/':
			if cs == 0 && cp == 0 {
				a = append(a, s[:i])
				s = s[i+1:]
				i = 0
				continue
			}
		}
		i++
	}
	return append(a, s)
}

// replayRecord is one line of a family child's results file.
type replayRecord struct {
	roots        []core.ThmCert // Process-local, never part of a worker report.
	RootCount    int            `json:"roots,omitempty"`
	ProgramBytes int            `json:"bytes,omitempty"`
	Entry        string         `json:"entry"`
	Key          string         `json:"key"`
	State        string         `json:"state"` // started | ok | fail
	Seconds      float64        `json:"seconds,omitempty"`
	Error        string         `json:"error,omitempty"`
	Init         *replayInit    `json:"init,omitempty"`
	Timing       memberTiming   `json:"timing,omitzero"`
}

// replayResults appends records to the child's results file. nil when
// no file was named (a direct XUGO_SOURCE_FAMILY invocation), and
// every method is nil-safe.
type replayResults struct {
	mu sync.Mutex
	f  *os.File
}

func openReplayResults(t *testing.T) *replayResults {
	path := os.Getenv(envSourceResults)
	if path == "" {
		return nil
	}
	f, err := os.OpenFile(path, os.O_WRONLY|os.O_CREATE|os.O_APPEND, 0o644)
	if err != nil {
		t.Fatalf("%s=%q: %v", envSourceResults, path, err)
	}
	return &replayResults{f: f}
}

func (r *replayResults) write(rec replayRecord) {
	if r == nil {
		return
	}
	line, err := json.Marshal(rec)
	if err != nil {
		panic(err)
	}
	r.mu.Lock()
	defer r.mu.Unlock()
	if _, err := r.f.Write(append(line, '\n')); err != nil {
		panic(err)
	}
}

func (r *replayResults) close() {
	if r != nil {
		r.f.Close()
	}
}

// readReplayResults checks a family child's results against its assignment.
func readReplayResults(t *testing.T, path string, batch []*registry.ProofEntry) map[string]replayRecord {
	data, err := os.ReadFile(path)
	if err != nil && !os.IsNotExist(err) {
		t.Fatalf("reading %s: %v", path, err)
	}
	expected := map[string]string{}
	for _, e := range batch {
		if e.ServedAsAxiom() {
			continue
		}
		if _, dup := expected[e.Name]; dup {
			t.Fatalf("duplicate source assignment for %s", e.Name)
		}
		expected[e.Name] = e.Key
	}
	last, err := replayVerdicts(data, expected)
	if err != nil {
		t.Errorf("results file %s: %v", path, err)
	}
	return last
}

// replayVerdicts requires one start and one terminal result per assigned
// proof. An interrupted child still leaves the completed records available
// for its parent's per-member diagnostics.
func replayVerdicts(data []byte, expected map[string]string) (map[string]replayRecord, error) {
	last := make(map[string]replayRecord)
	for _, line := range strings.Split(string(data), "\n") {
		if strings.TrimSpace(line) == "" {
			continue
		}
		var rec replayRecord
		if err := json.Unmarshal([]byte(line), &rec); err != nil {
			return last, fmt.Errorf("unreadable record %q: %w", line, err)
		}
		key, ok := expected[rec.Entry]
		if !ok || key != rec.Key {
			return last, fmt.Errorf("unexpected member or key %q (%s)", rec.Entry, rec.Key)
		}
		prev := last[rec.Entry].State
		if !(prev == "" && rec.State == "started" || prev == "started" && (rec.State == "ok" || rec.State == "fail")) {
			return last, fmt.Errorf("invalid source check state for %s: %q followed by %q", rec.Entry, prev, rec.State)
		}
		if rec.State == "ok" && (rec.RootCount < 1 || rec.ProgramBytes < 1) {
			return last, fmt.Errorf("no regenerated certificate for %s", rec.Entry)
		}
		last[rec.Entry] = rec
	}
	for name := range expected {
		if state := last[name].State; state != "ok" && state != "fail" {
			return last, fmt.Errorf("no terminal source check result for %s", name)
		}
	}
	return last, nil
}

// installBundles installs the process-global proof policy and every
// corpus lemma bundle an entry can reach. Every harness in this
// package calls it — the source worker, the family recorder and the
// recurate probe — and that is the point: one sequence, where copies
// would drift.
//
// Every omission in it fails the same silent way, which is why the drift is
// expensive. A missing bundle does not make the corresponding capability
// FORBIDDEN, it makes it un-installed: `capabilitySpec` misses,
// `ProofScope.allowsInstalled` returns false, the matching `ArithPolicy` field
// stays false however the entry was declared, and the closer then declines
// with a bare `ministep <X> failed` naming only the leaf. Nothing points at
// the harness.
//
// A capability installed in the source harness alone breaks recording with
// nothing noticing: the members that use it already hold their pb keys, so no
// recording run needs the bundle until a new member does, and that member
// passes the source check and cannot be recorded. The single call site closes the
// class: a new capability has one place to be added.
//
// Ordering is load-bearing and is documented per install below. Idempotent
// process-globals throughout (corpus.envOnce + the SetXLemmaBundle pattern),
// so calling it per entry-subprocess is safe.
func installBundles() {
	// Proof policy: NewProofScope applies each target's complete-graph
	// verdict (the capabilities the canonical graph denies it). The table
	// lives corpus-side (library/integrity/policy) and is installed, not
	// imported — so a missing install would not fail loudly, it would
	// silently skip the indirect-cycle check. Assert it landed.
	serve.InstallProofPolicy()
	if !proof.ProofPolicyInstalled() {
		panic("source check: proof policy not installed — the indirect-cycle " +
			"verdicts in NewProofScope would silently go unapplied")
	}
	// Nat: entries (the target or a transitive dependency) have
	// arithmetic-bottoming subgoals that omega's `Arith` ministep closes
	// through the bundle; without it they panic "omega: bundle-nil leaf …
	// no test placeholder fabricator is installed".
	serve.InstallNatBundle()
	// Real: same shape as nat. Entry constructors carry their target and
	// capability declarations in a lexical ProofScope, so foundation theorems
	// exclude circular bundle dispatch without ambient target state.
	serve.InstallRealBundle()
	// Int: the ℤ laws omega's int decision layer reads, which install
	// `arith:int` itself.
	serve.InstallIntBundle()
	// There is no word bundle: the words chapters close through the
	// ordinary channels — cites, def-unfold, omega — because their
	// statements are born at the `val` layer, where peeling the word TYPE
	// has no work object. Their builds here keep that ground
	// honest.
	// Structure ring: the algebra chapters' general laws and the
	// carrier instances (ℂ) the ring at a comm_ring / field fact reads.
	serve.InstallStructureRingBundle()
	// Diagram chase: the carrier laws a ByChase close is derived from,
	// installed as the manifest and the CLI install them, so a member
	// that closes a step by ByChase builds and records here as it
	// closes in a session.
	serve.InstallChaseBundle()
	// Record normal form: the record equations an instance is computed
	// with where it is handed over (prover/tactic, InstanceNormal).
	serve.InstallRecordNormal()
}

// warmBundles settles every installed bundle field under the corpus
// trust frontier (file header, "The lemma bundles are warmed first").
// Runs after installBundles, in every harness that installs: a field no
// corpus theorem backs fails the run here by name.
func warmBundles(t *testing.T, trusted func(core.Prop) bool) {
	t.Helper()
	report, err := serve.WarmBundles(context.Background(), trusted)
	if err != nil {
		t.Fatalf("%v", err)
	}
	t.Logf("bundle warm-up: %s", report)
}

// checkOneSource is the single-member source check: build the corpus-wide
// trust set and run regenerateCertificate on entry.
func checkOneSource(t *testing.T, entry *registry.ProofEntry) {
	if entry.ServedAsAxiom() {
		t.Skipf("%s is stated without a proof (a card, or the postulate), served as its axiom; no proof to build", entry.Name)
	}
	var init replayInit
	lookup := init.prepare(t, false)
	init.log(t)
	t.Logf("checking source for %s (%s)", entry.Name, entry.Key)
	var rec replayRecord
	defer func() { t.Logf("%s", rec.Timing) }()
	if err := regenerateCertificate(t, entry, lookup, &rec, nil); err != nil {
		t.Errorf("source check for %s (%s) failed: %v", entry.Name, entry.Key, err)
	}
}

// resolveDep returns the kernel certificate for a cited dep. The
// realized cert is pre-loaded into env.LibraryThms before the citing
// proof's Build runs; its own correctness is covered by its own replay.
//
// The force is BOUNDED by the same corpus-wide trust set the citing
// proof itself uses — so resolving a dep whose statement is in the set
// settles it from its statement instead of running its Build. Sound:
// the dep's own replay is what kernel-verifies it.
//
// **Entry→entry recursion.** `e.Build(env)` requires THAT entry's
// own deps pre-loaded in `env.LibraryThms` — the Build
// contract. We satisfy that here by recursively resolving each sub-dep
// into the same env before the Build call, so a multi-layer chain
// works without manual ordering; with the trust set covering every
// statement, the recursion bottoms out at the trust boundary
// at the lowest statement that matches, not at kernel axioms.
func resolveDep(ctx context.Context, env *proof.ProverEnv, e *registry.ProofEntry,
	trust func(core.Prop) bool) (proof.ThmCert, error) {
	cert, _ := core.ForceWithBoundary(ctx, dependencyPromise(env, e), trust)
	if cert.IsZero() {
		return proof.ThmCert{}, fmt.Errorf("dep %q ForceWithBoundary yielded nil cert", e.Name)
	}
	return cert, nil
}

// dependencyPromise leaves a dependency's force to its caller, so a nested
// dependency uses the builder's Forcer and inherits its trust boundary.
func dependencyPromise(env *proof.ProverEnv, e *registry.ProofEntry) core.Thm {
	// A card or the postulate is served as its axiom, exactly as the
	// corpus seam serves it to a session (library/serve): there is no
	// Build to wrap. The citing proof builds on it; the corpus
	// is sound relative to its postulate and its cards.
	if e.ServedAsAxiom() {
		return serve.EntryAxiom(e)
	}
	// **Why a Promise wrapper around Build.** Build is EAGER — it runs
	// every section of the proof, even for transitive deps that the
	// trust set could settle by statement alone. Wrapping the Build in
	// `core.Promise(stmt, builder)` defers the work to force time;
	// `ForceWithBoundary` then checks the trust set FIRST and, if the
	// statement is trusted, settles directly from the statement without
	// running the builder (core/force.go: _PromiseCell.force).
	//
	// The promise is declared at the entry's statement — the form the
	// entry's own file signs, binder order included, which is what
	// ground-cite witness tuples are read against
	// (prover/proof/witness_order.go). The frontier trusts it, and the
	// settle gate α-checks the built theorem against it.
	return core.Promise(e.Statement().Prop, func(f core.Forcer) core.ThmCert {
		// Sub-deps are resolved only when the trust check at force time
		// DID NOT short-circuit; for a trusted statement this whole
		// closure is skipped.
		for _, sub := range e.ServedDeps() {
			if _, ok := env.LibraryThms[sub.Name]; ok {
				continue
			}
			subCert := f.Force(dependencyPromise(env, sub))
			registry.InstallLibraryDep(env, sub, subCert)
		}
		// Arm the DEP's own identity around its Build (entry Builds
		// read env.Scope via NewScriptForEntry); restore the caller's
		// scope after.
		prev, prevForcer := env.Scope, env.Forcer
		env.Scope = proof.NewProofScope(core.PropKey(e.Key))
		env.Forcer = &f
		defer func() { env.Scope, env.Forcer = prev, prevForcer }()
		thm, _ := e.Build.Fn(env)
		return f.Force(core.AsThm(thm))
	})
}

// newEntryEnv builds the env an entry's Build runs in: it binds no
// library theorem, and the corpus entries the build reads are served
// on call (the returned library, the env's LibraryResolver) — a cite,
// an induction or recursion principle, a served row alike, each a read
// of the entry that serves the name and noted as one. It is the ONE
// construction the source harness and the family recorder share, and it
// must stay one: a recording is read back in the source check's env, and
// every key it writes is computed over goals that env builds. The
// `induction` tactic names a case's constructor arguments after the
// principle's own binders, so a principle served in one spelling at
// record time and another in the source check makes a leaf carrying such an
// argument two sequents. The CNF certificate key is canonical over
// free-variable names and hides the split; the conditioning plan's key
// (the bare leaf's goal AlphaKey) is not — every plan recorded on such
// a leaf misses in the source check, the leaf reaches the refuter un-conditioned,
// and the certificate misses too.
//
// deps says which entries the build is served: the whole corpus for a
// recording, which observes what the proof reads, or exactly a list
// for a source check, which serves the record (_EntryDeps).
//
// Deps are resolved in a THROWAWAY env: building a dep may install its
// CNF cache and flip that env strict, which would refuse the entry's
// own live refutes. The forced ThmCert is env-independent (it carries
// its own proof / trust-mint), so only the certs move into the
// entry's env. depTrust is the caller's frontier — an over-approximation
// with no self exclusion is fine here, because the library never serves
// the member itself. What a caller adds on top — the family's strict
// store, or a warm non-strict one with a capture — is its mode.
func newEntryEnv(t *testing.T, ctx context.Context, e *registry.ProofEntry,
	depTrust func(core.Prop) bool, deps _EntryDeps) (*proof.ProverEnv, *_EntryLibrary) {
	lib := &_EntryLibrary{
		ctx:     ctx,
		member:  e,
		deps:    deps,
		depEnv:  testenv.MakeT(t),
		trust:   depTrust,
		certs:   map[*registry.ProofEntry]proof.ThmCert{},
		read:    map[*registry.ProofEntry]bool{},
		refused: map[*registry.ProofEntry]bool{},
	}
	if !deps.everyEntry {
		lib.allowed = make(map[*registry.ProofEntry]bool, len(deps.only))
		for _, d := range deps.only {
			lib.allowed[d] = true
		}
	}

	env := testenv.MakeT(t)
	env.LibraryResolver = lib.resolve
	return env, lib
}

// _EntryDeps says which corpus entries a member's build is served:
// every entry but the member itself (a recording, which observes what
// the proof reads), or exactly a list (a source check, which serves the
// record).
type _EntryDeps struct {
	everyEntry bool
	only       []*registry.ProofEntry
}

// recordingDeps serves a recording: the whole corpus, the member
// excepted — what a session's corpus env binds, by Name and by
// ServesAs (library/serve).
var recordingDeps = _EntryDeps{everyEntry: true}

// servedDeps serves a source build of e: exactly its dependencies.
func servedDeps(e *registry.ProofEntry) _EntryDeps { return _EntryDeps{only: e.ServedDeps()} }

// buildDeps is what a recording serves e: the whole corpus when e's
// dependencies are recorded, and its declared Deps when they are not (a
// definition door's entries, whose Deps are their inputs).
func buildDeps(e *registry.ProofEntry) _EntryDeps {
	if e.DepsRecorded() {
		return recordingDeps
	}
	return servedDeps(e)
}

// _EntryLibrary is a member env's LibraryResolver. A read of a corpus
// entry — by its registered name (a cite) or by the library name it
// ServesAs (a principle, a served row) — resolves the entry's
// certificate in the throwaway env (resolveDep, bounded at the trust
// frontier), serves it, and notes the entry: what the build read is
// the member's dependency record. An entry outside the served list is
// a miss, noted as refused; the member itself is never served.
type _EntryLibrary struct {
	ctx     context.Context
	member  *registry.ProofEntry
	deps    _EntryDeps
	allowed map[*registry.ProofEntry]bool
	depEnv  *proof.ProverEnv
	trust   func(core.Prop) bool

	mu      sync.Mutex
	certs   map[*registry.ProofEntry]proof.ThmCert
	read    map[*registry.ProofEntry]bool
	refused map[*registry.ProofEntry]bool
}

func (l *_EntryLibrary) resolve(name string) (proof.Thm, bool) {
	d, ok := registry.ByName(name)
	if !ok {
		d, ok = registry.ByServesAs(name)
	}
	if !ok || d == l.member {
		return nil, false
	}
	l.mu.Lock()
	defer l.mu.Unlock()
	if !l.deps.everyEntry && !l.allowed[d] {
		l.refused[d] = true
		return nil, false
	}
	l.read[d] = true
	if cert, ok := l.certs[d]; ok {
		return cert, true
	}
	cert, err := resolveDep(l.ctx, l.depEnv, d, l.trust)
	if err != nil {
		panic(fmt.Sprintf("%s reads %s, which does not resolve: %v", l.member.Name, d.Name, err))
	}
	l.certs[d] = cert
	return cert, true
}

// Read is the entries the build read, by registered name, sorted.
func (l *_EntryLibrary) Read() []string { return l.names(l.read) }

// Refused is the corpus entries the build read and was not served —
// reads outside the recorded list — by registered name, sorted.
func (l *_EntryLibrary) Refused() []string { return l.names(l.refused) }

func (l *_EntryLibrary) names(set map[*registry.ProofEntry]bool) []string {
	l.mu.Lock()
	defer l.mu.Unlock()
	out := make([]string, 0, len(set))
	for d := range set {
		out = append(out, d.Name)
	}
	sort.Strings(out)
	return out
}

// refusedReads names, ahead of err, the entries a source build read
// off its served list — the cause a "no library theorem is bound"
// panic leaves out. err itself when there are none.
func refusedReads(e *registry.ProofEntry, lib *_EntryLibrary, err error) error {
	if lib == nil {
		return err
	}
	refused := lib.Refused()
	if len(refused) == 0 {
		return err
	}
	if e.DepsRecorded() {
		return fmt.Errorf("%s reads %v, which its recorded deps do not list — re-record the member "+
			"(%s=%s): %w", e.Name, refused, envRecordFamily, e.Name, err)
	}
	return fmt.Errorf("%s reads %v, which its Deps do not declare: %w", e.Name, refused, err)
}

// checkRecordedDeps is the dependency drift gate: the entries a proved
// member's build read must be exactly its record (recorded reports the
// record exists). The record IS the member's dependency edges — the
// DAG, the manifest, the index and the session seam read them — so a
// read off it is an edge nothing else sees, and an entry on it the
// build no longer reads is an edge that is not there.
func checkRecordedDeps(e *registry.ProofEntry, lib *_EntryLibrary, record []string, recorded bool) error {
	if err := refusedReads(e, lib, nil); err != nil {
		return err
	}
	if !e.DepsRecorded() {
		return nil
	}
	read := lib.Read()
	if !recorded {
		if len(read) == 0 {
			return nil
		}
		return fmt.Errorf("%s reads %v but the family blob records no deps for it — record the member (%s=%s)",
			e.Name, read, envRecordFamily, e.Name)
	}
	if strings.Join(record, " ") != strings.Join(read, " ") {
		return fmt.Errorf("%s's dependencies drifted: recorded %v, this build read %v — re-record the member (%s=%s)",
			e.Name, record, read, envRecordFamily, e.Name)
	}
	return nil
}

// regenerateCertificate builds and forces every root using strict CNF
// inputs. A prooflink worker also checks the saved program against those
// roots, allowing a different derivation with the same assumptions.
func regenerateCertificate(t *testing.T, e *registry.ProofEntry, lookup statementLookup, rec *replayRecord, saved *familyPrograms) (err error) {
	if err := buildMember(t, e, lookup, rec, true); err != nil {
		return err
	}
	defer func() {
		if r := recover(); r != nil {
			err = fmt.Errorf("regenerating %s: %v\n%s", e.Name, r, debug.Stack())
		}
	}()
	data := proofcert.Encode(e.Name, rec.roots, certificateResolver(e, lookup))
	check := func(program []byte) error {
		got, err := replayProgram(e, lookup, e.DepEntries(), registry.RecordedCapabilities(e), program, len(rec.roots))
		if err != nil {
			return err
		}
		return proofcert.Compare(rec.roots, got)
	}
	if err := check(data); err != nil {
		return fmt.Errorf("regenerated certificate: %w", err)
	}
	if saved != nil {
		p, err := saved.member(e)
		if err != nil {
			return err
		}
		if int(p.Roots) != len(rec.roots) {
			return fmt.Errorf("saved certificate has %d roots, source has %d, re-record %s", p.Roots, len(rec.roots), e.Name)
		}
		stored, err := p.Unpack()
		if err != nil {
			return fmt.Errorf("saved certificate of %s: %w", e.Name, err)
		}
		// Equivalent programs may take different proof paths. Compare
		// their actual roots and assumption doors when the bytes differ.
		if !bytes.Equal(stored, data) {
			if err := check(stored); err != nil {
				return fmt.Errorf("saved certificate differs from source, re-record %s: %w", e.Name, err)
			}
		}
	}
	rec.RootCount, rec.ProgramBytes = len(rec.roots), len(data)
	t.Logf("regenerated %s roots=%d bytes=%d", e.Name, rec.RootCount, rec.ProgramBytes)
	return nil
}

// A strict source build installs even an empty CNF store. A definition-only
// family can have no recorded rows, and a refute must still fail closed.
func buildMember(t *testing.T, e *registry.ProofEntry, lookup statementLookup, rec *replayRecord, strictEmpty bool) (err error) {
	timing := &rec.Timing
	start := time.Now()
	frontier := lookup.contains
	if e.ProofOmitted() {
		return fmt.Errorf("%s has no proof body in this worker, link %s", e.Name, e.Family().Name)
	}
	var lib *_EntryLibrary
	defer func() {
		if r := recover(); r != nil {
			// Keep the stack. A `utils.Assert` failure names its own
			// site; the frames above it say which Action reached it,
			// which is otherwise a multi-step bisect over a ~12 s build
			// per round.
			err = refusedReads(e, lib, fmt.Errorf("panic: %v\n%s", r, debug.Stack()))
		}
	}()
	ctx := context.Background()

	var env *proof.ProverEnv
	env, lib = newEntryEnv(t, ctx, e, frontier, servedDeps(e))

	// Only the standalone build audit allows a live refutation when a
	// family has no recorded inputs. Source checks always require a hit.
	if family := e.Family(); family.CNFStore() != nil {
		env.InstallCNFStore(family.CNFStore())
	} else if strictEmpty {
		env.InstallCNFCache(nil)
	} else {
		t.Logf("family %s pb is empty_set — %s built NON-STRICT: refutes (if any) ran live and this green says nothing about them. Measure the family (writes the recorded_members marker even at zero keys):\n  XUGO_FAMILY_GC=%s go test -count=1 -v -run TestRecordFamily ./library/integrity/gates/",
			family.Name, e.Name, family.Name)
	}

	if err := checkKeyMinted(e); err != nil {
		return err
	}

	// Arm proof identity from the registry entry: entry Builds read it
	// via NewScriptForEntry — the proof file never spells its own key.
	env.Scope = proof.NewProofScope(core.PropKey(e.Key))

	timing.Setup = time.Since(start)
	start = time.Now()
	top, built := e.Build.Fn(env)
	timing.Build = time.Since(start)
	dumpProofTree(t, built)
	certs, err := timedForceMember(ctx, e, top, built, frontier, timing)
	if err != nil {
		return err
	}
	start = time.Now()
	defer func() { timing.Checks = time.Since(start) }()
	capabilities, measured := e.Family().RecordedCapabilities()[e.Name]
	if err := checkRecordedCapabilities(e, env.Scope.Used(), capabilities, measured); err != nil {
		return err
	}
	record, recorded := e.Family().RecordedDeps()[e.Name]
	if err := checkRecordedDeps(e, lib, record, recorded); err != nil {
		return err
	}
	unfolds, opened := e.Family().RecordedUnfolds()[e.Name]
	if err := checkRecordedUnfolds(e, unfoldedDefiners(e, env.Scope), unfolds, opened); err != nil {
		return err
	}
	// Last: it reads the member's recorded edges, which the three gates
	// above have just held to what this build did.
	if err := checkAssumptions(e, e.DepEntries(), capabilities, certs, lookup); err != nil {
		return err
	}
	rec.roots = certs
	return nil
}

// forceMember holds a built member's top to the entry's statement and
// forces the member — every section, then the top — under the
// corpus-wide trust frontier with the member's own statement left out
// of it. It returns the certificates, the top's last.
//
// top and the sections come out of the member's Build, code the source check
// does not trust: a type there can embed a theorem and answer every
// exported method itself, its statement and its key included. So top is
// read as its kernel value (core.AsThm) before anything is asked of it,
// that value is held to the entry's statement (checkBuiltIdentity), and
// core forces it: the certificate that comes back is the kernel's, of
// the statement just checked, whatever the build handed back and
// however it answers. What the certificates assume is the caller's last
// check (checkAssumptions).
func forceMember(ctx context.Context, e *registry.ProofEntry, top proof.Thm, built *proof.Proof,
	frontier func(core.Prop) bool) ([]core.ThmCert, error) {
	return timedForceMember(ctx, e, top, built, frontier, &memberTiming{})
}

func timedForceMember(ctx context.Context, e *registry.ProofEntry, top proof.Thm, built *proof.Proof,
	frontier func(core.Prop) bool, timing *memberTiming) ([]core.ThmCert, error) {
	start := time.Now()
	top = core.AsThm(top)
	if err := checkBuiltIdentity(e, top); err != nil {
		return nil, err
	}

	// Trust the corpus-wide frontier EXCEPT self. self must run its own
	// work (it's the entry being verified); every other entry is verified
	// by its own force.
	trust := exceptSelf(frontier, top)

	timing.Identity = time.Since(start)
	start = time.Now()
	var certs []core.ThmCert
	for _, s := range built.SectionThms() {
		cert, _ := core.ForceWithBoundary(ctx, s, trust)
		certs = append(certs, cert)
	}
	timing.Sections = time.Since(start)
	start = time.Now()
	cert, _ := core.ForceWithBoundary(ctx, top, trust)
	timing.Top = time.Since(start)
	return append(certs, cert), nil
}

// checkAssumptions holds what a member's certificates assume to
// the member's place in the corpus's graph. A certificate lists every
// statement that entered it without a rule deriving it (core's
// ThmCert.Assumes), whichever force settled it and whenever: a
// dependency the frontier trusted, a bundle field's root the warm-up
// settled, a card's axiom. The check trusts every other entry's
// statement, so that list is the member's real edges, and the corpus's
// soundness is those edges being the ones the graph records: an edge
// the record lacks is one the cycle scan never saw. So each assumption
// must be the statement of an entry in the member's cone — an entry its
// dependencies reach, or one in the foundation of a capability an entry
// of the cone records — and never the member's own, and never a
// TestThm. deps and capabilities are the member's own edges as its
// record has them: the registry's for a source check, the blob's the recorder
// is about to write for a recording.
//
// Which entry an assumption is, whether it is the member's own, and
// whether it was checked already are each answered by comparing
// statements: a key files the statements to compare and settles none of
// the three (core.PropKey).
func checkAssumptions(e *registry.ProofEntry, deps []*registry.ProofEntry, capabilities []string, certs []core.ThmCert, lookup statementLookup) error {
	own := e.Statement().Prop
	var cone *_Cone
	type _AssumptionKey struct {
		statement core.PropKey
		door      core.AssumptionDoor
	}
	checked := map[_AssumptionKey][]core.Prop{}
	var findings []string
	for _, cert := range certs {
		for _, a := range cert.Assumes() {
			assumption := _AssumptionKey{a.Statement.AlphaKey(), a.Door}
			if utils.Any(checked[assumption], a.Statement.AlphaEquals) {
				continue
			}
			checked[assumption] = append(checked[assumption], a.Statement)
			switch stating := lookup(a.Statement); {
			case a.Door == core.TestDoor:
				findings = append(findings, fmt.Sprintf("a TestThm of %s", prop.PrintProp(a.Statement)))
			case a.Statement.AlphaEquals(own):
				findings = append(findings, fmt.Sprintf("its own statement, through %s", a.Door))
			case len(stating) == 0:
				findings = append(findings, fmt.Sprintf("%s, through %s, which no entry states", prop.PrintProp(a.Statement), a.Door))
			default:
				if cone == nil {
					cone = coneOf(deps, capabilities)
				}
				if !utils.Any(stating, cone.holds) {
					findings = append(findings, fmt.Sprintf("%s, through %s, which is outside its dependencies and the foundations of the capabilities they record",
						stating[0].Name, a.Door))
				}
			}
		}
	}
	if len(findings) == 0 {
		return nil
	}
	sort.Strings(findings)
	return fmt.Errorf("%s's certificate assumes what its recorded edges do not account for:\n    %s",
		e.Name, strings.Join(findings, "\n    "))
}

// _Cone is what an entry may stand on: the entries its dependencies
// reach, and the foundations of the capabilities it and they record.
type _Cone struct {
	entries     map[*registry.ProofEntry]bool
	foundations []map[core.PropKey]bool
}

// coneOf is the cone of a member whose own edges are deps and
// capabilities.
func coneOf(deps []*registry.ProofEntry, capabilities []string) *_Cone {
	cone := &_Cone{entries: map[*registry.ProofEntry]bool{}}
	specs := proof.DependencyCapabilitySnapshot()
	recorded := map[string]bool{}
	record := func(names []string) {
		for _, name := range names {
			if !recorded[name] {
				recorded[name] = true
				cone.foundations = append(cone.foundations, specs[name].Foundation)
			}
		}
	}
	var reach func(ds []*registry.ProofEntry)
	reach = func(ds []*registry.ProofEntry) {
		for _, d := range ds {
			if !cone.entries[d] {
				cone.entries[d] = true
				record(d.Family().RecordedCapabilities()[d.Name])
				reach(d.DepEntries())
			}
		}
	}
	record(capabilities)
	reach(deps)
	return cone
}

func (c *_Cone) holds(x *registry.ProofEntry) bool {
	if c.entries[x] {
		return true
	}
	for _, foundation := range c.foundations {
		if foundation[core.PropKey(x.Key)] {
			return true
		}
	}
	return false
}

// checkKeyMinted refuses an entry registered without a Key — it carries
// the unminted sentinel — and hands the author the paste-ready value,
// the statement's normalized key, instead of building under a bogus
// identity.
func checkKeyMinted(e *registry.ProofEntry) error {
	if !strings.HasPrefix(e.Key, registry.UnmintedKeyPrefix) {
		return nil
	}
	k := e.Statement().Key()
	field, where := keySpelling(e)
	return fmt.Errorf("entry %s has no Key — its statement's normalized key is %s; paste  %s: %q  into %s",
		e.Name, k, field, string(k), where)
}

// checkBuiltIdentity is the identity cross-check on a built member —
// entry metadata is verified, not trusted. Statement-level, cheap,
// before the heavy force:
// (1) the built theorem IS the declared statement: α-equal to it after
// Normalize, the two normal forms compared and not their keys
// (core.PropKey), and nothing weaker. A Theorem or Sections member
// builds the headline it states, so a mismatch here is a member
// stating one theorem and proving another.
// (2) Key is the statement's own normalized key (the minting rule).
func checkBuiltIdentity(e *registry.ProofEntry, top proof.Thm) error {
	st := e.Statement()
	// The common case is the headline itself. Compare kernel values
	// directly before paying for a second normalization of the same term.
	top = core.AsThm(top)
	if !top.AlphaEquals(st.Prop) {
		normTop, _ := prop.Normalize(top)
		if !normTop.AlphaEquals(st.Normalized()) {
			return fmt.Errorf("built theorem %s (key %s) is not the entry's declared statement %s (key %s): not α-equal after Normalize",
				prop.PrintProp(normTop), normTop.AlphaKey(), prop.PrintProp(st.Normalized()), st.Key())
		}
	}
	if got := string(st.Key()); got != e.Key {
		field, where := keySpelling(e)
		return fmt.Errorf("entry Key %s is not the statement's own normalized key %s — paste  %s: %q  into %s", e.Key, got, field, got, where)
	}
	return nil
}

// checkRecordedCapabilities is the capability drift gate: what a member's
// build was observed to use must be what the family blob records for it
// (recorded, ok: the blob's row, and whether it has one).
// The record IS the member's capability edges in the dependency manifest,
// so an unrecorded use is an edge the canonical dependency graph never saw,
// and a use the record no longer matches is a witness computed on stale
// edges.
func checkRecordedCapabilities(e *registry.ProofEntry, used, recorded []string, ok bool) error {
	if !ok {
		if len(used) == 0 {
			return nil
		}
		return fmt.Errorf("%s uses %v but the family blob records no capability use for it — "+
			"record the member (XUGO_RECORD_FAMILY=%s) so the dependency manifest sees the use, "+
			"then regenerate the policy witness (go generate ./library/integrity/manifest)",
			e.Name, used, e.Name)
	}
	if strings.Join(recorded, " ") != strings.Join(used, " ") {
		return fmt.Errorf("%s's capability use drifted: recorded %v, this build used %v — "+
			"re-record the member (XUGO_RECORD_FAMILY=%s) and regenerate the policy witness",
			e.Name, recorded, used, e.Name)
	}
	return nil
}

// unfoldedDefiners are the entries defining the constants a member's
// build opened by their definitions (ProofScope.Unfolded), by
// registered name, sorted. A constant the logic defines before any
// chapter has no entry, and a member opening the constant its own
// entry defines stands on nothing else by it.
func unfoldedDefiners(e *registry.ProofEntry, scope *proof.ProofScope) []string {
	names := []string{}
	for _, constant := range scope.Unfolded() {
		if d := registry.Definer(constant); d != nil && d != e {
			names = append(names, d.Name)
		}
	}
	slices.Sort(names)
	return slices.Compact(names)
}

// checkRecordedUnfolds is the drift gate of the definitions a proved
// member opens: the entries defining the constants its build unfolded
// must be the ones the family blob records for it (recorded, ok: the
// blob's row, and whether it has one). The record IS those edges of
// the member's dependency graph (ProofEntry.DepEntries), so an
// unrecorded opening is a definition the graph does not show the member
// standing on, and a recorded one the build no longer makes is an edge
// that is not there.
func checkRecordedUnfolds(e *registry.ProofEntry, opened, recorded []string, ok bool) error {
	if !e.DepsRecorded() {
		return nil
	}
	if !ok {
		if len(opened) == 0 {
			return nil
		}
		return fmt.Errorf("%s opens the definitions %v but the family blob records no unfolds for it — record the member (%s=%s)",
			e.Name, opened, envRecordFamily, e.Name)
	}
	if strings.Join(recorded, " ") != strings.Join(opened, " ") {
		return fmt.Errorf("%s's unfolds drifted: recorded %v, this build opened %v — re-record the member (%s=%s)",
			e.Name, recorded, opened, envRecordFamily, e.Name)
	}
	return nil
}

// dumpProofTree prints a built member's proof tree — every node's
// ministep and goal, in preorder — when XUGO_DUMP_STEPS is set. Both
// harnesses call it right after Build, so the two trees a member gets
// under recording and source checking can be diffed line for line: the
// instrument that separates "a different name" from "a different goal"
// when the two disagree about a leaf.
func dumpProofTree(t *testing.T, built *proof.Proof) {
	if os.Getenv(envDumpSteps) == "" {
		return
	}
	var walk func(n *GoalStackNode, depth int)
	walk = func(n *GoalStackNode, depth int) {
		t.Logf("%s%s  ⊢  %s", strings.Repeat("  ", depth), n.StepDescription(), abbreviateGoalForDump(n.Goal))
		for c := range n.ChildrenIter() {
			walk(c, depth+1)
		}
	}
	for root := range built.SectionIter() {
		walk(root, 0)
	}
}

// abbreviateGoalForDump keeps a dumped goal to one readable line.
func abbreviateGoalForDump(p core.Prop) string {
	str := prop.PrintProp(p)
	if len(str) > 200 {
		return str[:200] + "…"
	}
	return str
}
