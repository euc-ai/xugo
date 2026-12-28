package gates

import (
	"bytes"
	"cmp"
	"encoding/json"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"slices"
	"sync"
	"testing"
	"time"

	"github.com/euc-ai/xugo/library/registry"
)

// A timing file is a scheduling hint only. Names, keys and results
// always come from the current assignment and its child.
type replayHistory struct {
	Host    string
	Members map[string][]time.Duration
	Startup []time.Duration
}

func loadHistory(t *testing.T, path string) replayHistory {
	host := fmt.Sprintf("%s/%s/%d", runtime.GOOS, runtime.GOARCH, runtime.NumCPU())
	empty := replayHistory{Host: host, Members: map[string][]time.Duration{}}
	if path == "" {
		return empty
	}
	b, err := os.ReadFile(path)
	if os.IsNotExist(err) {
		return empty
	}
	var h replayHistory
	if err != nil || json.Unmarshal(b, &h) != nil || h.Host != host || h.Members == nil {
		t.Logf("ignoring unreadable or incompatible replay history %s", path)
		return empty
	}
	return h
}

func (h replayHistory) save(path string) error {
	b, err := json.Marshal(h)
	if err != nil {
		return err
	}
	f, err := os.CreateTemp(filepath.Dir(path), ".replay-*")
	if err != nil {
		return err
	}
	defer os.Remove(f.Name())
	_, err = f.Write(b)
	if closeErr := f.Close(); err == nil {
		err = closeErr
	}
	if err != nil {
		return err
	}
	return os.Rename(f.Name(), path)
}

func sample(previous []time.Duration, d time.Duration) []time.Duration {
	if d <= 0 {
		return previous
	}
	return append(previous[max(0, len(previous)-4):], d)
}

func median(samples []time.Duration) time.Duration {
	var good []time.Duration
	for _, d := range samples {
		if d > 0 && d <= entryDeadline {
			good = append(good, d)
		}
	}
	if len(good) == 0 {
		return 0
	}
	slices.Sort(good)
	return (good[(len(good)-1)/2] + good[len(good)/2]) / 2
}

// costs is the estimated regeneration time of an entry of fam: the
// median of its samples, the family's median where it has none, 100 ms
// where the family has none either, and nothing for an entry served as
// its axiom.
func (h replayHistory) costs(fam *registry.Family) func(*registry.ProofEntry) time.Duration {
	var known []time.Duration
	for _, e := range fam.Entries() {
		if d := median(h.Members[e.Name]); d > 0 {
			known = append(known, d)
		}
	}
	fallback := median(known)
	if fallback == 0 {
		fallback = 100 * time.Millisecond
	}
	return func(e *registry.ProofEntry) time.Duration {
		if e.ServedAsAxiom() {
			return 0
		}
		if d := median(h.Members[e.Name]); d > 0 {
			return d
		}
		return fallback
	}
}

// estimate is the cost of one child checking batch: a startup and the
// batch's entries.
func (h replayHistory) estimate(fam *registry.Family, batch []*registry.ProofEntry) time.Duration {
	cost := h.costs(fam)
	total := median(h.Startup)
	for _, e := range batch {
		total += cost(e)
	}
	return total
}

// chunkBudget is the estimated regeneration time a child's assignment
// is closed at, and chunkEntries the number of proofs it is closed at
// whatever their estimate: a family past either runs as several
// children (file header, "ONE PROCESS PER CHUNK").
const (
	chunkBudget  = 150 * time.Second
	chunkEntries = 64
)

// chunks cuts a family's selected entries into its children's
// assignments, in registration order: a chunk is closed before the
// proof that would take it past chunkBudget or chunkEntries. A proof
// estimated above the budget is a chunk of its own, and an entry served
// as its axiom costs nothing and rides with the chunk it falls in.
func (h replayHistory) chunks(fam *registry.Family, batch []*registry.ProofEntry) []sourceChunk {
	cost := h.costs(fam)
	var out []sourceChunk
	var current []*registry.ProofEntry
	var spent time.Duration
	proofs := 0
	for _, e := range batch {
		c := cost(e)
		if !e.ServedAsAxiom() {
			if proofs > 0 && (spent+c > chunkBudget || proofs == chunkEntries) {
				out = append(out, sourceChunk{batch: current, estimate: h.estimate(fam, current)})
				current, spent, proofs = nil, 0, 0
			}
			proofs++
		}
		current = append(current, e)
		spent += c
	}
	return append(out, sourceChunk{batch: current, estimate: h.estimate(fam, current)})
}

type replayInit struct {
	Process, Statements, Records, Install, Warm time.Duration
}

func (i replayInit) total() time.Duration {
	return i.Process + i.Statements + i.Records + i.Install + i.Warm
}

type memberTiming struct {
	Setup, Build, Identity, Sections, Top, Checks time.Duration
}

func (m memberTiming) String() string {
	return fmt.Sprintf("setup=%s build=%s identity=%s sections=%s top=%s checks=%s",
		m.Setup, m.Build, m.Identity, m.Sections, m.Top, m.Checks)
}

// Registration finishes before Go releases any parallel subtest. Dispatch
// independently of which reporting subtest resumes first, even at -parallel 1.
type replayQueue struct {
	once  sync.Once
	tasks []*replayTask
}

type replayTask struct {
	cmd           *exec.Cmd
	path          string
	done          chan struct{}
	output        bytes.Buffer
	err           error
	estimate      time.Duration
	wait, elapsed time.Duration
	records       map[string]replayRecord
}

// start runs the queue's tasks, the costliest estimate first and in
// registration order among equals, at most limit of them at once.
func (q *replayQueue) start(limit int) {
	slices.SortStableFunc(q.tasks, func(a, b *replayTask) int { return cmp.Compare(b.estimate, a.estimate) })
	go q.dispatch(limit)
}

func (q *replayQueue) dispatch(limit int) {
	slots := make(chan struct{}, limit)
	ready := time.Now()
	for _, task := range q.tasks {
		slots <- struct{}{}
		start := time.Now()
		task.wait = start.Sub(ready)
		task.cmd.Env = append(task.cmd.Env, fmt.Sprintf("XUGO_SOURCE_START=%d", start.UnixNano()))
		task.cmd.Stdout, task.cmd.Stderr = &task.output, &task.output
		err := task.cmd.Start()
		go func() {
			if err == nil {
				err = task.cmd.Wait()
			}
			task.err, task.elapsed = err, time.Since(start)
			close(task.done)
			<-slots
		}()
	}
}

// Cleanup runs after all reporting subtests, including when the parent
// was filtered. Only a successful run contributes timing samples.
func (q *replayQueue) remember(t *testing.T, h replayHistory, path string) {
	if path == "" || t.Failed() || len(q.tasks) == 0 {
		return
	}
	for _, task := range q.tasks {
		var startup time.Duration
		for name, r := range task.records {
			h.Members[name] = sample(h.Members[name], time.Duration(r.Seconds*1e9))
			if r.Init != nil {
				startup = r.Init.total()
			}
		}
		h.Startup = sample(h.Startup, startup)
	}
	if err := h.save(path); err != nil {
		t.Logf("cannot save replay history: %v", err)
	}
}

func (i *replayInit) prepare(t *testing.T, indexed bool) statementLookup {
	t.Helper()
	var lookup statementLookup
	if indexed {
		start := time.Now()
		lookup = familyStatements(t)
		i.Statements = time.Since(start)
		start = time.Now()
		for _, f := range registry.Families() {
			f.PreloadVerifiedRecords()
		}
		i.Records = time.Since(start)
	}
	start := time.Now()
	installBundles()
	i.Install = time.Since(start)
	if lookup == nil {
		start = time.Now()
		lookup = fullStatements()
		i.Statements = time.Since(start)
	}
	start = time.Now()
	warmBundles(t, lookup.contains)
	i.Warm = time.Since(start)
	return lookup
}

func (i replayInit) log(t *testing.T) {
	if i.Process != 0 {
		t.Logf("process=%s", i.Process)
	}
	t.Logf("statements=%s verified-records=%s install=%s warm=%s",
		i.Statements, i.Records, i.Install, i.Warm)
}
