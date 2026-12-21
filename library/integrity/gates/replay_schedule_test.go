package gates

import (
	"bytes"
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

func (h replayHistory) estimate(job familyJob) time.Duration {
	var known []time.Duration
	for _, e := range job.fam.Entries() {
		if d := median(h.Members[e.Name]); d > 0 {
			known = append(known, d)
		}
	}
	fallback := median(known)
	if fallback == 0 {
		fallback = 100 * time.Millisecond
	}
	total := median(h.Startup)
	for _, e := range job.batch {
		if e.ServedAsAxiom() {
			continue
		}
		d := median(h.Members[e.Name])
		if d == 0 {
			d = fallback
		}
		total += d
	}
	return total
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
	incremental   *replayTask
	selected      []*registry.ProofEntry
	cmd           *exec.Cmd
	path          string
	done          chan struct{}
	output        bytes.Buffer
	err           error
	wait, elapsed time.Duration
	records       map[string]replayRecord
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
