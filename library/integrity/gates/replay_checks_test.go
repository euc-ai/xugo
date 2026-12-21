package gates

import (
	"os"
	"os/exec"
	"path/filepath"
	"slices"
	"testing"
	"time"

	"github.com/euc-ai/xugo/library/registry"
	"github.com/stretchr/testify/require"
)

func TestReplayEstimates(t *testing.T) {
	a, ok := registry.ByName("nat_arith.AddSym")
	require.True(t, ok)
	b, ok := registry.ByName("nat_arith.AddZero")
	require.True(t, ok)
	path := filepath.Join(t.TempDir(), "times")
	h := loadHistory(t, path)
	job := familyJob{fam: a.Family(), batch: []*registry.ProofEntry{a}}
	require.Equal(t, 100*time.Millisecond, h.estimate(job))
	h.Members[a.Name] = []time.Duration{time.Second, 2 * time.Second, 90 * time.Second}
	h.Startup = []time.Duration{time.Second}
	require.Equal(t, 3*time.Second, h.estimate(job))
	job.batch = append(job.batch, b)
	require.Equal(t, 5*time.Second, h.estimate(job))
	for range 6 {
		h.Members[b.Name] = sample(h.Members[b.Name], 4*time.Second)
	}
	require.Len(t, h.Members[b.Name], 5)
	require.NoError(t, h.save(path))
	require.Equal(t, 7*time.Second, loadHistory(t, path).estimate(job))
	require.NoError(t, os.WriteFile(path, []byte("{"), 0600))
	require.Empty(t, loadHistory(t, path).Members)
}

func TestReplayQueueOrder(t *testing.T) {
	dir := t.TempDir()
	q := new(replayQueue)
	for _, arg := range []string{"first", "second", "third"} {
		cmd := exec.Command("sh", "-c", `echo "$1" >> "$2"`, "sh", arg, filepath.Join(dir, "order"))
		cmd.Env = os.Environ()
		q.tasks = append(q.tasks, &replayTask{cmd: cmd, done: make(chan struct{})})
	}
	go q.dispatch(1)
	for i := len(q.tasks) - 1; i >= 0; i-- {
		<-q.tasks[i].done
		require.NoError(t, q.tasks[i].err)
	}
	b, err := os.ReadFile(filepath.Join(dir, "order"))
	require.NoError(t, err)
	require.Equal(t, "first\nsecond\nthird\n", string(b))
}

func TestReplayDifferential(t *testing.T) {
	ok := replayRecord{State: "ok", Key: "k", Evidence: "same"}
	require.NoError(t, compareReplay("a", true, ok, ok))
	require.NoError(t, compareReplay("a", false, ok, replayRecord{}))
	for _, bad := range []replayRecord{{}, {State: "fail"}, {State: "ok", Key: "other", Evidence: "same"}, {State: "ok", Key: "k", Evidence: "other"}} {
		require.Error(t, compareReplay("a", true, ok, bad))
	}
	require.ErrorContains(t, compareReplay("a", false, replayRecord{State: "fail"}, replayRecord{}), "plan missed")
}

// Compare the view used in children with the full decoder on every blob.
// Use fresh families so no reads during registration can mask a mismatch.
func TestVerifiedRecordParity(t *testing.T) {
	for _, f := range registry.Families() {
		full, thin := &registry.Family{CNF: f.CNF}, &registry.Family{CNF: f.CNF}
		thin.PreloadVerifiedRecords()
		for _, pair := range [][2]map[string][]string{
			{full.RecordedDeps(), thin.RecordedDeps()},
			{full.RecordedCapabilities(), thin.RecordedCapabilities()},
			{full.RecordedUnfolds(), thin.RecordedUnfolds()},
		} {
			if len(pair[0]) != len(pair[1]) {
				t.Fatalf("%s: different record counts", f.Name)
			}
			for name, want := range pair[0] {
				if got, ok := pair[1][name]; !ok || !slices.Equal(got, want) {
					t.Fatalf("%s: records %v, want %v", name, got, want)
				}
			}
		}
	}
	t.Logf("compared three tables for %d families", len(registry.Families()))
}
