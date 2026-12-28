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
	fam, batch := a.Family(), []*registry.ProofEntry{a}
	require.Equal(t, 100*time.Millisecond, h.estimate(fam, batch))
	h.Members[a.Name] = []time.Duration{time.Second, 2 * time.Second, 90 * time.Second}
	h.Startup = []time.Duration{time.Second}
	require.Equal(t, 3*time.Second, h.estimate(fam, batch))
	batch = append(batch, b)
	require.Equal(t, 5*time.Second, h.estimate(fam, batch))
	for range 6 {
		h.Members[b.Name] = sample(h.Members[b.Name], 4*time.Second)
	}
	require.Len(t, h.Members[b.Name], 5)
	require.NoError(t, h.save(path))
	require.Equal(t, 7*time.Second, loadHistory(t, path).estimate(fam, batch))
	require.NoError(t, os.WriteFile(path, []byte("{"), 0600))
	require.Empty(t, loadHistory(t, path).Members)
}

// TestSourceChunks: a family's selection is cut in registration order,
// at the estimate budget and at the cap on proofs, with nothing dropped
// or repeated; a proof above the budget is alone, and an entry served
// as its axiom closes no chunk.
func TestSourceChunks(t *testing.T) {
	var fam *registry.Family
	var proved, served []*registry.ProofEntry
	for _, f := range registry.Families() {
		var p, s []*registry.ProofEntry
		for _, e := range f.Entries() {
			if e.ServedAsAxiom() {
				s = append(s, e)
			} else {
				p = append(p, e)
			}
		}
		if len(p) > 2*chunkEntries && len(s) > 0 {
			fam, proved, served = f, p, s
			break
		}
	}
	require.NotNil(t, fam, "no family with more than %d proofs and an entry served as its axiom", 2*chunkEntries)
	sizes := func(h replayHistory, batch []*registry.ProofEntry) []int {
		var out []int
		var joined []*registry.ProofEntry
		for _, chunk := range h.chunks(fam, batch) {
			proofs := 0
			for _, e := range chunk.batch {
				if !e.ServedAsAxiom() {
					proofs++
				}
			}
			out = append(out, proofs)
			joined = append(joined, chunk.batch...)
			require.Equal(t, h.estimate(fam, chunk.batch), chunk.estimate)
		}
		require.Equal(t, batch, joined)
		return out
	}

	h := loadHistory(t, "")
	batch := fam.Entries()
	want := slices.Repeat([]int{chunkEntries}, len(proved)/chunkEntries)
	if rest := len(proved) % chunkEntries; rest > 0 {
		want = append(want, rest)
	}
	require.Equal(t, want, sizes(h, batch), "no history: the cap on proofs alone")
	require.Equal(t, []int{0}, sizes(h, served), "entries served as their axioms are one chunk")

	five := proved[:5]
	for _, e := range five {
		h.Members[e.Name] = []time.Duration{chunkBudget * 2 / 5}
	}
	require.Equal(t, []int{2, 2, 1}, sizes(h, five), "two fifths of the budget each")
	h.Members[five[1].Name] = []time.Duration{chunkBudget + time.Second}
	require.Equal(t, []int{1, 1, 2, 1}, sizes(h, five), "a proof above the budget is alone")
}

func TestReplayQueueOrder(t *testing.T) {
	dir := t.TempDir()
	q := new(replayQueue)
	for _, arg := range []string{"first", "second", "third", "costly"} {
		cmd := exec.Command("sh", "-c", `echo "$1" >> "$2"`, "sh", arg, filepath.Join(dir, "order"))
		cmd.Env = os.Environ()
		q.tasks = append(q.tasks, &replayTask{cmd: cmd, done: make(chan struct{})})
	}
	q.tasks[3].estimate = time.Second
	tasks := slices.Clone(q.tasks)
	q.start(1)
	for i := len(tasks) - 1; i >= 0; i-- {
		<-tasks[i].done
		require.NoError(t, tasks[i].err)
	}
	b, err := os.ReadFile(filepath.Join(dir, "order"))
	require.NoError(t, err)
	require.Equal(t, "costly\nfirst\nsecond\nthird\n", string(b))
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
