package proofdag

import (
	"encoding/json"
	"fmt"
	"math"
	"reflect"
	"slices"
	"strconv"
	"testing"
)

func analyze(t *testing.T, deps map[string][]string) *Report {
	t.Helper()
	r, err := Analyze("root", deps, 20)
	if err != nil {
		t.Fatal(err)
	}
	return r
}

func TestDiscoveryRoles(t *testing.T) {
	deps := map[string][]string{"root": {"A", "B", "Q"}, "A": {"Q", "U", "V", "X"}, "B": {"X"}, "U": {"V"}, "V": {"Q"}, "X": {"Y"}, "Y": {}, "Q": {}}
	// Q has three users here, so only X is a shared two-user target.
	r := analyze(t, deps)
	for _, c := range r.Discoveries.Items {
		if c.Target == nil {
			continue
		}
		if r.Nodes[*c.Target].ID == "Q" {
			t.Fatal("three-user target entered a two-user pattern")
		}
		if r.Nodes[*c.Target].ID != "X" {
			continue
		}
		if len(c.Patterns) != 2 || c.Patterns[0]["kind"] != parallel || c.Patterns[1]["kind"] != shared {
			t.Fatalf("parallel and region patterns should share a card: %+v", c)
		}
		if len(c.Edges) != 2 || c.Counterfactual["joint"].([]row)[0]["joint_loss"] != 2 {
			t.Fatalf("joint deletion should lose X and Y: %+v", c)
		}
		return
	}
	t.Fatal("missing X")
}

func TestDetourAndLocalJointLoss(t *testing.T) {
	deps := map[string][]string{"root": {"A", "Y"}, "A": {"B", "X", "C"}, "B": {"X"}, "C": {"B"}, "X": {"Y"}, "Y": {}}
	r := analyze(t, deps)
	for _, c := range r.Discoveries.Items {
		if c.Target == nil || r.Nodes[*c.Target].ID != "X" {
			continue
		}
		p := c.Patterns[0]
		if p["kind"] != direct || p["bypass_count"] != "2" || !p["paths_complete"].(bool) || len(p["paths"].([][]int)) != 3 {
			t.Fatalf("direct and two detours: %v", p)
		}
		trials := c.Counterfactual["joint"].([]row)
		if len(trials) != 2 || trials[0]["joint_loss"] != 1 || trials[1]["joint_loss"] != 2 {
			t.Fatalf("only the root retains Y: %v", trials)
		}
		return
	}
	t.Fatal("missing direct and indirect use")
}

func TestLargePathCounts(t *testing.T) {
	deps := map[string][]string{"root": {"x", "a0", "b0"}, "x": {}}
	for i := 0; i < 70; i++ {
		next := []string{"x"}
		if i < 69 {
			next = []string{fmt.Sprintf("a%d", i+1), fmt.Sprintf("b%d", i+1)}
		}
		for _, prefix := range []string{"a", "b"} {
			deps[prefix+strconv.Itoa(i)] = next
		}
	}
	r := analyze(t, deps)
	for _, e := range r.Edges {
		if r.Nodes[e.Source].ID == "root" && r.Nodes[e.Target].ID == "x" {
			if e.BypassCount != "1180591620717411303424" || e.ShortestCount != e.BypassCount || *e.BypassLength != 71 {
				t.Fatalf("want 2^70 shortest bypasses: %+v", e)
			}
			return
		}
	}
	t.Fatal("missing shortcut")
}

// Enumerate all paths in small DAGs independently of the production
// algorithms. Intersect paths to check losses from each possible origin.
func TestExhaustiveSmallGraphs(t *testing.T) {
	trials := 0
	for n := 1; n <= 5; n++ {
		for mask := 0; mask < 1<<(n*(n-1)/2); mask++ {
			deps := map[string][]string{}
			reached := map[int]bool{0: true}
			k := 0
			for i := 0; i < n; i++ {
				name := strconv.Itoa(i)
				deps[name] = []string{}
				for j := i + 1; j < n; j++ {
					if mask&(1<<k) != 0 {
						reached[j] = true
						deps[name] = append(deps[name], strconv.Itoa(j))
					}
					k++
				}
			}
			if len(reached) != n {
				continue
			}
			r, err := Analyze("0", deps, 1)
			if err != nil {
				t.Fatal(err)
			}
			checkAllPaths(t, r)
			trials++
		}
	}
	if trials != 341 {
		t.Fatalf("checked %d DAGs", trials)
	}
}

func checkAllPaths(t *testing.T, r *Report) {
	t.Helper()
	n := len(r.Nodes)
	ids := map[[2]int]int{}
	for i, e := range r.Edges {
		ids[[2]int{e.Source, e.Target}] = i
	}
	loss := make([][]int, n)
	count := make([]int, len(r.Edges))
	mult := make([]int, len(r.Edges))
	score := make([]float64, len(r.Edges))
	for start := range n {
		paths := make([][][]int, n)
		var walk func(int, []int)
		walk = func(u int, path []int) {
			paths[u] = append(paths[u], slices.Clone(path))
			for _, v := range r.Nodes[u].Deps {
				walk(v, append(path, ids[[2]int{u, v}]))
			}
		}
		walk(start, nil)
		loss[start] = make([]int, len(r.Edges))
		for end, ps := range paths {
			if len(ps) == 0 || end == start {
				continue
			}
			if id, ok := ids[[2]int{start, end}]; ok {
				count[id] = len(ps) - 1
			}
			best, ways := n, 0
			for _, p := range ps {
				if len(p) < best {
					best, ways = len(p), 0
				}
				if len(p) == best {
					ways++
				}
			}
			for _, p := range ps {
				if len(p) == best {
					for _, i := range p {
						mult[i]++
						score[i] += 1 / float64(ways)
					}
				}
			}
			for _, i := range ps[0] {
				if !slices.ContainsFunc(ps, func(p []int) bool { return !slices.Contains(p, i) }) {
					loss[start][i]++
				}
			}
		}
	}
	for i, e := range r.Edges {
		want := [][2]int{}
		for _, b := range r.Nodes[0].Deps {
			if loss[b][i] != 0 {
				want = append(want, [2]int{b, loss[b][i]})
			}
		}
		if e.Local != loss[e.Source][i] || e.Global != loss[0][i] || !slices.Equal(e.Branch, want) || e.BypassCount != strconv.Itoa(count[i]) || e.Through != strconv.Itoa(mult[i]) || math.Abs(e.Betweenness-score[i]) > 1e-9 {
			t.Fatalf("incorrect edge on %v: %+v", r.Nodes, e)
		}
	}
}

func TestDeterminismAndLimits(t *testing.T) {
	deps := map[string][]string{"root": {"a", "b"}, "a": {"x", "y"}, "b": {"x", "y"}, "x": {}, "y": {}}
	r := analyze(t, deps)
	if len(r.Pairs) != 1 || len(r.Pairs[0]["leaders"].([]string)) != 2 {
		t.Fatal("region ties were lost")
	}
	changed, err := Analyze("root", deps, 0)
	if err != nil || !reflect.DeepEqual(changed.Discoveries, r.Discoveries) {
		t.Fatal("preview cutoff changed discoveries")
	}
	deps["root"] = []string{"b", "a"}
	first, err := json.Marshal(r)
	if err != nil {
		t.Fatal(err)
	}
	second, err := json.Marshal(analyze(t, deps))
	if err != nil || !slices.Equal(first, second) {
		t.Fatal("dependency order changed report")
	}
}

func TestRefuseInvalidGraph(t *testing.T) {
	for _, d := range []map[string][]string{
		{}, {"r": {"missing"}}, {"r": {"r"}}, {"r": {"x", "x"}, "x": {}}, {"r": {}, "x": {}},
	} {
		if _, err := Analyze("r", d, 20); err == nil {
			t.Fatalf("accepted invalid graph %v", d)
		}
	}
}
