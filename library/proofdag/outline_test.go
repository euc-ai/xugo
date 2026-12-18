package proofdag

import (
	"fmt"
	"math/rand"
	"slices"
	"strings"
	"testing"
)

// A trunk of two members under the root, where two branches of six
// members each meet: the outline keeps every member, links each to its
// nearest user, and cuts the larger branch off where the branches meet.
func TestOutlineCutsWhereBranchesMeet(t *testing.T) {
	deps := map[string][]string{"root": {"f.M"}, "f.M": {"f.L0", "f.R0", "f.L5"}}
	for i := range 6 {
		deps[fmt.Sprintf("f.L%d", i)] = nil
		deps[fmt.Sprintf("f.R%d", i)] = nil
		if i < 5 {
			deps[fmt.Sprintf("f.L%d", i)] = []string{fmt.Sprintf("f.L%d", i+1)}
			deps[fmt.Sprintf("f.R%d", i)] = []string{fmt.Sprintf("f.R%d", i+1)}
		}
	}
	// A seventh member makes the left branch the larger.
	deps["f.L5"] = []string{"f.L6"}
	deps["f.L6"] = nil
	r := analyze(t, deps)
	o, err := r.Outline(OutlineOptions{Steps: len(deps), Streams: 2})
	if err != nil {
		t.Fatal(err)
	}
	if len(o.Nodes) != len(deps) || o.Root != "root" || o.Steps != len(deps) || o.Cut != 1 {
		t.Fatalf("every member is a step: %+v", o)
	}
	if len(o.Streams) != 3 || o.Streams[0].End != "root" || o.Streams[1].End != "M" || o.Streams[2].End != "L0" {
		t.Fatalf("the larger branch is cut off the root's stream, and the root stands alone: %+v", o.Streams)
	}
	if len(o.Streams[0].Members) != 1 || len(o.Streams[0].Edges) != 0 || len(o.Streams[1].Members) != 7 ||
		len(o.Streams[2].Members) != 7 || o.Streams[2].Members[0] != "L0" {
		t.Fatalf("members by stream: %+v", o.Streams)
	}
	if !slices.Contains(o.Streams[1].Edges, [2]string{"M", "root"}) {
		t.Fatalf("what the root's stream kept flows into the root: %+v", o.Streams[1].Edges)
	}
	// L5 is cited by M and by L4: it flows to L4, the nearer, and the
	// citation by M, which the chain repeats, is no link.
	for _, s := range o.Streams {
		if slices.Contains(s.Edges, [2]string{"L5", "M"}) {
			t.Fatalf("a citation a chain repeats is no link: %+v", s.Edges)
		}
	}
	if !slices.Contains(o.Streams[2].Edges, [2]string{"L5", "L4"}) || !slices.Contains(o.Streams[2].Edges, [2]string{"L0", "M"}) {
		t.Fatalf("the branch's flows and its flow out: %+v", o.Streams[2].Edges)
	}
	one, err := r.Outline(OutlineOptions{Steps: len(deps), Streams: 1})
	if err != nil || len(one.Streams) != 2 || len(one.Streams[0].Members) != 1 || len(one.Streams[1].Members) != len(deps)-1 {
		t.Fatalf("beside the root column one stream holds the whole outline: %+v, %v", one, err)
	}
}

// A triangle is kept: X has the two users A and B and no other, and A
// cites B.
func TestOutlineTriangle(t *testing.T) {
	r := analyze(t, map[string][]string{"root": {"A"}, "A": {"B", "X"}, "B": {"X"}, "X": {}})
	o, err := r.Outline(OutlineOptions{Steps: 4, Streams: 1})
	if err != nil {
		t.Fatal(err)
	}
	edges := o.Streams[1].Edges
	if o.Triangles != 1 || !slices.Contains(edges, [2]string{"X", "A"}) || !slices.Contains(edges, [2]string{"X", "B"}) {
		t.Fatalf("both citations of X are drawn: %+v", o)
	}
	if slices.Index(edges, [2]string{"X", "B"}) > slices.Index(edges, [2]string{"X", "A"}) {
		t.Fatalf("X flows to B, its nearer user, before the triangle's citation: %+v", edges)
	}
}

// The steps are the members of largest closure with the ties at the
// cut, a landmark is a door under a step, and a reader adds and drops
// members by ID; two members of one name are keyed by their families.
func TestOutlineChoice(t *testing.T) {
	deps := map[string][]string{"root": {"a.Top"}, "a.Top": {"a.Door", "b.Leaf"}, "a.Door": {}, "b.Leaf": {}, "c.Leaf": {}}
	deps["a.Door"] = []string{"c.Leaf"}
	r := analyze(t, deps)
	o, err := r.Outline(OutlineOptions{Steps: 2, Landmarks: 1, Streams: 1})
	if err != nil {
		t.Fatal(err)
	}
	if o.Steps != 2 || o.Cut != 4 || !slices.Equal(o.Landmarks, []string{"Door"}) || len(o.Nodes) != 3 {
		t.Fatalf("two steps and the door under them: %+v", o)
	}
	o, err = r.Outline(OutlineOptions{Steps: 2, Landmarks: 1, Streams: 1, Add: []string{"b.Leaf", "c.Leaf"}, Drop: []string{"a.Door", "root"}})
	if err != nil {
		t.Fatal(err)
	}
	if o.Nodes["b.Leaf"] != "b.Leaf" || o.Nodes["c.Leaf"] != "c.Leaf" || o.Nodes["Top"] != "a.Top" || o.Nodes["Door"] != "" || o.Nodes["root"] != "root" || len(o.Landmarks) != 0 {
		t.Fatalf("members added and dropped, the root kept: %+v", o)
	}
	for _, bad := range []OutlineOptions{{Steps: 0, Streams: 1}, {Steps: 1, Streams: 0}, {Steps: 1, Streams: 1, Landmarks: -1},
		{Steps: 1, Streams: 1, Add: []string{"none"}}, {Steps: 1, Streams: 1, Drop: []string{"none"}}} {
		if _, err := r.Outline(bad); err == nil {
			t.Fatalf("%+v is refused", bad)
		}
	}
}

// On any DAG the outline is a drawing a page can paint: every member in
// one stream, the root's first; an edge from a premise to a member that
// stands on it, listed in the stream of the member it starts from; and
// each member's own flow, its first edge, to the nearest of its users.
func TestOutlineOnRandomGraphs(t *testing.T) {
	rng := rand.New(rand.NewSource(1))
	for trial := range 40 {
		n := 20 + rng.Intn(60)
		deps := map[string][]string{}
		id := func(i int) string { return fmt.Sprintf("f%d.N%02d", i%3, i) }
		for i := range n {
			deps[id(i)] = nil
			for j := i + 1; j < n; j++ {
				if j == i+1 || rng.Intn(6) == 0 {
					deps[id(i)] = append(deps[id(i)], id(j))
				}
			}
		}
		r, err := Analyze(id(0), deps, 5)
		if err != nil {
			t.Fatal(err)
		}
		opts := OutlineOptions{Steps: 1 + rng.Intn(n), Landmarks: rng.Intn(6), Streams: 1 + rng.Intn(6)}
		o, err := r.Outline(opts)
		if err != nil {
			t.Fatal(err)
		}
		again, _ := r.Outline(opts)
		if fmt.Sprint(o) != fmt.Sprint(again) {
			t.Fatalf("trial %d: the outline is not the same twice", trial)
		}
		closure := map[string]int{}
		reach := map[string]map[string]bool{}
		var reached func(v int) map[string]bool
		reached = func(v int) map[string]bool {
			node := r.Nodes[v]
			if reach[node.ID] == nil {
				seen := map[string]bool{node.ID: true}
				for _, d := range node.Deps {
					for x := range reached(d) {
						seen[x] = true
					}
				}
				reach[node.ID], closure[node.ID] = seen, node.Closure
			}
			return reach[node.ID]
		}
		for v := range r.Nodes {
			reached(v)
		}
		if len(o.Streams) > opts.Streams+1 || o.Streams[0].End != o.Root || len(o.Streams[0].Members) != 1 ||
			len(o.Streams[0].Edges) != 0 || o.Nodes[o.Root] != id(0) {
			t.Fatalf("trial %d: streams %+v", trial, o.Streams)
		}
		home, flow, members := map[string]int{o.Root: 0}, map[string]string{}, 0
		for si, s := range o.Streams {
			members += len(s.Members)
			for _, key := range s.Members {
				if o.Nodes[key] == "" {
					t.Fatalf("trial %d: %s is a member of a stream and no node", trial, key)
				}
			}
			for _, e := range s.Edges {
				premise, user := o.Nodes[e[0]], o.Nodes[e[1]]
				if premise == "" || user == "" || premise == user || !reach[user][premise] {
					t.Fatalf("trial %d: edge %v is no citation chain", trial, e)
				}
				if at, held := home[e[0]]; held && at != si {
					t.Fatalf("trial %d: %s starts edges in two streams", trial, e[0])
				}
				home[e[0]] = si
				if _, flows := flow[e[0]]; !flows {
					flow[e[0]] = e[1]
				}
				if closure[user] < closure[o.Nodes[flow[e[0]]]] {
					t.Fatalf("trial %d: %s flows to %s, and %s is nearer", trial, e[0], flow[e[0]], e[1])
				}
			}
		}
		if members != len(o.Nodes) || len(home) != len(o.Nodes) {
			t.Fatalf("trial %d: %d members in streams, %d with a stream, of %d", trial, members, len(home), len(o.Nodes))
		}
		for key, full := range o.Nodes {
			if !strings.HasSuffix(full, "."+key) {
				t.Fatalf("trial %d: key %s of %s", trial, key, full)
			}
		}
	}
}
