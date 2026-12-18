// Package proofdag analyzes all direct dependencies of one registry member.
// Edges run from users to their premises. Only opaque IDs and adjacency enter
// the analysis, including for definitions, structures and types.
package proofdag

import (
	"cmp"
	"crypto/sha256"
	"encoding/json"
	"fmt"
	"maps"
	"math/bits"
	"path"
	"slices"
)

// Schema names the shape of a report as a file holds it.
const Schema = "xugo-proof-data/1"

// Report retains the adjacency list so a reader can check or repeat the
// analysis. The per-citation table, Edges, is not written: it is nine
// tenths of a report's weight and every number in it is recomputed from
// the adjacency list. What a reader meets first of it is written, in
// EdgeSummary, EdgePreview and each discovery's own citations, and
// Citations gives the rest for the members asked.
type Report struct {
	Schema      string            `json:"schema"`
	Root        string            `json:"root"`
	Revision    string            `json:"revision"`
	Modified    bool              `json:"modified,omitempty"`
	GraphSHA256 string            `json:"graph_sha256"`
	Counts      map[string]int    `json:"counts"`
	Guide       map[string]string `json:"guide"`
	Largest     []row             `json:"largest_closures"`
	Most        []row             `json:"most_dominated"`
	Greedy      []row             `json:"greedy_cover"`
	Pairs       []row             `json:"shared_pairs"`
	Multi       []row             `json:"shared_multi"`
	Witnesses   []row             `json:"witnesses"`
	Candidates  []row             `json:"candidates"`
	Marginal    row               `json:"marginal"`
	Regions     []region          `json:"regions"`
	EdgeSummary row               `json:"edge_summary"`
	EdgeGuide   map[string]string `json:"edge_guide"`
	EdgePreview map[string][]row  `json:"edge_preview"`
	Discoveries DiscoverySet      `json:"discoveries"`
	Nodes       []Node            `json:"nodes"`
	Edges       []Edge            `json:"-"`
}

type row map[string]any

// Node indices in a report are assigned by sorted full ID.
type Node struct {
	ID            string `json:"id"`
	Deps          []int  `json:"deps"`
	Closure       int    `json:"closure"`
	Dominated     int    `json:"dominated"`
	ClosureRank   []int  `json:"closure_rank"`
	DominatedRank []int  `json:"dominated_rank"`
	Idom          *int   `json:"idom"`
	Region        *int   `json:"region"`
	InRegion      int    `json:"in_region"`
	Depth         int    `json:"depth"`
	Community     int    `json:"community"`
}

type region struct {
	Branches     []int `json:"branches"`
	Count        int   `json:"count"`
	Incomparable bool  `json:"incomparable"`
	Peaks        []int `json:"peaks"`
	Members      []int `json:"members"`
}

type graph struct {
	*Report
	root     int
	names    []string
	users    [][]int
	order    []int // root first
	offset   []int // first outgoing edge of each node
	closure  []set
	support  [][]int
	branches []int
}

type set []uint64

func (g *graph) empty() set  { return make(set, (len(g.Nodes)+63)/64) }
func (s set) add(v int)      { s[v/64] |= 1 << (v % 64) }
func (s set) has(v int) bool { return s[v/64]&(1<<(v%64)) != 0 }
func (s set) union(t set) {
	for i := range s {
		s[i] |= t[i]
	}
}
func (s set) size() int {
	n := 0
	for _, w := range s {
		n += bits.OnesCount64(w)
	}
	return n
}
func (s set) extra(t set) int {
	n := 0
	for i, w := range s {
		n += bits.OnesCount64(w &^ t[i])
	}
	return n
}

// Analyze takes a rooted, closed adjacency list. Limit only affects previews.
func Analyze(root string, deps map[string][]string, limit int) (*Report, error) {
	if _, ok := deps[root]; !ok || limit < 0 {
		return nil, fmt.Errorf("missing root %q or invalid rank limit %d", root, limit)
	}
	ids := slices.Sorted(maps.Keys(deps))
	index := map[string]int{}
	short := map[string]bool{}
	names := make([]string, len(ids))
	for i, id := range ids {
		index[id] = i
		names[i] = path.Base(id)
		short[names[i]] = true
	}
	if len(short) != len(ids) {
		names = ids
	}
	n := len(ids)
	r := &Report{Schema: Schema, Root: root, Nodes: make([]Node, n)}
	g := &graph{Report: r, root: index[root], names: names, users: make([][]int, n), offset: make([]int, n+1), closure: make([]set, n), support: make([][]int, n)}
	adj := make([][]int, n)
	pending := make([]int, n)
	for u, id := range ids {
		ds := make([]int, 0, len(deps[id]))
		for _, dep := range deps[id] {
			v, ok := index[dep]
			if !ok {
				return nil, fmt.Errorf("%s cites missing %s", id, dep)
			}
			ds = append(ds, v)
			g.users[v] = append(g.users[v], u)
		}
		slices.Sort(ds)
		if len(slices.Compact(ds)) != len(ds) {
			return nil, fmt.Errorf("duplicate dependency of %s", id)
		}
		adj[u] = ds
		r.Nodes[u] = Node{ID: id, Deps: ds}
		pending[u] = len(ds)
		g.offset[u+1] = g.offset[u] + len(ds)
	}
	// Seed leaves in first-appearance order in the sorted adjacency list.
	// The precise order fixes the rounding of accumulated flows.
	queued := g.empty()
	enqueueLeaf := func(v int) {
		if pending[v] == 0 && !queued.has(v) {
			queued.add(v)
			g.order = append(g.order, v)
		}
	}
	for u, ds := range adj {
		enqueueLeaf(u)
		for _, v := range ds {
			enqueueLeaf(v)
		}
	}
	for i := 0; i < len(g.order); i++ {
		u := g.order[i]
		s := g.empty()
		s.add(u)
		for _, v := range adj[u] {
			s.union(g.closure[v])
		}
		g.closure[u] = s
		r.Nodes[u].Closure = s.size()
		for _, p := range g.users[u] {
			pending[p]--
			if pending[p] == 0 {
				g.order = append(g.order, p)
			}
		}
	}
	if len(g.order) != n {
		return nil, fmt.Errorf("dependency cycle")
	}
	if r.Nodes[g.root].Closure != n {
		return nil, fmt.Errorf("members outside %s's closure", root)
	}
	slices.Reverse(g.order)
	canonical, err := json.Marshal([]any{root, ids, adj})
	if err != nil {
		panic(err)
	}
	r.GraphSHA256 = fmt.Sprintf("%x", sha256.Sum256(canonical))
	g.branches = slices.Clone(adj[g.root])
	g.sortBy(g.branches, func(v int) int { return g.Nodes[v].Closure })
	g.analyzeEdges(limit)
	g.summarize(limit)
	g.discover()
	return r, nil
}

func (g *graph) sortBy(ids []int, score func(int) int) {
	slices.SortFunc(ids, func(a, b int) int { return cmp.Or(cmp.Compare(score(b), score(a)), cmp.Compare(a, b)) })
}

func (g *graph) labels(ids []int) []string {
	out := make([]string, len(ids))
	for i, u := range ids {
		out[i] = g.names[u]
	}
	return out
}

// path returns one shortest uncontracted citation chain, tied by node ID.
func (g *graph) path(start, end int) []int {
	parent := map[int]int{start: -1}
	queue := []int{start}
	for i := 0; i < len(queue); i++ {
		u := queue[i]
		if u == end {
			result := []int{}
			for u >= 0 {
				result = append(result, u)
				u = parent[u]
			}
			slices.Reverse(result)
			return result
		}
		for _, v := range g.Nodes[u].Deps {
			if _, seen := parent[v]; !seen && g.closure[v].has(end) {
				parent[v] = u
				queue = append(queue, v)
			}
		}
	}
	panic("unreachable witness")
}

// Citations are the citations of and by the members with these full IDs,
// each with its analysis, in the order of the table: by user, then by
// premise. The IDs are a reader's: one that names no member of the
// report is an error.
func (r *Report) Citations(ids ...string) ([]Edge, error) {
	asked := map[int]bool{}
	for _, id := range ids {
		i, found := slices.BinarySearchFunc(r.Nodes, id, func(n Node, id string) int { return cmp.Compare(n.ID, id) })
		if !found {
			return nil, fmt.Errorf("%s is no member of the proof of %s", id, r.Root)
		}
		asked[i] = true
	}
	cited := []Edge{}
	for _, e := range r.Edges {
		if asked[e.Source] || asked[e.Target] {
			cited = append(cited, e)
		}
	}
	return cited, nil
}

func (g *graph) edge(u, v int) int {
	i, ok := slices.BinarySearch(g.Nodes[u].Deps, v)
	if !ok {
		panic("missing direct edge")
	}
	return g.offset[u] + i
}
