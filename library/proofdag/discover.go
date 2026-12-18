package proofdag

import (
	"cmp"
	"fmt"
	"slices"
	"strconv"
)

// DiscoverySet preserves the entire pool. Reading priority never removes a match.
type DiscoverySet struct {
	Parameters  row               `json:"parameters"`
	Guide       map[string]string `json:"guide"`
	Counts      row               `json:"counts"`
	InitialRead []int             `json:"initial_read"`
	ReadAll     []int             `json:"read_all"`
	Items       []Discovery       `json:"items"`
}

// Discovery groups the evidence for one shared target or one two-edge run.
// Edges index the report's citations in memory; Cited are those
// citations with their analysis, as the report is written.
type Discovery struct {
	ID             string `json:"id"`
	Recommended    bool   `json:"recommended"`
	Target         *int   `json:"target,omitempty"`
	UserCount      int    `json:"direct_user_count,omitempty"`
	Patterns       []row  `json:"patterns"`
	Edges          []int  `json:"-"`
	Cited          []Edge `json:"edges"`
	Read           []int  `json:"read"`
	Counterfactual row    `json:"counterfactual,omitempty"`
	starts         []int
}

const (
	direct        = "direct_and_indirect"
	parallel      = "parallel_uses"
	shared        = "two_branch_region"
	chain         = "cross_community_run"
	initialChains = 3
	maxDetours    = 8
)

func addUnique(list []int, values ...int) []int {
	for _, v := range values {
		if !slices.Contains(list, v) {
			list = append(list, v)
		}
	}
	return list
}

// The complete multiplicities live on the edge. Bound just the examples,
// visiting the direct route through the other user first.
func (g *graph) triangle(a, b, x int) row {
	edge := g.Edges[g.edge(a, x)]
	paths := [][]int{{a, x}, {a, b, x}}
	for _, hop := range edge.Via {
		v := hop[0].(int)
		if v == b {
			continue
		}
		// Every detour must end with b -> x when only a and b cite x.
		var expand func(int, []int)
		expand = func(u int, prefix []int) {
			if len(paths) > maxDetours {
				return
			}
			prefix = append(prefix, u)
			if u == b {
				paths = append(paths, slices.Clone(append(prefix, x)))
				return
			}
			for _, w := range g.Nodes[u].Deps {
				if g.closure[w].has(b) {
					expand(w, prefix)
				}
			}
		}
		expand(v, []int{a})
	}
	return row{"kind": direct, "roles": row{"A": a, "B": b, "X": x}, "paths": paths,
		"bypass_count": edge.BypassCount, "paths_complete": edge.BypassCount == strconv.Itoa(len(paths)-1),
		"questions": []string{"A already reaches X through B. Why does it cite X directly as well?", "Do the two citations use the same conclusion, hypotheses or instance of X, or different ones?"}}
}

// Removing both incoming edges to x is equivalent to skipping x entirely.
// The trial origins all reach both users. Either single cut leaves x reachable.
func (g *graph) trials(x int, starts []int) row {
	if len(g.users[x]) != 2 {
		return row{"status": "not_applicable", "reason": "more_than_two_direct_users"}
	}
	joint := []row{}
	for _, start := range starts {
		seen := g.empty()
		seen.add(start)
		for _, u := range g.order {
			if seen.has(u) {
				for _, v := range g.Nodes[u].Deps {
					if v != x {
						seen.add(v)
					}
				}
			}
		}
		lost := []int{}
		for v := range g.Nodes {
			if g.closure[start].has(v) && !seen.has(v) {
				lost = append(lost, v)
			}
		}
		if start == g.root && len(lost) != g.Nodes[x].Dominated {
			panic("joint loss differs from domination")
		}
		joint = append(joint, row{"start": start, "single_losses": []int{0, 0}, "joint_loss": len(lost),
			"only_lost_together": len(lost), "lost_raw_indices": lost})
	}
	return row{"status": "tested", "joint": joint}
}

func (g *graph) discover() {
	anchors := slices.Clone(g.Nodes[g.root].Deps)
	anchors = append(anchors, g.root)
	cards := map[int]*Discovery{}
	hits := map[string]int{direct: 0, parallel: 0, shared: 0, chain: 0}
	add := func(x int, pattern row, starts ...int) {
		hits[pattern["kind"].(string)]++
		c := cards[x]
		if c == nil {
			c = &Discovery{Target: &x, Recommended: true, UserCount: len(g.users[x]), Read: []int{x}, starts: []int{g.root}}
			cards[x] = c
		}
		c.Patterns = append(c.Patterns, pattern)
		c.starts = addUnique(c.starts, starts...)
		for _, p := range pattern["paths"].([][]int) {
			u := p[len(p)-2]
			c.Read = addUnique(c.Read, u)
			c.Edges = addUnique(c.Edges, g.edge(u, x))
		}
	}
	two, triangles, incomparable := 0, 0, 0
	for x, us := range g.users {
		if len(us) != 2 {
			continue
		}
		two++
		a, b := us[0], us[1]
		if g.closure[b].has(a) {
			a, b = b, a
		}
		if g.closure[a].has(b) {
			if slices.Contains(g.Nodes[a].Deps, b) {
				triangles++
				if slices.Contains(anchors, a) {
					add(x, g.triangle(a, b, x), a)
				}
			}
			continue
		}
		incomparable++
		parents, paths := []int{}, [][]int{}
		for _, p := range g.users[a] {
			if slices.Contains(anchors, p) && slices.Contains(g.users[b], p) {
				parents = append(parents, p)
				paths = append(paths, []int{p, a, x}, []int{p, b, x})
			}
		}
		if len(parents) > 0 {
			add(x, row{"kind": parallel, "roles": row{"parents": parents, "A": a, "B": b, "X": x}, "paths": paths,
				"questions": []string{"A and B do not depend on each other. Why do both cite X?", "How does each branch meet X's hypotheses, and how does each use its conclusion?"}}, parents...)
		}
	}
	for k, r := range g.Regions {
		if len(r.Branches) != 2 || !r.Incomparable {
			continue
		}
		a, b := r.Branches[0], r.Branches[1]
		for _, x := range g.leaders(r) {
			p, q := g.path(a, x), g.path(b, x)
			i := slices.IndexFunc(p, func(v int) bool { return slices.Contains(q, v) })
			j := slices.Index(q, p[i])
			left, right := p[i-1], q[j-1]
			add(x, row{"kind": shared, "roles": row{"branches": r.Branches, "X": x}, "paths": [][]int{p, q},
				"region": k, "intersection": g.Nodes[a].Closure - g.closure[a].extra(g.closure[b]),
				"exclusive_to_pair": r.Count, "covered_in_region": g.Nodes[x].InRegion,
				"first_common_on_witnesses": p[i], "incoming_on_witnesses": []int{left, right},
				"questions": []string{"Where do the two witness paths meet, and what does each side need of X?", "Do they use the same conclusion, different components of it, or one relation in opposite directions?"}})
			cards[x].Read = addUnique(cards[x].Read, p[i], left, right)
		}
	}
	items := []Discovery{}
	initial, all := []int{}, []int{}
	targets, trials := 0, 0
	appendItem := func(c Discovery) {
		c.ID = fmt.Sprintf("d%03d", len(items)+1)
		c.Cited = make([]Edge, len(c.Edges))
		for i, e := range c.Edges {
			c.Cited[i] = g.Edges[e]
		}
		items = append(items, c)
		if c.Recommended {
			initial = addUnique(initial, c.Read...)
		}
		all = addUnique(all, c.Read...)
	}
	for x := range g.Nodes {
		c := cards[x]
		if c == nil {
			continue
		}
		if c.UserCount == 2 {
			c.Read = addUnique(c.Read, g.users[x]...)
			targets++
			trials += len(c.starts)
		}
		c.Counterfactual = g.trials(x, c.starts)
		appendItem(*c)
	}
	targetRead := len(initial)
	runs := g.runs()
	rank, recommended := 0, len(cards)
	for i, r := range runs {
		if i == 0 || runs[i-1].score != r.score {
			rank = i + 1
		}
		if rank <= initialChains {
			recommended++
		}
		p := row{"kind": chain, "roles": row{"A": r.path[0], "B": r.path[1], "C": r.path[2]},
			"paths": [][]int{r.path}, "rank": rank, "pool_size": len(runs), "bottleneck": r.score,
			"questions": []string{"A, B and C cross communities twice in a row. Does each step restate the mathematical problem, and which conditions does each carry over?"}}
		appendItem(Discovery{Recommended: rank <= initialChains, Patterns: []row{p}, Read: r.path, Edges: r.edges})
	}
	hits[chain] = len(runs)
	g.Discoveries = DiscoverySet{
		Parameters: row{"anchor_depth": 1, "relative_threshold_exclusive": 0.5, "recommended_chain_rank": initialChains, "path_limit": maxDetours},
		Counts: row{"anchors": len(anchors), "two_users": two, "triangles": triangles, "incomparable_users": incomparable,
			"by_kind": hits, "targets": len(cards), "chains": len(runs), "discoveries": len(items), "recommended": recommended,
			"target_read_count": targetRead, "initial_read_count": len(initial), "read_all_count": len(all),
			"joint_targets": targets, "joint_trials": trials},
		InitialRead: initial, ReadAll: all, Items: items,
		Guide: map[string]string{
			"references":     "Roles, paths, read lists, starts and lost_raw_indices index nodes. edges are the citations the patterns turn on, each with its analysis (edge_guide), in single_losses order.",
			"counterfactual": "Single deletions use the local, global and branch contributions of the citations in edges. Joint trials require exactly two direct users and origins reaching both.",
			"scope":          "Questions are hypotheses. Paths show reachability, not which conclusion was used. Community boundaries need interpretation.",
			"priority":       "All matches are present. Read recommended items first, keeping ties at the chain cutoff. IDs are local to this snapshot.",
		},
	}
}

type run struct {
	path, edges []int
	score       int
}

func (g *graph) runs() []run {
	var runs []run
	heavy := func(e *Edge) bool { return e.Crossing && 2*e.Local > g.Nodes[e.Source].Closure-1 }
	for i := range g.Edges {
		e := &g.Edges[i]
		if !heavy(e) {
			continue
		}
		for j := g.offset[e.Target]; j < g.offset[e.Target+1]; j++ {
			next := &g.Edges[j]
			if heavy(next) {
				runs = append(runs, run{[]int{e.Source, e.Target, next.Target}, []int{i, j}, min(e.Local, next.Local)})
			}
		}
	}
	slices.SortFunc(runs, func(a, b run) int { return cmp.Or(cmp.Compare(b.score, a.score), slices.Compare(a.path, b.path)) })
	return runs
}
