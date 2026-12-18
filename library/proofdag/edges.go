package proofdag

import (
	"cmp"
	"math/big"
	"slices"
)

// Edge describes the effect of one directed citation with all other edges fixed.
type Edge struct {
	Source        int      `json:"source"`
	Target        int      `json:"target"`
	Local         int      `json:"local_contribution"`
	Branch        [][2]int `json:"branch_contribution"`
	Global        int      `json:"global_contribution"`
	Relative      float64  `json:"relative_contribution"`
	BypassLength  *int     `json:"alternative_path_length"`
	BypassCount   string   `json:"alternative_path_count"`
	ShortestCount string   `json:"alternative_shortest_count"`
	Bypass        []int    `json:"alternative_path"`
	Via           [][2]any `json:"alternative_paths"`
	Delta         []int    `json:"support_delta"`
	Growth        *int     `json:"support_growth"`
	Jump          int      `json:"depth_jump"`
	Crossing      bool     `json:"community_crossing"`
	Flow          float64  `json:"flow"`
	Reduced       float64  `json:"reduced_flow"`
	Betweenness   float64  `json:"edge_betweenness"`
	Through       string   `json:"shortest_paths_through"`
}

// The immediate dominator is the deepest common ancestor of all reachable
// users in the growing dominator tree. A second reachable user always gives
// a route around the first user's edge in a DAG.
func (g *graph) dominators(start int) {
	reach := g.closure[start]
	parent := make([]int, len(g.Nodes))
	depth := make([]int, len(parent))
	size := make([]int, len(parent))
	single := make([]bool, len(parent))
	for _, v := range g.order {
		if !reach.has(v) {
			continue
		}
		size[v] = 1
		if v == start {
			continue
		}
		a := -1
		for _, user := range g.users[v] {
			if !reach.has(user) {
				continue
			}
			if a < 0 {
				a = user
				single[v] = true
				continue
			}
			single[v] = false
			b := user
			for a != b {
				if depth[a] >= depth[b] {
					a = parent[a]
				} else {
					b = parent[b]
				}
			}
		}
		parent[v] = a
		depth[v] = depth[a] + 1
	}
	for _, v := range slices.Backward(g.order) {
		if !reach.has(v) {
			continue
		}
		p := parent[v]
		if start == g.root {
			g.Nodes[v].Dominated = size[v]
			if v != start {
				g.Nodes[v].Idom = &p
			}
		}
		if v == start {
			continue
		}
		size[p] += size[v]
		if single[v] {
			e := &g.Edges[g.edge(p, v)]
			if start == g.root {
				e.Global = size[v]
			} else {
				e.Branch = append(e.Branch, [2]int{start, size[v]})
			}
		}
	}
}

// A member in two or more child closures survives any one local deletion.
func (g *graph) analyzeEdges(limit int) {
	groups, quality := g.communities()
	for _, a := range g.Nodes[g.root].Deps {
		for v := range g.Nodes {
			if g.closure[a].has(v) {
				g.support[v] = append(g.support[v], a)
			}
		}
	}
	for _, u := range g.order {
		g.Nodes[u].Community = groups[u]
		for _, v := range g.Nodes[u].Deps {
			g.Nodes[v].Depth = max(g.Nodes[v].Depth, g.Nodes[u].Depth+1)
		}
	}
	g.Edges = make([]Edge, g.offset[len(g.Nodes)])
	for u, node := range g.Nodes {
		seen, shared := g.empty(), g.empty()
		for _, v := range node.Deps {
			for i, w := range g.closure[v] {
				shared[i] |= seen[i] & w
				seen[i] |= w
			}
		}
		for j, v := range node.Deps {
			local := g.closure[v].extra(shared)
			e := Edge{Source: u, Target: v, Local: local, Relative: float64(local) / float64(node.Closure-1), Branch: [][2]int{}, Via: [][2]any{},
				Jump: g.Nodes[v].Depth - node.Depth, Crossing: groups[u] != groups[v]}
			if u != g.root {
				e.Delta = []int{}
				for _, a := range g.support[v] {
					if !g.closure[a].has(u) {
						e.Delta = append(e.Delta, a)
					}
				}
				count := len(e.Delta)
				e.Growth = &count
			}
			g.Edges[g.offset[u]+j] = e
		}
	}
	g.dominators(g.root)
	for _, a := range g.Nodes[g.root].Deps {
		g.dominators(a)
	}
	g.pathStats()
	flow, reduced := g.flows()
	redundant, cuts, branches, expands, crossing, depth := 0, 0, 0, 0, 0, 0
	hist := map[int]int{}
	for i := range g.Edges {
		e := &g.Edges[i]
		if e.BypassLength != nil {
			redundant++
			hist[*e.BypassLength]++
		}
		if e.Global > 0 {
			cuts++
		}
		if len(e.Branch) > 0 {
			branches++
		}
		if len(e.Delta) > 0 {
			expands++
		}
		if e.Crossing {
			crossing++
		}
		depth = max(depth, g.Nodes[e.Target].Depth)
	}
	g.EdgeSummary = row{"total": len(g.Edges), "bypass_exists": redundant, "root_loses_target": cuts,
		"no_local_bypass_but_root_still_reaches_target": len(g.Edges) - redundant - cuts, "with_branch_loss": branches,
		"support_expands": expands, "communities": slices.Max(groups) + 1, "modularity": quality, "community_crossings": crossing,
		"terminal_flow": flow, "terminal_reduced_flow": reduced, "longest_depth": depth, "bypass_length_histogram": hist}
	g.EdgeGuide = map[string]string{
		"references":             "A citation is an entry of nodes[].deps. Its analysis is written where a reader meets it first: the leaders by each measure in edge_preview, and a discovery's own citations in its edges. All endpoints and paths are zero-based node indices. Every number is recomputed from nodes[].deps.",
		"loss":                   "Single deletion losses count distinct members unreachable from the source, root or a fixed branch.",
		"relative_contribution":  "Local loss divided by the source closure excluding the source.",
		"branch_contribution":    "Sparse [root dependency, loss] pairs. Unlisted losses are zero.",
		"alternative_path":       "One shortest bypass, including endpoints. Length counts edges. Both null if none.",
		"alternative_paths":      "All bypasses grouped as [first hop, count]. Path counts are exact decimal strings.",
		"support_delta":          "Extra root branches reaching the target. support_growth is its size. Both null for edges out of root.",
		"edge_betweenness":       "Directed unnormalized Brandes centrality. Each reachable ordered pair shares one unit among shortest paths.",
		"shortest_paths_through": "Count of individual shortest paths over all ordered pairs, including this edge alone.",
		"flow":                   "Root unit split equally over direct dependencies. reduced_flow uses the transitive reduction.",
		"depth_jump":             "Target depth minus source depth. Depth is longest path length from root.",
		"community_crossing":     "Different groups in deterministic modularity clustering on the undirected projection.",
		"edge_preview":           "Positive scores only. Ties go by source then target. Capped at rank_cutoff per metric.",
	}
	g.previews(limit)
}

func (g *graph) flows() (float64, float64) {
	mass := make([]float64, len(g.Nodes))
	reduced := make([]float64, len(mass))
	mass[g.root], reduced[g.root] = 1, 1
	// Sum terminal fractions exactly, rounding only the final totals.
	var total, kept, term big.Rat
	for _, u := range g.order {
		edges := g.Edges[g.offset[u]:g.offset[u+1]]
		if len(edges) == 0 {
			total.Add(&total, term.SetFloat64(mass[u]))
			kept.Add(&kept, term.SetFloat64(reduced[u]))
			continue
		}
		count := 0
		for i := range edges {
			if edges[i].Local > 0 {
				count++
			}
		}
		for i := range edges {
			e := &edges[i]
			e.Flow = mass[u] / float64(len(edges))
			mass[e.Target] += e.Flow
			if e.Local > 0 {
				e.Reduced = reduced[u] / float64(count)
				reduced[e.Target] += e.Reduced
			}
		}
	}
	rawSum, _ := total.Float64()
	reducedSum, _ := kept.Float64()
	return rawSum, reducedSum
}

func (g *graph) previews(limit int) {
	g.EdgePreview = map[string][]row{}
	for metric, value := range map[string]func(*Edge) any{
		"local_contribution":  func(e *Edge) any { return e.Local },
		"global_contribution": func(e *Edge) any { return e.Global },
		"edge_betweenness":    func(e *Edge) any { return e.Betweenness },
		"flow":                func(e *Edge) any { return e.Flow },
		"reduced_flow":        func(e *Edge) any { return e.Reduced },
		"depth_jump":          func(e *Edge) any { return e.Jump },
		"support_growth":      func(e *Edge) any { return len(e.Delta) },
		"alternative_path_length": func(e *Edge) any {
			if e.BypassLength == nil {
				return 0
			}
			return *e.BypassLength
		},
		"alternative_path_count": func(e *Edge) any { return e.BypassCount },
	} {
		indices := []int{}
		scores := make([]float64, len(g.Edges))
		for i := range g.Edges {
			switch x := value(&g.Edges[i]).(type) {
			case int:
				scores[i] = float64(x)
			case float64:
				scores[i] = x
			case string:
				if x != "0" {
					scores[i] = float64(len(x))
				}
			}
			if scores[i] > 0 {
				indices = append(indices, i)
			}
		}
		slices.SortFunc(indices, func(i, j int) int {
			if c := cmp.Compare(scores[j], scores[i]); c != 0 {
				return c
			}
			// Decimal strings of equal length sort numerically.
			if metric == "alternative_path_count" {
				if c := cmp.Compare(g.Edges[j].BypassCount, g.Edges[i].BypassCount); c != 0 {
					return c
				}
			}
			return cmp.Compare(i, j)
		})
		top := []row{}
		for _, i := range indices[:min(limit, len(indices))] {
			e := &g.Edges[i]
			top = append(top, row{"source": g.names[e.Source], "target": g.names[e.Target], "value": value(e)})
		}
		g.EdgePreview[metric] = top
	}
}
