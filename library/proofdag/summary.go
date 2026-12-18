package proofdag

import (
	"cmp"
	"fmt"
	"slices"
)

func (g *graph) rank(limit int, score func(int) int, assign func(*Node, []int)) []row {
	order := slices.Clone(g.order[1:])
	g.sortBy(order, score)
	result := []row{}
	for i := 0; i < len(order); {
		j := i + 1
		for j < len(order) && score(order[j]) == score(order[i]) {
			j++
		}
		rank := []int{i + 1, j}
		for _, v := range order[i:j] {
			n := &g.Nodes[v]
			assign(n, rank)
			if i < limit {
				result = append(result, row{"rank": rank, "member": g.names[v], "closure": n.Closure, "dominated": n.Dominated, "branch_count": len(g.support[v])})
			}
		}
		i = j
	}
	return result
}

func (g *graph) marginal() {
	frontier := []int{}
	matrix := [][]int{}
	for _, a := range g.branches {
		if len(g.support[a]) == 1 {
			frontier = append(frontier, a)
		}
		gains := []int{}
		for _, b := range g.branches {
			gains = append(gains, g.closure[b].extra(g.closure[a]))
		}
		matrix = append(matrix, gains)
	}
	pairs := []row{}
	for i, a := range frontier {
		for _, b := range frontier[i+1:] {
			base := slices.Clone(g.closure[a])
			base.union(g.closure[b])
			gains := []int{}
			for _, v := range frontier {
				gains = append(gains, g.closure[v].extra(base))
			}
			pairs = append(pairs, row{"known": g.labels([]int{a, b}), "remaining": gains})
		}
	}
	g.Marginal = row{"branches": g.labels(g.branches), "after_one": matrix, "frontier": g.labels(frontier), "after_two": pairs}
	g.Counts["frontier"] = len(frontier)

	g.Greedy = []row{}
	base := g.empty()
	for {
		best, added, ties := -1, 0, 0
		for _, v := range g.Nodes[g.root].Deps {
			gain := g.closure[v].extra(base)
			if gain > added {
				best, added, ties = v, gain, 1
			} else if gain == added {
				ties++
			}
		}
		if best < 0 {
			break
		}
		base.union(g.closure[best])
		total := base.size()
		g.Greedy = append(g.Greedy, row{"member": g.names[best], "added": added, "total": total, "left": len(g.Nodes) - 1 - total, "tied_choices": ties})
	}
}

// A region consists of nodes with exactly the same set of root branches.
// Support only grows along a path, so a region leader must be a peak.
func (g *graph) regions() {
	groups := map[string]int{}
	g.Regions = []region{}
	for v, branches := range g.support {
		if v == g.root {
			continue
		}
		key := fmt.Sprint(branches)
		i, seen := groups[key]
		if !seen {
			i = len(g.Regions)
			groups[key] = i
			g.Regions = append(g.Regions, region{Branches: branches})
		}
		r := &g.Regions[i]
		r.Members = append(r.Members, v)
		r.Count++
	}
	slices.SortFunc(g.Regions, func(a, b region) int {
		return cmp.Or(cmp.Compare(b.Count, a.Count), slices.Compare(a.Branches, b.Branches))
	})
	g.Pairs, g.Multi, g.Witnesses = []row{}, []row{}, []row{}
	for k := range g.Regions {
		r := &g.Regions[k]
		mask := g.empty()
		for _, v := range r.Members {
			mask.add(v)
		}
		for _, v := range r.Members {
			g.Nodes[v].Region = &k
			g.Nodes[v].InRegion = g.Nodes[v].Closure - g.closure[v].extra(mask)
			if !slices.ContainsFunc(g.users[v], mask.has) {
				r.Peaks = append(r.Peaks, v)
			}
		}
		g.sortBy(r.Peaks, func(v int) int { return g.Nodes[v].InRegion })
		r.Incomparable = true
		for i, a := range r.Branches {
			for _, b := range r.Branches[i+1:] {
				if g.closure[a].has(b) || g.closure[b].has(a) {
					r.Incomparable = false
					break
				}
			}
			if !r.Incomparable {
				break
			}
		}
		if !r.Incomparable || len(r.Branches) < 2 {
			continue
		}
		leaders := g.leaders(*r)
		best := g.Nodes[leaders[0]].InRegion
		for _, v := range leaders {
			paths := [][]string{}
			for _, a := range r.Branches {
				paths = append(paths, g.labels(g.path(a, v)))
			}
			g.Witnesses = append(g.Witnesses, row{"region": k, "leader": g.names[v], "paths": paths})
		}
		if len(r.Branches) == 2 {
			a, b := r.Branches[0], r.Branches[1]
			shared := g.Nodes[a].Closure - g.closure[a].extra(g.closure[b])
			g.Pairs = append(g.Pairs, row{"region": k, "a": g.names[a], "b": g.names[b], "intersection": shared,
				"a_after_b": g.Nodes[a].Closure - shared, "b_after_a": g.Nodes[b].Closure - shared,
				"exact_pair": r.Count, "leaders": g.labels(leaders), "leader_coverage": best})
		} else {
			g.Multi = append(g.Multi, row{"region": k, "branches": g.labels(r.Branches), "exact": r.Count, "leaders": g.labels(leaders), "leader_coverage": best})
		}
	}
}

func (g *graph) leaders(r region) []int {
	n := 1
	for n < len(r.Peaks) && g.Nodes[r.Peaks[n]].InRegion == g.Nodes[r.Peaks[0]].InRegion {
		n++
	}
	return r.Peaks[:n]
}

func (g *graph) summarize(limit int) {
	g.Largest = g.rank(limit, func(v int) int { return g.Nodes[v].Closure }, func(n *Node, r []int) { n.ClosureRank = r })
	g.Most = g.rank(limit, func(v int) int { return g.Nodes[v].Dominated }, func(n *Node, r []int) { n.DominatedRank = r })
	g.regions()
	g.Counts = map[string]int{"nodes": len(g.Nodes), "edges": len(g.Edges), "upstream": len(g.Nodes) - 1, "branches": len(g.branches),
		"regions": len(g.Regions), "incomparable_pair_regions": len(g.Pairs), "incomparable_larger_regions": len(g.Multi), "rank_cutoff": limit}
	g.marginal()
	reasons := map[string][]string{}
	for _, part := range []struct {
		kind string
		list []row
	}{
		{"largest_closures", g.Largest}, {"most_dominated", g.Most}, {"greedy_cover", g.Greedy}, {"shared_pairs", g.Pairs}, {"shared_multi", g.Multi},
	} {
		for _, item := range part.list {
			members, ok := item["leaders"].([]string)
			if !ok {
				members = []string{item["member"].(string)}
			}
			for _, v := range members {
				reasons[v] = append(reasons[v], part.kind)
			}
		}
	}
	g.Candidates = []row{}
	for name, why := range reasons {
		g.Candidates = append(g.Candidates, row{"member": name, "selected_by": why})
	}
	slices.SortFunc(g.Candidates, func(a, b row) int { return cmp.Compare(a["member"].(string), b["member"].(string)) })
	g.Counts["candidates"] = len(g.Candidates)
	g.Guide = map[string]string{
		"scope":        "Root and every reachable registry member. User to premise, including shortcuts. Unit weight.",
		"references":   "Zero-based indices into nodes, edges and regions. Summary names use family.Name when unique. Match nodes by full ID across snapshots.",
		"ranks":        "Inclusive tie intervals excluding root. Node previews include cutoff ties.",
		"closure":      "Distinct reachable members including self.",
		"dominated":    "Members reachable only through this node, including self. idom is its immediate dominator.",
		"greedy_cover": "Repeatedly take the branch adding the most unseen members. Ties use full ID.",
		"after_one":    "Each row assumes the indexed branch is known. Columns give gains in branches order.",
		"after_two":    "Gains in frontier order given two frontier branches. Frontier branches cannot be reached via another branch.",
		"region":       "Members reached by exactly this set of root branches. Peaks have no user in the region.",
		"leaders":      "Peaks maximizing closure inside the region. Witnesses give a shortest path from each branch.",
		"exact_pair":   "Of the full intersection, only members reached by exactly these two branches.",
		"candidates":   "Union of both node previews, positive greedy choices and leaders of incomparable shared regions.",
	}
}
