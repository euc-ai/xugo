package proofdag

import (
	"cmp"
	"slices"
)

// Start with the coarsest partition stable under the multisets of incoming
// and outgoing colors. Sorting those descriptions fixes a structural order
// even if every member is renamed.
func (g *graph) colors() []int {
	type signature struct {
		color       int
		users, deps []int
	}
	keys := make([]signature, len(g.Nodes))
	order := slices.Clone(g.order)
	less := func(i, j int) int {
		a, b := keys[i], keys[j]
		return cmp.Or(cmp.Compare(a.color, b.color), slices.Compare(a.users, b.users), slices.Compare(a.deps, b.deps))
	}
	color := make([]int, len(order))
	neighbors := func(ids []int) []int {
		out := make([]int, len(ids))
		for j, v := range ids {
			out[j] = color[v]
		}
		slices.Sort(out)
		return out
	}
	for {
		for i, n := range g.Nodes {
			keys[i] = signature{color[i], neighbors(g.users[i]), neighbors(n.Deps)}
		}
		slices.SortFunc(order, less)
		label, changed := 0, false
		for k, i := range order {
			if k > 0 && less(i, order[k-1]) != 0 {
				label++
			}
			changed = changed || color[i] != label
			color[i] = label
		}
		if !changed {
			return color
		}
	}
}

type weights []map[int]int64

// Every undirected link contributes two arcs, including after contraction.
func (a weights) contract(groups []int) weights {
	out := make(weights, slices.Max(groups)+1)
	for i := range out {
		out[i] = map[int]int64{}
	}
	for i, links := range a {
		for j, w := range links {
			out[groups[i]][groups[j]] += w
		}
	}
	return out
}

// Move a vertex only for a strict increase in modularity. Integer gain
// numerators and a deterministic tie break avoid map-order effects.
func (a weights) improve(total int64) []int {
	part := make([]int, len(a))
	degree := make([]int64, len(a))
	for u, row := range a {
		part[u] = u
		for _, w := range row {
			degree[u] += w
		}
	}
	volume := slices.Clone(degree)
	for {
		moved := false
		for u, row := range a {
			old, d := part[u], degree[u]
			volume[old] -= d
			links := map[int]int64{}
			for v, w := range row {
				if u != v {
					links[part[v]] += w
				}
			}
			best := old
			score := links[old]*total - volume[old]*d
			if score < 0 {
				best, score = len(volume), 0
			}
			for label, w := range links {
				gain := w*total - volume[label]*d
				if gain > score || gain == score && best != old && best != len(volume) && label < best {
					best, score = label, gain
				}
			}
			if best == len(volume) {
				volume = append(volume, 0)
			}
			part[u] = best
			volume[best] += d
			moved = moved || old != best
		}
		if !moved {
			break
		}
	}
	labels := map[int]int{}
	for u, p := range part {
		if _, ok := labels[p]; !ok {
			labels[p] = len(labels)
		}
		part[u] = labels[p]
	}
	return part
}

func (g *graph) communities() ([]int, float64) {
	group := g.colors()
	total := int64(2 * g.offset[len(g.Nodes)])
	if total == 0 {
		return group, 0
	}
	a := make(weights, len(g.Nodes))
	for i := range a {
		a[i] = map[int]int64{}
	}
	for u, n := range g.Nodes {
		for _, v := range n.Deps {
			a[u][v]++
			a[v][u]++
		}
	}
	a = a.contract(group)
	for {
		part := a.improve(total)
		if slices.Max(part)+1 == len(a) {
			break
		}
		for u, p := range group {
			group[u] = part[p]
		}
		a = a.contract(part)
	}
	var quality int64
	for i, row := range a {
		var volume int64
		for _, w := range row {
			volume += w
		}
		quality += row[i]*total - volume*volume
	}
	return group, float64(quality) / float64(total*total)
}
