package proofdag

import (
	"math/big"
	"slices"
	"strconv"
)

// Each BFS supplies Brandes dependencies and counts of shortest prefixes.
// Reverse BFS counts shortest suffixes including the empty suffix. Their
// product counts individual shortest paths through the edge.
func (g *graph) pathStats() {
	n := len(g.Nodes)
	dist, prev := make([]int, n), make([]int, n)
	queue := make([]int, 0, n)
	sigma, tail, all := make([]big.Int, n), make([]big.Int, n), make([]big.Int, n)
	credit := make([]float64, n)
	through, bypass, shortest := make([]big.Int, len(g.Edges)), make([]big.Int, len(g.Edges)), make([]big.Int, len(g.Edges))
	var product big.Int
	for s, node := range g.Nodes {
		if len(node.Deps) == 0 {
			continue
		}
		for i := range dist {
			dist[i] = -1
		}
		queue = append(queue[:0], s)
		dist[s] = 0
		sigma[s].SetInt64(1)
		for i := 0; i < len(queue); i++ {
			u := queue[i]
			credit[u] = 0
			tail[u].SetInt64(1)
			all[u].SetInt64(0)
			for _, v := range g.Nodes[u].Deps {
				if dist[v] < 0 {
					dist[v], prev[v] = dist[u]+1, u
					queue = append(queue, v)
					sigma[v].SetInt64(0)
				}
				if dist[v] == dist[u]+1 {
					sigma[v].Add(&sigma[v], &sigma[u])
				}
			}
		}
		for _, u := range slices.Backward(queue) {
			for j, v := range g.Nodes[u].Deps {
				if dist[v] != dist[u]+1 {
					continue
				}
				id := g.offset[u] + j
				// Round the product before adding it on architectures with FMA.
				share := float64(fraction(&sigma[u], &sigma[v]) * (1 + credit[v]))
				credit[u] += share
				g.Edges[id].Betweenness += share
				through[id].Add(&through[id], product.Mul(&sigma[u], &tail[v]))
				tail[u].Add(&tail[u], &tail[v])
			}
		}
		if len(g.users[s]) == 0 {
			continue
		}
		// Every detour around u -> v has exactly one first hop s != v.
		// Once per s, count all paths from s in topological order.
		all[s].SetInt64(1)
		for _, u := range g.order {
			if dist[u] < 0 {
				continue
			}
			for _, v := range g.Nodes[u].Deps {
				all[v].Add(&all[v], &all[u])
			}
		}
		for _, u := range g.users[s] {
			for j, v := range g.Nodes[u].Deps {
				if v == s || dist[v] < 0 {
					continue
				}
				id := g.offset[u] + j
				e := &g.Edges[id]
				bypass[id].Add(&bypass[id], &all[v])
				e.Via = append(e.Via, [2]any{s, all[v].String()})
				d := 1 + dist[v]
				if e.BypassLength == nil || d < *e.BypassLength {
					e.BypassLength = &d
					path := []int{}
					for w := v; w != s; w = prev[w] {
						path = append(path, w)
					}
					e.Bypass = append(path, s, u)
					slices.Reverse(e.Bypass)
					shortest[id].Set(&sigma[v])
				} else if d == *e.BypassLength {
					shortest[id].Add(&shortest[id], &sigma[v])
				}
			}
		}
	}
	for i := range g.Edges {
		e := &g.Edges[i]
		e.BypassCount = bypass[i].String()
		e.ShortestCount = shortest[i].String()
		e.Through = through[i].String()
		// Round directly to decimal places, without rounding the scaled
		// binary product first.
		decimal := strconv.FormatFloat(e.Betweenness, 'f', 10, 64)
		value, err := strconv.ParseFloat(decimal, 64)
		if err != nil {
			panic(err)
		}
		e.Betweenness = value
	}
}

func fraction(a, b *big.Int) float64 {
	if b.BitLen() <= 53 {
		return float64(a.Uint64()) / float64(b.Uint64())
	}
	f, _ := new(big.Rat).SetFrac(a, b).Float64()
	return f
}
