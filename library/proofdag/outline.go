package proofdag

import (
	"cmp"
	"fmt"
	"slices"
	"strings"
)

// The outline of a proof is read off its DAG alone, the same way for
// every theorem: the members worth a row in a drawing of the proof, the
// citations among them, and their sorting into streams.
//
//  1. The steps are the members of largest closure, the first Steps of
//     them with the ties at the cut. A member's closure is all it stands
//     on, so these are the statements that already stand on most of the
//     proof. A user of a step is a step, so every link between two steps
//     is a direct citation.
//  2. The landmarks are, among the members that are not steps but whose
//     immediate dominator is one, the Landmarks that dominate the most,
//     none dominating less than one part in landmarkShare of the DAG:
//     the largest pieces the steps reach through one door, whether one
//     step cites the door or several branches share it.
//  3. Add and Drop are a reader's corrections, by full ID. A member
//     added takes its place by the same rules as the rest; the root is
//     never dropped.
//  4. A chosen member is linked to the nearest chosen members it stands
//     on: those it reaches by a path that passes no other chosen member.
//     A citation that a longer route through chosen members repeats is
//     no link, except in a triangle, where the cited member has those
//     two users and no other.
//  5. Each member flows to its nearest user, the one of smallest
//     closure, which makes of the links a tree, some members flowing to
//     further users as well. The tree is cut into at most Streams
//     streams where branches meet: the largest branch comes off the
//     stream nearest the root that is still large, so the root's own
//     stream is divided first and the largest of its branches after it.
//     The root then stands alone in the root column, which no count
//     includes; what its stream held besides it stays a stream.

// OutlineOptions are the sizes an outline is drawn to and a reader's
// corrections to it.
type OutlineOptions struct {
	Steps     int      `json:"steps"`
	Landmarks int      `json:"landmarks"`
	Streams   int      `json:"streams"`
	Add       []string `json:"add,omitempty"`
	Drop      []string `json:"drop,omitempty"`
}

// Outline is a proof's outline. A member is named by a key: its bare
// name, or its family's last directory and its name where two chosen
// members share one. Streams opens with the root column, the root alone
// and no edge, and the streams follow in the order they were cut, what
// the root's stream kept besides the root first. Cut is the closure of
// the smallest step, and Landmarks the keys of the landmarks, the one
// dominating most first.
type Outline struct {
	Root      string
	Nodes     map[string]string
	Streams   []OutlineStream
	Steps     int
	Cut       int
	Landmarks []string
	Triangles int
}

// OutlineStream is a stream: the key of the member it ends at, the keys
// of its members, the one of largest closure first, and its edges, each
// from a premise to a member that cites it. An edge is listed in the stream of the member it starts
// from: first the flows inside the stream, into each member in turn,
// then the stream's own flow out of it, then the further users of its
// members, then the triangles.
type OutlineStream struct {
	End     string
	Members []string
	Edges   [][2]string
}

const (
	// A landmark dominates at least one part in landmarkShare of the DAG.
	landmarkShare = 200
	// Branches meet at a member with two or more inflows of streamLeast
	// members or more, and a stream of streamEnough members or fewer is
	// not cut further.
	streamLeast  = 5
	streamEnough = 12
)

// Outline reads the outline of the report's proof. The options are a
// reader's: sizes below one, or an ID to add or drop that names no
// member of the proof, are an error.
func (r *Report) Outline(o OutlineOptions) (*Outline, error) {
	if o.Steps < 1 || o.Landmarks < 0 || o.Streams < 1 {
		return nil, fmt.Errorf("an outline has at least one step and one stream, and no fewer than zero landmarks: %d, %d, %d", o.Steps, o.Streams, o.Landmarks)
	}
	n := len(r.Nodes)
	at := func(id string) (int, error) {
		i, found := slices.BinarySearchFunc(r.Nodes, id, func(node Node, id string) int { return cmp.Compare(node.ID, id) })
		if !found {
			return 0, fmt.Errorf("%s is no member of the proof of %s", id, r.Root)
		}
		return i, nil
	}
	root, err := at(r.Root)
	if err != nil {
		panic(fmt.Sprintf("proofdag: the report holds no node for its root %s", r.Root))
	}

	// Every member's closure as a set, premises before their users.
	users := make([][]int, n)
	pending := make([]int, n)
	var ready []int
	for u, node := range r.Nodes {
		pending[u] = len(node.Deps)
		if pending[u] == 0 {
			ready = append(ready, u)
		}
		for _, v := range node.Deps {
			users[v] = append(users[v], u)
		}
	}
	closure := make([]set, n)
	for len(ready) > 0 {
		u := ready[len(ready)-1]
		ready = ready[:len(ready)-1]
		s := make(set, (n+63)/64)
		s.add(u)
		for _, v := range r.Nodes[u].Deps {
			s.union(closure[v])
		}
		closure[u] = s
		for _, p := range users[u] {
			if pending[p]--; pending[p] == 0 {
				ready = append(ready, p)
			}
		}
	}
	size := func(v int) int { return r.Nodes[v].Closure }
	bySize := func(a, b int) int { return cmp.Or(cmp.Compare(size(a), size(b)), cmp.Compare(a, b)) }

	// The steps, the landmarks, and the reader's corrections.
	sizes := make([]int, n)
	for v := range r.Nodes {
		sizes[v] = size(v)
	}
	slices.SortFunc(sizes, func(a, b int) int { return cmp.Compare(b, a) })
	out := &Outline{Cut: sizes[min(o.Steps, n)-1], Nodes: map[string]string{}}
	chosen := make([]bool, n)
	for v := range r.Nodes {
		if size(v) >= out.Cut {
			chosen[v] = true
			out.Steps++
		}
	}
	var doors []int
	for v, node := range r.Nodes {
		if !chosen[v] && node.Idom != nil && chosen[*node.Idom] && landmarkShare*node.Dominated >= n {
			doors = append(doors, v)
		}
	}
	slices.SortFunc(doors, func(a, b int) int {
		return cmp.Or(cmp.Compare(r.Nodes[b].Dominated, r.Nodes[a].Dominated), cmp.Compare(a, b))
	})
	doors = doors[:min(o.Landmarks, len(doors))]
	for _, v := range doors {
		chosen[v] = true
	}
	for _, id := range o.Add {
		v, err := at(id)
		if err != nil {
			return nil, err
		}
		chosen[v] = true
	}
	for _, id := range o.Drop {
		v, err := at(id)
		if err != nil {
			return nil, err
		}
		chosen[v] = false
	}
	chosen[root] = true
	var list []int
	for v := range r.Nodes {
		if chosen[v] {
			list = append(list, v)
		}
	}

	// The links: each chosen member's nearest chosen premises, and the
	// citations that close a triangle.
	near := map[int][]int{}
	var triangles [][2]int
	for _, v := range list {
		var below []int
		for _, w := range list {
			if w != v && closure[v].has(w) {
				below = append(below, w)
			}
		}
		for _, w := range below {
			if !slices.ContainsFunc(below, func(x int) bool { return x != w && closure[x].has(w) }) {
				near[v] = append(near[v], w)
			}
		}
		for _, w := range r.Nodes[v].Deps {
			if !chosen[w] || slices.Contains(near[v], w) || len(users[w]) != 2 {
				continue
			}
			other := users[w][0]
			if other == v {
				other = users[w][1]
			}
			if chosen[other] && slices.Contains(r.Nodes[v].Deps, other) {
				triangles = append(triangles, [2]int{w, v})
			}
		}
	}
	out.Triangles = len(triangles)

	// The river: the user each member flows to, its inflows with the
	// largest branch first, and its users nearest first.
	takers := map[int][]int{}
	for _, v := range list {
		for _, w := range near[v] {
			takers[w] = append(takers[w], v)
		}
	}
	to := map[int]int{}
	inflow := map[int][]int{}
	for _, w := range list {
		if len(takers[w]) == 0 {
			continue
		}
		slices.SortFunc(takers[w], bySize)
		to[w] = takers[w][0]
		inflow[to[w]] = append(inflow[to[w]], w)
	}
	rising := slices.Clone(list)
	slices.SortFunc(rising, bySize)
	weight := map[int]int{}
	for _, v := range rising {
		weight[v] = 1
		for _, w := range inflow[v] {
			weight[v] += weight[w]
		}
	}
	for _, v := range list {
		slices.SortFunc(inflow[v], func(a, b int) int { return cmp.Or(cmp.Compare(weight[b], weight[a]), cmp.Compare(a, b)) })
	}

	// The cut into streams, by the member each stream ends at.
	meeting := map[int]bool{}
	for _, v := range list {
		large := 0
		for _, w := range inflow[v] {
			if weight[w] >= streamLeast {
				large++
			}
		}
		meeting[v] = large > 1
	}
	heads := []int{root}
	level := map[int]int{root: 0}
	members := func(h int) []int {
		inside, todo := []int{}, []int{h}
		for len(todo) > 0 {
			v := todo[len(todo)-1]
			todo = todo[:len(todo)-1]
			inside = append(inside, v)
			for _, w := range inflow[v] {
				if _, cut := level[w]; !cut {
					todo = append(todo, w)
				}
			}
		}
		return inside
	}
	for len(heads) < o.Streams {
		order := slices.Clone(heads)
		count := map[int]int{}
		for _, h := range order {
			count[h] = len(members(h))
		}
		slices.SortFunc(order, func(a, b int) int {
			return cmp.Or(cmp.Compare(level[a], level[b]), cmp.Compare(count[b], count[a]), cmp.Compare(a, b))
		})
		best := -1
		for _, h := range order {
			inside := members(h)
			if len(inside) <= streamEnough {
				continue
			}
			slices.SortFunc(inside, bySize)
			below := map[int]int{}
			for _, v := range inside {
				below[v] = 1
				for _, w := range inflow[v] {
					if _, cut := level[w]; !cut {
						below[v] += below[w]
					}
				}
			}
			for _, w := range inside {
				if w == h || below[w] < streamLeast || !meeting[to[w]] {
					continue
				}
				if best < 0 || below[w] > below[best] || below[w] == below[best] && w < best {
					best = w
				}
			}
			if best >= 0 {
				level[best] = level[h] + 1
				break
			}
		}
		if best < 0 {
			break
		}
		heads = append(heads, best)
	}
	stream := map[int]int{}
	for _, h := range heads {
		for _, v := range members(h) {
			stream[v] = h
		}
	}
	// The root column: the root alone. What its stream holds besides the
	// root stays a stream, second, ending at its largest inflow.
	rest := -1
	for _, w := range inflow[root] {
		if stream[w] != root {
			continue
		}
		if rest < 0 {
			rest = w
			heads = slices.Insert(heads, 1, w)
		}
		for _, v := range members(w) {
			stream[v] = rest
		}
	}

	// The keys, and each stream's edges.
	name := func(v int) string { return r.Nodes[v].ID[strings.LastIndex(r.Nodes[v].ID, ".")+1:] }
	named := map[string]int{}
	for _, v := range list {
		named[name(v)]++
	}
	key := map[int]string{}
	for _, v := range list {
		key[v] = name(v)
		if named[key[v]] > 1 {
			key[v] = r.Nodes[v].ID[strings.LastIndex(r.Nodes[v].ID, "/")+1:]
		}
		if held, twice := out.Nodes[key[v]]; twice {
			panic(fmt.Sprintf("proofdag: %s and %s share the key %s", held, r.Nodes[v].ID, key[v]))
		}
		out.Nodes[key[v]] = r.Nodes[v].ID
	}
	out.Root = key[root]
	for _, v := range doors {
		if chosen[v] {
			out.Landmarks = append(out.Landmarks, key[v])
		}
	}
	for _, h := range heads {
		var mine []int
		for _, v := range list {
			if stream[v] == h {
				mine = append(mine, v)
			}
		}
		slices.SortFunc(mine, func(a, b int) int { return cmp.Or(cmp.Compare(size(b), size(a)), cmp.Compare(a, b)) })
		edges := [][2]string{}
		for _, v := range mine {
			for _, w := range inflow[v] {
				if stream[w] == h {
					edges = append(edges, [2]string{key[w], key[v]})
				}
			}
		}
		for _, w := range mine {
			if v, flows := to[w]; flows && stream[v] != h {
				edges = append(edges, [2]string{key[w], key[v]})
			}
		}
		for _, w := range mine {
			for _, v := range takers[w] {
				if v != to[w] {
					edges = append(edges, [2]string{key[w], key[v]})
				}
			}
		}
		for _, t := range triangles {
			if edge := [2]string{key[t[0]], key[t[1]]}; stream[t[0]] == h && !slices.Contains(edges, edge) {
				edges = append(edges, edge)
			}
		}
		keys := make([]string, len(mine))
		for i, v := range mine {
			keys[i] = key[v]
		}
		out.Streams = append(out.Streams, OutlineStream{End: key[h], Members: keys, Edges: edges})
	}
	return out, nil
}
