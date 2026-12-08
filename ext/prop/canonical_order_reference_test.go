package prop

import (
	"fmt"
	"math/rand"
	"slices"
	"sort"
	"strconv"
	"testing"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"

	"github.com/euc-ai/xugo/ext"
)

// _ReferenceLabeling is the canonical labeling with nothing spared: a
// round asks a signature of every binder, each a whole evaluation of
// the key with the binder marked, the body is serialized whatever the
// binders' types, and a leaf's key is computed where the leaf is
// reached. canonicalBinderOrder is held to its answers.
type _ReferenceLabeling struct {
	vars     []VarTerm
	ids      []string
	template *_KeyTemplate
	identity string
}

func referenceBinderOrder(vars []VarTerm, body Term) []VarTerm {
	n := len(vars)
	if n < 2 {
		return slices.Clone(vars)
	}
	c := newReferenceLabeling(vars, body)
	order, _ := c.search((&_CanonicalLabeling{vars: vars}).typeColors())
	out := make([]VarTerm, n)
	for pos, i := range order {
		out[pos] = vars[i]
	}
	return out
}

func newReferenceLabeling(vars []VarTerm, body Term) *_ReferenceLabeling {
	c := &_ReferenceLabeling{vars: vars, ids: make([]string, len(vars))}
	for i, v := range vars {
		c.ids[i] = varID(v)
	}
	c.template = openKey(body, c.ids)
	c.identity = c.template.eval(c.ids)
	return c
}

func (c *_ReferenceLabeling) search(color []int) (order []int, key string) {
	n := len(c.vars)
	color = c.refine(color)
	if countColors(color) == n {
		order = make([]int, n)
		for i := range order {
			order[i] = i
		}
		sort.Slice(order, func(a, b int) bool { return color[order[a]] < color[order[b]] })
		return order, c.leafKey(order)
	}
	class := -1
	for cl := 0; cl < n && class < 0; cl++ {
		members := 0
		for i := range color {
			if color[i] == cl {
				members++
			}
		}
		if members > 1 {
			class = cl
		}
	}
	var explored [][]int
	var bestOrder []int
	bestKey := ""
	for i := range color {
		if color[i] != class {
			continue
		}
		branch := c.refine(individualized(color, class, i))
		if slices.ContainsFunc(explored, func(e []int) bool { return c.automorphismBetween(e, branch) }) {
			continue
		}
		explored = append(explored, branch)
		o, k := c.search(branch)
		if bestOrder == nil || k < bestKey {
			bestOrder, bestKey = o, k
		}
	}
	return bestOrder, bestKey
}

func (c *_ReferenceLabeling) automorphismBetween(a, b []int) bool {
	n := len(a)
	classes := countColors(a)
	if countColors(b) != classes {
		return false
	}
	byColorA := make([][]int, classes)
	byColorB := make([][]int, classes)
	for j := range n {
		byColorA[a[j]] = append(byColorA[a[j]], j)
		byColorB[b[j]] = append(byColorB[b[j]], j)
	}
	sigma := make([]int, n)
	for col := range classes {
		A, B := byColorA[col], byColorB[col]
		if len(A) != len(B) {
			return false
		}
		var onlyA, onlyB []int
		i, k := 0, 0
		for i < len(A) || k < len(B) {
			switch {
			case k == len(B) || (i < len(A) && A[i] < B[k]):
				onlyA = append(onlyA, A[i])
				i++
			case i == len(A) || B[k] < A[i]:
				onlyB = append(onlyB, B[k])
				k++
			default:
				sigma[A[i]] = A[i]
				i++
				k++
			}
		}
		for m := range onlyA {
			sigma[onlyA[m]] = onlyB[m]
		}
	}
	tokens := make([]string, n)
	for j, image := range sigma {
		tokens[j] = c.ids[image]
	}
	return c.template.eval(tokens) == c.identity
}

func (c *_ReferenceLabeling) refine(color []int) []int {
	n := len(c.vars)
	tokens := make([]string, n)
	for {
		for j := range tokens {
			tokens[j] = "κ" + strconv.Itoa(color[j])
		}
		sigs := make([]string, n)
		for i := range c.vars {
			own := tokens[i]
			tokens[i] = "μ"
			sigs[i] = c.template.eval(tokens)
			tokens[i] = own
		}
		idx := make([]int, n)
		for i := range idx {
			idx[i] = i
		}
		sort.SliceStable(idx, func(a, b int) bool {
			ia, ib := idx[a], idx[b]
			if color[ia] != color[ib] {
				return color[ia] < color[ib]
			}
			return sigs[ia] < sigs[ib]
		})
		next := make([]int, n)
		rank := -1
		for k, i := range idx {
			if k == 0 || color[i] != color[idx[k-1]] || sigs[i] != sigs[idx[k-1]] {
				rank++
			}
			next[i] = rank
		}
		if countColors(next) == countColors(color) {
			return next
		}
		color = next
	}
}

func (c *_ReferenceLabeling) leafKey(order []int) string {
	tokens := make([]string, len(order))
	for pos, i := range order {
		tokens[i] = "#" + strconv.Itoa(pos)
	}
	return c.template.eval(tokens)
}

// randomBlock is a block's binders and a body over them: a chain of
// clauses drawn from few predicates, so that some binders are told
// apart by a clause, some only through another binder, and some not at
// all. The binders come in two types, in an order of the generator's.
func randomBlock(rng *rand.Rand, binders, clauses int) ([]VarTerm, Term) {
	types := []HolType{TypeInd, TypeA}
	vars := make([]*ext.TermWrapper, binders)
	out := make([]VarTerm, binders)
	for i := range vars {
		vars[i] = Var(TermName(fmt.Sprintf("x%d", i)), types[rng.Intn(4)/3])
		out[i] = vars[i].Core().(VarTerm)
	}
	pick := func() *ext.TermWrapper { return vars[rng.Intn(binders)] }
	free := Var("a", TypeInd)
	atom := func() *ext.TermWrapper {
		x, y := pick(), pick()
		tx, ty := x.Core().(VarTerm).Type(), y.Core().(VarTerm).Type()
		k := rng.Intn(2)
		switch rng.Intn(6) {
		case 0:
			return Var(TermName(fmt.Sprintf("P%d", k)), MakeFun(tx, TypeBool)).Apply(x)
		case 1:
			return Var(TermName(fmt.Sprintf("R%d", k)), MakeFun(tx, ty, TypeBool)).Apply(x, y)
		case 2:
			return Not(Var(TermName(fmt.Sprintf("R%d", k)), MakeFun(tx, ty, TypeBool)).Apply(x, y))
		case 3:
			return x.Eq(Var("g", MakeFun(ty, tx)).Apply(y))
		case 4:
			z := Var("z", ty)
			return Exists(z)(Var("R0", MakeFun(tx, ty, TypeBool)).Apply(x, z).And(
				Var("R1", MakeFun(ty, ty, TypeBool)).Apply(z, y)))
		default:
			return Var("Q", MakeFun(TypeInd, tx, TypeBool)).Apply(free, x)
		}
	}
	var chain []*ext.TermWrapper
	for range clauses {
		clause := atom()
		for range rng.Intn(3) {
			if rng.Intn(4) == 0 {
				clause = clause.Or(atom().And(atom()))
			} else {
				clause = clause.Or(atom())
			}
		}
		chain = append(chain, clause)
	}
	for len(chain) > 1 {
		i := rng.Intn(len(chain) - 1)
		chain = append(chain[:i], append([]*ext.TermWrapper{chain[i].And(chain[i+1])}, chain[i+2:]...)...)
	}
	rng.Shuffle(len(out), func(i, j int) { out[i], out[j] = out[j], out[i] })
	return out, chain[0]
}

// The labeling is the reference's on every block: sparing a signature,
// a serialization or a leaf's key changes no answer.
func TestCanonicalBinderOrderIsTheReferenceLabeling(t *testing.T) {
	searched := 0
	for seed := range int64(400) {
		rng := rand.New(rand.NewSource(seed))
		vars, body := randomBlock(rng, 2+rng.Intn(8), 1+rng.Intn(9))
		want := referenceBinderOrder(vars, body)
		got := canonicalBinderOrder(vars, body)
		require.Equal(t, names(want), names(got), "seed %d: %s", seed, ext.PrintTerm(body))
		c := newCanonicalLabeling(vars, body)
		c.best(c.typeColors())
		if c.nodes > 1 {
			searched++
		}
	}
	assert.Greater(t, searched, 40, "blocks the refinement alone does not order")
}

// A refinement is the reference's from any coloring, the colorings a
// search reaches by individualizing among them.
func TestRefineIsTheReferenceRefinement(t *testing.T) {
	for seed := range int64(200) {
		rng := rand.New(rand.NewSource(seed))
		vars, body := randomBlock(rng, 2+rng.Intn(8), 1+rng.Intn(9))
		c, ref := newCanonicalLabeling(vars, body), newReferenceLabeling(vars, body)
		color := c.typeColors()
		for step := 0; ; step++ {
			want := ref.refine(color)
			require.Equal(t, want, c.refine(color), "seed %d step %d", seed, step)
			color = want
			class := -1
			for cl := range len(color) {
				if slices.Index(color, cl) != lastIndex(color, cl) {
					class = cl
					break
				}
			}
			if class < 0 {
				break
			}
			var members []int
			for i, cl := range color {
				if cl == class {
					members = append(members, i)
				}
			}
			color = individualized(color, class, members[rng.Intn(len(members))])
		}
	}
}

func lastIndex(s []int, v int) int {
	for i := len(s) - 1; i >= 0; i-- {
		if s[i] == v {
			return i
		}
	}
	return -1
}

// marked is eval for the tokens of the last fill with one of them
// changed, at every slot, and fill is eval.
func TestKeyTemplateMarkedIsEvalWithOneTokenChanged(t *testing.T) {
	for seed := range int64(200) {
		rng := rand.New(rand.NewSource(seed))
		vars, body := randomBlock(rng, 2+rng.Intn(8), 1+rng.Intn(9))
		ids := make([]string, len(vars))
		tokens := make([]string, len(vars))
		for i, v := range vars {
			ids[i] = varID(v)
			tokens[i] = "κ" + strconv.Itoa(rng.Intn(3))
		}
		template := openKey(body, ids)
		require.Equal(t, template.eval(tokens), template.fill(tokens), "seed %d", seed)
		for i := range vars {
			own := tokens[i]
			tokens[i] = "μ"
			require.Equal(t, template.eval(tokens), template.marked(tokens, i+1), "seed %d slot %d", seed, i+1)
			tokens[i] = own
		}
	}
}

// A signature is compared within a class only, so a binder alone in its
// class is asked for none: binders of one type that a clause each tells
// apart cost one signature each, in the round that splits them, and
// binders of different types cost none and no reading of the body.
func TestRefineAsksNoSignatureOfABinderAloneInItsClass(t *testing.T) {
	const n = 40
	var vars []VarTerm
	var body *ext.TermWrapper
	for i := range n {
		x := Var(TermName(fmt.Sprintf("x%d", i)), TypeInd)
		clause := Var(TermName(fmt.Sprintf("P%d", i)), MakeFun(TypeInd, TypeBool)).Apply(x)
		vars = append(vars, x.Core().(VarTerm))
		if body == nil {
			body = clause
		} else {
			body = body.And(clause)
		}
	}
	c := newCanonicalLabeling(vars, body)
	order := c.best(c.typeColors())
	assert.Len(t, order, n)
	assert.Equal(t, 1, c.nodes)
	assert.Equal(t, n, c.signatures)
	assert.Equal(t, names(referenceBinderOrder(vars, body)), names(canonicalBinderOrder(vars, body)))

	x, f := Var("x", TypeInd), Var("f", MakeFun(TypeInd, TypeInd))
	typed := []VarTerm{f.Core().(VarTerm), x.Core().(VarTerm)}
	apart := &_CanonicalLabeling{vars: typed}
	assert.Equal(t, 2, countColors(apart.typeColors()))
	clause := f.Apply(x).Eq(x)
	assert.Equal(t, names(referenceBinderOrder(typed, clause)), names(canonicalBinderOrder(typed, clause)))
}

// A class the refinement cannot split need not be a class of binders
// alike: in a triangle beside a square every vertex has two neighbors,
// and a signature tells none from another, but a vertex of the triangle
// is carried onto no vertex of the square. The search then explores a
// branch for each and keeps the leaf with the least key, the choice the
// reference makes, from whatever order the binders are listed in.
func TestCanonicalBinderOrderComparesLeavesTheRefinementCannotSplit(t *testing.T) {
	E := Var("E", MakeFun(TypeInd, TypeInd, TypeBool))
	vertex := make([]*ext.TermWrapper, 7)
	vars := make([]VarTerm, 7)
	for i := range vertex {
		vertex[i] = Var(TermName(fmt.Sprintf("v%d", i)), TypeInd)
		vars[i] = vertex[i].Core().(VarTerm)
	}
	var body *ext.TermWrapper
	for _, e := range [][2]int{{0, 1}, {1, 2}, {2, 0}, {3, 4}, {4, 5}, {5, 6}, {6, 3}} {
		edge := E.Apply(vertex[e[0]], vertex[e[1]]).And(E.Apply(vertex[e[1]], vertex[e[0]]))
		if body == nil {
			body = edge
		} else {
			body = body.And(edge)
		}
	}
	c := newCanonicalLabeling(vars, body)
	refined := c.refine(c.typeColors())
	require.Equal(t, 1, countColors(refined), "the refinement splits nothing")

	ref := newReferenceLabeling(vars, body)
	_, least := ref.search(c.typeColors())
	keys := map[string]bool{}
	for i := range vars {
		_, key := ref.search(individualized(refined, 0, i))
		keys[key] = true
	}
	require.Len(t, keys, 2, "a leaf below a triangle vertex and one below a square vertex")
	for seed := range int64(20) {
		rng := rand.New(rand.NewSource(seed))
		listed := slices.Clone(vars)
		rng.Shuffle(len(listed), func(i, j int) { listed[i], listed[j] = listed[j], listed[i] })
		require.Equal(t, names(referenceBinderOrder(listed, body)), names(canonicalBinderOrder(listed, body)), "seed %d", seed)
		lc := newCanonicalLabeling(listed, body)
		_, key := lc.search(lc.typeColors())
		require.Equal(t, least, key, "seed %d", seed)
	}
}
