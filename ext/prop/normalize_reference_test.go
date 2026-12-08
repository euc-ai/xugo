package prop

import (
	"fmt"
	"math/rand"
	"slices"
	"testing"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"

	"github.com/euc-ai/xugo/ext"
)

// referenceBlockSort is blockSort reading the body at every question:
// one walk per binder for whether the body mentions it, and one for the
// order of those it does.
func referenceBlockSort(
	vars VarList, s Term, quantify ext.QuantifierOp, rule func([]VarTerm, Term) []VarTerm,
) Term {
	var irrelevantVars []VarTerm
	var boundVars ext.VarList
	for v := range vars.Iter() {
		if s.HasFree(v) {
			boundVars.Add(v)
		} else {
			irrelevantVars = append(irrelevantVars, v)
		}
	}
	for _, v := range rule(s.Frees(boundVars.Has), s) {
		s = quantify(v)(s)
	}
	slices.SortFunc(irrelevantVars,
		func(v0, v1 VarTerm) int { return HolType.Compare(v0.Type(), v1.Type()) })
	for _, v := range irrelevantVars {
		s = quantify(v)(s)
	}
	return s
}

func referenceBlockRule(rule func([]VarTerm, Term) []VarTerm, forAllOnly bool) Rewrite {
	return func(t Term) *PropWrapper {
		if vars, s := DecomposesFORALL(t); !vars.Empty() {
			if _t := referenceBlockSort(vars, s, ForAll, rule).Core(); !t.Equals(_t) {
				return ReorderForAll(t, _t)
			}
			if forAllOnly {
				return nil
			}
		}
		if vars, s := DecomposesEXISTS(t); !vars.Empty() {
			if _t := referenceBlockSort(vars, s, Exists, rule).Core(); !t.Equals(_t) {
				return ReorderExists(t, _t)
			}
		}
		return nil
	}
}

// The two passes over a term's blocks, each reading the body at every
// question and labeling by the reference.
var (
	referenceDeepBlockSort = boolStructureRewrite(referenceBlockRule(appearanceOrder, false))
	referenceBinderStart   = blockStructureRewrite(referenceBlockRule(func(relevant []VarTerm, s Term) []VarTerm {
		order := referenceBinderOrder(relevant, s)
		slices.Reverse(order)
		return order
	}, true))
)

// randomFormula is a formula of nested quantifier blocks over a few
// predicates. Its binders draw their names from a small pool at two
// types, so a block can bind one name at both types and an inner block
// can bind an outer block's name again. It is in the form the passes
// over blocks are given: negation stands at atoms alone, a block binds
// no variable twice, and its body mentions each of its binders (two
// unmentioned binders of one type swap places at every sort). scope
// lists the variables an atom may mention, the free ones first.
func randomFormula(rng *rand.Rand, depth int, scope []*ext.TermWrapper) *ext.TermWrapper {
	pick := func() *ext.TermWrapper { return scope[rng.Intn(len(scope))] }
	if depth == 0 {
		x, y := pick(), pick()
		tx, ty := x.Core().(VarTerm).Type(), y.Core().(VarTerm).Type()
		k := rng.Intn(2)
		switch rng.Intn(4) {
		case 0:
			return Var(TermName(fmt.Sprintf("P%d", k)), MakeFun(tx, TypeBool)).Apply(x)
		case 1:
			return Var(TermName(fmt.Sprintf("R%d", k)), MakeFun(tx, ty, TypeBool)).Apply(x, y)
		case 2:
			return Not(Var(TermName(fmt.Sprintf("R%d", k)), MakeFun(tx, ty, TypeBool)).Apply(x, y))
		default:
			return x.Eq(Var("g", MakeFun(ty, tx)).Apply(y))
		}
	}
	switch rng.Intn(6) {
	case 0:
		return randomFormula(rng, depth-1, scope).And(randomFormula(rng, depth-1, scope))
	case 1:
		return randomFormula(rng, depth-1, scope).Or(randomFormula(rng, depth-1, scope))
	default:
		quantify := ForAll
		if rng.Intn(2) == 0 {
			quantify = Exists
		}
		names := []TermName{"x", "y", "z", "x'"}
		types := []HolType{TypeInd, TypeA}
		inner := slices.Clone(scope)
		var bound []*ext.TermWrapper
		for range 1 + rng.Intn(3) {
			v := Var(names[rng.Intn(len(names))], types[rng.Intn(len(types))])
			if slices.ContainsFunc(bound, func(b *ext.TermWrapper) bool { return b.Equals(v) }) {
				continue
			}
			bound = append(bound, v)
			inner = append(inner, v)
		}
		body := randomFormula(rng, depth-1, inner)
		for _, v := range bound {
			if !body.HasFree(v.Core().(VarTerm)) {
				body = body.And(Var("P0", MakeFun(v.Core().(VarTerm).Type(), TypeBool)).Apply(v))
			}
		}
		for _, v := range bound {
			body = quantify(v)(body)
		}
		return body
	}
}

func randomScope() []*ext.TermWrapper {
	return []*ext.TermWrapper{Var("a", TypeInd), Var("x", TypeA), Var("b", TypeA)}
}

func sameRewrite(t *testing.T, want, got *PropWrapper, format string, args ...any) {
	t.Helper()
	if want == nil || got == nil {
		require.True(t, want == nil && got == nil, fmt.Sprintf(format, args...))
		return
	}
	require.True(t, Rhs(want).Equals(Rhs(got)), fmt.Sprintf(format, args...))
}

// A block sorted from the body's remembered free variables is the block
// sorted from a walk of the body per question, for binders the body
// mentions and binders it does not.
func TestBlockSortIsTheReferenceBlockSort(t *testing.T) {
	frees := _BodyFrees{}
	for seed := range int64(300) {
		rng := rand.New(rand.NewSource(seed))
		scope := randomScope()
		var vars VarList
		for i := range 2 + rng.Intn(5) {
			v := Var(TermName(fmt.Sprintf("v%d", i)), []HolType{TypeInd, TypeA}[rng.Intn(2)])
			vars.Add(v.Core().(VarTerm))
			if rng.Intn(4) > 0 {
				scope = append(scope, v)
			}
		}
		body := randomFormula(rng, 1+rng.Intn(4), scope)
		for _, quantify := range []ext.QuantifierOp{ForAll, Exists} {
			want := referenceBlockSort(vars, body, quantify, appearanceOrder).Core()
			require.True(t, want.Equals(blockSort(vars, body, quantify, appearanceOrder, nil).Core()), "seed %d", seed)
			require.True(t, want.Equals(blockSort(vars, body, quantify, appearanceOrder, frees).Core()), "seed %d", seed)
			require.True(t, want.Equals(blockSort(vars, body, quantify, appearanceOrder, frees).Core()), "seed %d, asked again", seed)
		}
	}
}

// The pass that sorts every block and the pass that gives every block
// its start order reach the terms the reference passes reach: a body's
// free variables are a fact of the body, whatever was asked before.
func TestBlockPassesAreTheReferencePasses(t *testing.T) {
	sorted, started := 0, 0
	for seed := range int64(600) {
		rng := rand.New(rand.NewSource(seed))
		f := randomFormula(rng, 2+rng.Intn(4), randomScope()).Core()
		want, got := referenceDeepBlockSort(f), deepQuantifierBlockSortRewrite(f)
		sameRewrite(t, want, got, "block sort, seed %d: %s", seed, ext.PrintTerm(f))
		if want != nil {
			sorted++
		}
		want, got = referenceBinderStart(f), canonicalBinderStartRewrite(f)
		sameRewrite(t, want, got, "start order, seed %d: %s", seed, ext.PrintTerm(f))
		if want != nil {
			started++
		}
	}
	assert.Greater(t, sorted, 100, "formulas the block sort moves")
	assert.Greater(t, started, 100, "formulas the start order moves")
}

// One run of the block sort walks each body once: a prefix of n binders
// is n blocks over one body, and a block that moves has the blocks
// below it asked again.
func TestBlockSortWalksEachBodyOnce(t *testing.T) {
	const n = 12
	R := Var("R", MakeFun(TypeInd, TypeInd, TypeBool))
	y := Var("y", TypeInd)
	xs := make([]*ext.TermWrapper, n)
	var matrix *ext.TermWrapper
	for i := range xs {
		xs[i] = Var(TermName(fmt.Sprintf("x%d", i)), TypeInd)
		if matrix == nil {
			matrix = R.Apply(xs[i], y)
		} else {
			matrix = matrix.Or(R.Apply(xs[i], y))
		}
	}
	// ∀x₀ … xₙ₋₁. ∃y. R(x₀, y) ∨ … ∨ R(xₙ₋₁, y), the prefix listed against
	// the order the sort gives it.
	f := Exists(y)(matrix)
	for _, x := range xs {
		f = ForAll(x)(f)
	}
	frees := _BodyFrees{}
	w := deepQuantifierBlockSort(frees)(f.Core())
	require.NotNil(t, w, "the sort moves the prefix")
	assert.Len(t, frees, 2, "the prefix's body and the ∃ block's")
	sameRewrite(t, referenceDeepBlockSort(f.Core()), w, "the sorted term")
}
