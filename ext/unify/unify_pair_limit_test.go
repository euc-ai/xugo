package unify

import (
	"context"
	"testing"
	"time"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"

	"github.com/euc-ai/xugo/core"
	"github.com/euc-ai/xugo/ext"
	"github.com/euc-ai/xugo/utils"
)

// The search ends by itself on a flexible head over two function-typed
// variables against a rigid head, every variable instantiable: the pair
// the CNF refuter meets when a definition by ε, Hilbert-denoted to
// `pd(f, j, c) = α(j, c, f)`, is resolved against `pd(g, j₀, x₀)`.
//
// The projections through c and f keep every binding inside the bound
// on substitutions — the largest has 20 leaves, the bound is 28 — while
// the pair they are substituted into multiplies at each level of the
// search: 73, 319, 4,315, 702,103, then 17,796,515,827 leaves. A search
// that makes that pair walks it once a path, and the walk polls no
// context, so no deadline of the caller ends it. The limit on a pair's
// size ends those branches, and the search returns the unifiers of the
// others.
func TestUnify_SearchEndsWhereBindingsMultiplyAPair(t *testing.T) {
	num := core.MakeCompositeType(core.MakeMetaType("num", 0))
	real := core.MakeCompositeType(core.MakeMetaType("real", 0))
	vec := MakeFun(num, real)
	fn := MakeFun(vec, real)
	alpha := core.Var("α", MakeFun(num, vec, fn, real))
	pd := ext.TestConst("pd", MakeFun(fn, num, vec, real)).Core()
	s := Apply(alpha, core.Var("j", num), core.Var("c", vec), core.Var("f", fn))
	u := Apply(pd, core.Var("g", fn), core.Var("j0", num), core.Var("x0", vec))

	for _, run := range []struct {
		name     string
		deadline time.Duration
	}{
		{"under the work budget", 0},
		{"under a deadline", 5 * time.Second},
	} {
		t.Run(run.name, func(t *testing.T) {
			ctx := context.Background()
			if run.deadline > 0 {
				var cancel context.CancelFunc
				ctx, cancel = context.WithTimeout(ctx, run.deadline)
				defer cancel()
			}
			done := make(chan []TermSubstsGroup, 1)
			go func() { done <- UnifyTerms(ctx, s, u, utils.EmptyPredicate) }()
			select {
			case unifiers := <-done:
				require.NotEmpty(t, unifiers, "the pair has unifiers, the imitation α ↦ λz₀ z₁ z₂. pd(…) among them")
				for _, unifier := range unifiers {
					assert.True(t, ext.BetaEtaEquals(context.Background(), s.Substitute(unifier...), u.Substitute(unifier...)),
						"each answer unifies the pair")
				}
			case <-time.After(run.deadline + 10*time.Second):
				t.Fatal("no answer 10s past the end of the run: the search is inside one pair")
			}
		})
	}
}

// The limit on a pair is never under the size of the problem itself: two
// terms past the gate, 16,384 leaves each and differing at one leaf,
// are unified as before. Their first decomposition makes pairs of 8,192
// leaves, which a limit at the gate alone would refuse.
func TestUnify_ProblemPastTheGateIsStillUnified(t *testing.T) {
	a := core.MakeVarType("A")
	node := ext.TestConst("node", MakeFun(a, a, a)).Core()
	leaf := ext.TestConst("leaf", a).Core()
	other := ext.TestConst("other", a).Core()
	x := core.Var("x", a)

	const depth = 14
	// ground[d] is the full tree of depth d over leaf, one node a level.
	ground := []Term{leaf}
	for d := 1; d < depth; d++ {
		ground = append(ground, Apply(node, ground[d-1], ground[d-1]))
	}
	// spine ends at end and carries a full tree at every level.
	spine := func(end Term) Term {
		for d := range depth {
			end = Apply(node, ground[d], end)
		}
		return end
	}
	s, u := spine(x), spine(other)
	require.Greater(t, s.Size(), 2*core.NaiveWalkMemoThreshold, "the problem is past the gate")

	unifiers := UnifyTerms(context.Background(), s, u, utils.EmptyPredicate)
	require.Len(t, unifiers, 1)
	require.Len(t, unifiers[0], 1)
	assert.True(t, unifiers[0][0].VarTerm.Equals(x))
	assert.True(t, unifiers[0][0].Term.Equals(other))
}

// pairSizeLimit is the bound on substitutions, never under the gate,
// and no bound at all for a problem whose own size has overflowed.
func TestPairSizeLimit(t *testing.T) {
	a := core.MakeVarType("A")
	x, y := core.Var("x", a), core.Var("y", a)
	assert.Equal(t, core.NaiveWalkMemoThreshold, pairSizeLimit(x, y), "a small problem is held to the gate")

	pair := core.Var("pair", MakeFun(a, a, a))
	big := Term(x)
	for range 14 {
		big = Apply(pair, big, big)
	}
	assert.Equal(t, 2*big.Size()+_UNIFY_SIZE_LIMIT_THRES, pairSizeLimit(big, big), "a problem past the gate is held to its own size")

	for range 60 {
		big = Apply(pair, big, big)
	}
	require.Negative(t, big.Size(), "the tree size has overflowed")
	assert.Equal(t, treeSize(big), pairSizeLimit(big, x), "an overflowed problem has no limit")
}
