package proof

import (
	"context"
	"fmt"
	"testing"
	"time"

	"github.com/euc-ai/xugo/core"
	"github.com/euc-ai/xugo/ext"
	"github.com/euc-ai/xugo/ext/prop"
	"github.com/stretchr/testify/require"
)

// choiceOverDenotedBlock is the leaf of a choice over a statement that
// holds, beside the chosen value, a block with n quantifiers nested
// inside atoms which does not read the value:
//
//	∀i. G(i) ⇒ ∃x. Q(i, x) ∧ ∃u. ⋀ₖ R(cₖ, i, u, S(λy. ∃z. T(cₖ, i, u, y, z)))
//	⊢ ∃f. ∀i. G(i) ⇒ Q(i, f(i)) ∧ ∃u. ⋀ₖ R(cₖ, i, u, S(λy. ∃z. T(cₖ, i, u, y, z)))
//
// The block is one term in the hypothesis and in the goal, so the
// conditioning stage denotes it, as it denotes the body of a large
// abbreviation. G, Q, R, S and T are free variables of the leaf, and the
// cₖ distinct free points, so no two clauses are one term.
func choiceOverDenotedBlock(n int) Prop {
	ind := TypeInd
	b := core.TypeBool()
	fun := func(ts ...core.HolType) core.HolType {
		r := ts[len(ts)-1]
		for i := len(ts) - 2; i >= 0; i-- {
			r = core.MakeFun(ts[i], r)
		}
		return r
	}
	G := ext.Var("G", fun(ind, b))
	Q := ext.Var("Q", fun(ind, ind, b))
	R := ext.Var("R", fun(ind, ind, ind, ind, b))
	S := ext.Var("S", fun(fun(ind, b), ind))
	T := ext.Var("T", fun(ind, ind, ind, ind, ind, b))
	i, x, y, z, u := ext.Var("i", ind), ext.Var("x", ind), ext.Var("y", ind), ext.Var("z", ind), ext.Var("u", ind)
	f := ext.Var("f", fun(ind, ind))
	var block *ext.TermWrapper
	for k := n - 1; k >= 0; k-- {
		c := ext.Var(core.TermName(fmt.Sprintf("c%d", k)), ind)
		inner := y.To(ext.Exists(z)(T.Apply(c, i, u, y, z)))
		clause := R.Apply(c, i, u, S.Apply(inner))
		if block == nil {
			block = clause
		} else {
			block = clause.And(block)
		}
	}
	body := func(at ext.TermLike) *ext.TermWrapper {
		return Q.Apply(i, at).And(ext.Exists(u)(block))
	}
	hyp := ext.ForAll(i)(G.Apply(i).Imply(ext.Exists(x)(body(x))))
	goal := ext.Exists(f)(ext.ForAll(i)(G.Apply(i).Imply(body(f.Apply(i)))))
	return prop.MakeProp(goal.Core(), hyp.Core())
}

// byRouteUntil is byRoute under a deadline, which the run has to end
// inside: a run the deadline cuts off fails the test with what was cut,
// and so does one that closes after a rung's prelude ran into it.
func byRouteUntil(t *testing.T, env *ProverEnv, goal Prop, within time.Duration) (closed bool, route string) {
	t.Helper()
	ctx, cancel := context.WithTimeout(t.Context(), within)
	defer cancel()
	spec := guardedBySpec(goal)
	spec.Closed = func(r string) { route = r }
	n := CreateGoalStack(goal)
	defer func() {
		if r := recover(); r != nil {
			t.Fatalf("the By did not end within %s: %v", within, r)
		}
	}()
	closed = ApplyByStep(n, env, ctx, spec) && n.Proved()
	require.NoError(t, ctx.Err(), "the By ends within %s", within)
	return closed, route
}

// TestByLadder_ChoiceOverADenotedBlockClosesAsTheRoundOpens: the By that
// takes the choice function of a hypothesis whose statement holds a
// large block the conditioning stage denotes. The stage's Basic() after
// the denotation takes the conclusion into the refute set, where the
// choice identity does not read it, and a closer handed that leaf builds
// the CNF of the denoted block: 2n rounds of the denoting stage, minutes
// at n = 64, which a live run's refuter budget cuts and a strict replay
// has no clock to cut. The keyless probe asks the identity of the leaf
// as the premises left it, so the By closes there with no key and no
// plan, and its strict replay ends as the live run does, by the same
// route.
func TestByLadder_ChoiceOverADenotedBlockClosesAsTheRoundOpens(t *testing.T) {
	goal := choiceOverDenotedBlock(64)
	st := NewMemoryCNFStore()

	rec := makeStepTestEnv()
	rec.ProofService.CNFStore = st
	closed, route := byRouteUntil(t, rec, goal, time.Minute)
	require.True(t, closed, "the By closes live")
	require.Equal(t, choiceFunctionRoute, route)
	require.Empty(t, st.Proofs(), "no certificate")
	require.Empty(t, st.Plans(), "no plan")

	strict := makeStepTestEnv()
	strict.ProofService.CNFStore = st
	strict.RequireCNFCacheHit = true
	closed, route = byRouteUntil(t, strict, goal, time.Minute)
	require.True(t, closed, "and under a strict replay")
	require.Equal(t, choiceFunctionRoute, route)
}

// TestByLadder_ChoiceIdentityIsAskedOfEachRoundsLeaf: the choice is the
// second conjunct of the goal, and the first is a hypothesis. The round
// that closes the first conjunct by assumption leaves the choice as the
// leaf the next round opens on, and the keyless probe asks the identity
// of that leaf too: the leaf the premises left is the conjunction, which
// the identity does not read.
func TestByLadder_ChoiceIdentityIsAskedOfEachRoundsLeaf(t *testing.T) {
	choice := choiceOverDenotedBlock(64)
	held := ext.Var("H", core.TypeBool())
	goal := prop.MakeProp(held.And(choice.Conclusion()).Core(), held.Core(), choice.Hyp(0))

	st := NewMemoryCNFStore()
	env := makeStepTestEnv()
	env.ProofService.CNFStore = st
	closed, route := byRouteUntil(t, env, goal, time.Minute)
	require.True(t, closed)
	require.Contains(t, route, choiceFunctionRoute)
	require.Empty(t, st.Proofs(), "no certificate")
	require.Empty(t, st.Plans(), "no plan")
}
