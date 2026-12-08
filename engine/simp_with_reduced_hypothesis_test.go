package engine

import (
	"context"
	"testing"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"

	"github.com/euc-ai/xugo/core"
	"github.com/euc-ai/xugo/ext"
	"github.com/euc-ai/xugo/ext/dsl"
)

// TestSimpWith_AHypothesisRuleMeetsAGoalTheSetRewrote: the induction
// step of "a power in the ring of endomorphisms is an iterate". The
// step's first simp_with computes the record's projections in the goal,
// `endomorphism_ring(G).mul` to `λf g. f ∘ g`, and leaves the induction
// hypothesis as stated; functions.ComposeApply, which applies the power
// to the point, also opens the composite inside the computed
// projection. The hypothesis given as a rule beside ComposeApply is
// read as that rule and the instance normal form reduce it
// (prover/tactic, addReducedReadings), so it rewrites the power the
// goal now spells, and the step is left reflexive. Before the reading,
// the same simp_with left the power standing and a `rw` by the
// hypothesis found no occurrence.
func TestSimpWith_AHypothesisRuleMeetsAGoalTheSetRewrote(t *testing.T) {
	e, s := boundSession(t, "algebra/ring/ring")
	parsed := dsl.ParsePropTextInScope("∀G:group_ops(A). ∀f:(A → A). ∀x:A. x ∈ G.carrier ⇒ "+
		"∀n:num. monoid_pow(endomorphism_ring(G).mul, endomorphism_ring(G).one, f, n)(x) = function_iterate(f, n, x)",
		s.StatementDoorScope())
	require.Empty(t, parsed.Errors)
	s.AddGoal(parsed.Prop)
	applyOnSoleGoal(t, e, s.ID, TacticReq{Type: "strip_quant"})
	applyOnSoleGoal(t, e, s.ID, TacticReq{Type: "strip_imp"})
	applyOnSoleGoal(t, e, s.ID, TacticReq{Type: "induction", Const: "n"})

	// The step is the goal holding the induction hypothesis.
	step := func(g core.Prop) bool { return g.NumHyps() == 2 }
	applyTo(t, e, s, step, TacticReq{Type: "simp_with",
		WithLemmas: []LemmaWithSpec{{Key: "comm_monoid.MonoidPowDef"}, {Key: "nat_arith.FunctionIterateSuc"}}})
	applyTo(t, e, s, step, TacticReq{Type: "simp_with",
		WithLemmas: []LemmaWithSpec{{Key: "functions.ComposeApply"}, {HypIndex: hypAt(t, e, s, step, "monoid_pow(")}}})

	left, right, isEq := core.MatchesEQ(openGoalWhere(t, e, s, step).Statement.Conclusion())
	require.True(t, isEq)
	assert.True(t, left.AlphaEquals(right), "the hypothesis rewrote the power the goal spells: %s = %s",
		ext.PrintTerm(left), ext.PrintTerm(right))
	g := openGoalWhere(t, e, s, step)
	res, err := e.ApplyStep(context.Background(), s.ID, &ApplyStepRequest{GoalID: g.ID, Tactic: TacticReq{Type: "basic"}})
	require.NoError(t, err)
	require.True(t, res.Success, "basic closes the reflexive step: %+v", res.Diagnostics)
	assert.Equal(t, "close", res.Effect)
}
