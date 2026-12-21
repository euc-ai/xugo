package refuter

import (
	"context"
	"testing"

	"github.com/euc-ai/xugo/core"
	"github.com/euc-ai/xugo/ext"
	"github.com/euc-ai/xugo/utils"
	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"
	"go.uber.org/goleak"
)

// constantWordGoal is the set driver's direction of a membership in
// the words over no index:
//
//	∀J z x. (∀i. (¬J(i) ∨ X(i, x(i))) ∧ (z(i) = x(i) ∨ J(i))) ⇔ P(J, z, X, x),
//	∀i. ¬E(i),  w = λi. c  ⊢  P(E, λi. c, X, w)
//
// P is the words over J that agree with z off J, E is empty, and w is
// the constant word. FUNEXT names the value of w from its pointwise
// clause, (λi. c) = w, and that equation rewrites the goal clause to
// ¬P(E, w, X, w); the definition's clauses, 13 of them with function
// variables in their heads, cost about 200 ms each to resolve with one
// another.
func constantWordGoal() Prop {
	word := MakeFun(TypeA, TypeB)
	set := MakeFun(TypeA, TypeBool)
	digits := MakeFun(TypeA, MakeFun(TypeB, TypeBool))
	c := Var("c", TypeB)
	i := Var("i", TypeA)
	J := Var("J", set)
	z := Var("z", word)
	x := Var("x", word)
	X := Var("X", digits)
	P := Var("P", MakeFun(set, MakeFun(word, MakeFun(digits, MakeFun(word, TypeBool)))))
	E := Var("E", set)
	w := Var("w", word)
	words := ForAll(J, z, x)(ForAll(i)(
		Not(J.Apply(i)).Or(X.Apply(i, x.Apply(i))).And(z.Apply(i).Eq(x.Apply(i)).Or(J.Apply(i)))).
		Eq(P.Apply(J, z, X, x)))
	constant := i.To(c)
	return TestProp(P.Apply(E, constant, X, w), words, ForAll(i)(Not(E.Apply(i))), w.Eq(constant))
}

// TestOpeningPass_TheRewrittenGoalOpens: the goal clause the naming
// equation rewrote, and so retired, opens the search in front of the
// initial clauses; the equation itself waits in the passive set. And
// the search refutes the goal.
func TestOpeningPass_TheRewrittenGoalOpens(t *testing.T) {
	defer goleak.VerifyNone(t)
	var cache utils.Map[core.TermKey, Prop]
	r := CreateRefuter(t.Context(), constantWordGoal(), &cache)
	require.NotNil(t, r)
	s := r.initialState()
	require.False(t, s.isRefuted())
	s.deriveAtInit(context.Background())
	require.NotEmpty(t, s.derivedAtInit, "FUNEXT names the value of w")
	initial := s.activeSet.snapshot()

	opening := s.openingClauses()
	require.Len(t, opening, len(initial)+1)
	first := opening[0]
	assert.False(t, s.isInitClause(first), "an initial clause opens the search: %s", first)
	lit := first.EffectiveLit()
	assert.True(t, first.EffectiveNumLits() == 1 && ext.MatchesNOT(lit) != nil && lit.HasName("P"),
		"the rewritten goal clause opens the search: %s", first)
	assert.Equal(t, initial, opening[1:])

	ctx, cancel := context.WithTimeout(t.Context(), _PROVE_BUDGET)
	defer cancel()
	r = CreateRefuter(t.Context(), constantWordGoal(), &cache)
	r.Prove(ctx)
	assert.True(t, r.Refuted())
}
