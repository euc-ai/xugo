package tactic

import (
	"context"
	"testing"

	"github.com/euc-ai/xugo/utils"
	"github.com/stretchr/testify/require"
)

// rwTwoTargets is `f(m) = d, P(f(m)) ⊢ Q(f(m))`: the rule rewrites a
// hypothesis and the conclusion, one a pass.
func rwTwoTargets() (goal Prop, eq, lhs Term) {
	m, d := Var("m", TypeA), Var("d", TypeA)
	f := Var("f", MakeFun(TypeA, TypeA))
	P := Var("P", MakeFun(TypeA, TypeBool))
	Q := Var("Q", MakeFun(TypeA, TypeBool))
	lhs = f.Apply(m).Core()
	eq = f.Apply(m).Eq(d).Core()
	return testProp(Q.Apply(lhs).Core(), eq, P.Apply(lhs).Core()), eq, lhs
}

// rwNoTarget is `f(m) = d, P(m) ⊢ Q(d)`: f(m) stands nowhere but in the
// equation, so the rule as written rewrites nothing, and flipped it
// rewrites the conclusion.
func rwNoTarget() (goal Prop, eq Term) {
	m, d := Var("m", TypeA), Var("d", TypeA)
	f := Var("f", MakeFun(TypeA, TypeA))
	P := Var("P", MakeFun(TypeA, TypeBool))
	Q := Var("Q", MakeFun(TypeA, TypeBool))
	eq = f.Apply(m).Eq(d).Core()
	return testProp(Q.Apply(d).Core(), eq, P.Apply(m).Core()), eq
}

// TestRwHypApplies_AnswersAsTheRwDoes: RwHypApplies is true exactly where
// the rw returns subgoals, in both directions, on a goal the rule
// rewrites and on one it does not.
func TestRwHypApplies_AnswersAsTheRwDoes(t *testing.T) {
	two, twoEq, _ := rwTwoTargets()
	none, noneEq := rwNoTarget()
	for _, row := range []struct {
		name string
		goal Prop
		eq   Term
		flip bool
		want bool
	}{
		{"two targets, as written", two, twoEq, false, true},
		{"two targets, flipped", two, twoEq, true, false},
		{"no target, as written", none, noneEq, false, false},
		{"no target, flipped", none, noneEq, true, true},
	} {
		t.Run(row.name, func(t *testing.T) {
			i := rwEqHypIndex(t, row.goal, row.eq)
			rewrites := RwHypTacticUntil(context.Background(), i, row.flip)(row.goal) != nil
			require.Equal(t, row.want, rewrites, "the rw itself")
			require.Equal(t, rewrites, RwHypApplies(context.Background(), i, row.flip, nil)(row.goal))
		})
	}
	// Out of range and not an equation, as the rw answers them.
	require.False(t, RwHypApplies(context.Background(), 7, false, nil)(two))
	notAnEquation := 1 - rwEqHypIndex(t, two, twoEq)
	require.False(t, RwHypApplies(context.Background(), notAnEquation, false, nil)(two))
}

// TestRwHypApplies_StopsAtItsFirstRewrite: the run RwHypApplies makes
// rewrites one target and returns, where the rw goes on to its fixpoint.
// The later passes and the tidy of each target they rewrite are what an
// rw spends on a large goal, and they decide nothing of whether it
// applies.
func TestRwHypApplies_StopsAtItsFirstRewrite(t *testing.T) {
	goal, eq, lhs := rwTwoTargets()
	i := rwEqHypIndex(t, goal, eq)
	holds := func(p Prop) int {
		n := 0
		for _, target := range append(p.Hyps(), p.Conclusion()) {
			if !target.Equals(eq) && hasSubTerm(target, lhs) {
				n++
			}
		}
		return n
	}
	require.Equal(t, 2, holds(goal))

	whole := RwHypTacticUntil(context.Background(), i, false)(goal)
	require.NotNil(t, whole)
	require.Equal(t, 0, holds(whole.ChildGoal(0)), "the rw rewrites every target")

	first := rwHypTactic(_RwRun{ctx: context.Background(), first: true}, i, false, nil)(goal)
	require.NotNil(t, first)
	require.Equal(t, 1, holds(first.ChildGoal(0)), "the first-rewrite run stops after one target")
}

// hasSubTerm reports whether sub occurs in t.
func hasSubTerm(t, sub Term) bool {
	if t.AlphaEquals(sub) {
		return true
	}
	if app, ok := t.AsAppliedTerm(); ok {
		return hasSubTerm(app.Fun(), sub) || hasSubTerm(app.Arg(), sub)
	}
	if abs, ok := t.AsAbsTerm(); ok {
		return hasSubTerm(abs.Body(), sub)
	}
	return false
}

// TestRwHypTacticUntil_ADoneContextCutsARuleThatRewritesNothing: the
// search of a pass reads the rw's context, so an rw whose context is
// done before the rule has been tried on every target is cut off and
// does not answer that the rule rewrites nothing. The search of a goal
// of tens of kilobytes for a rule that occurs nowhere is seconds, and a
// run that polled only between passes answered "does not apply" at the
// end of it, whatever its deadline.
func TestRwHypTacticUntil_ADoneContextCutsARuleThatRewritesNothing(t *testing.T) {
	goal, eq := rwNoTarget()
	i := rwEqHypIndex(t, goal, eq)
	require.Nil(t, RwHypTacticUntil(context.Background(), i, false)(goal), "the rule rewrites nothing")

	ctx, cancel := context.WithCancel(t.Context())
	cancel()
	for _, row := range []struct {
		name string
		run  func()
	}{
		{"the rw", func() { RwHypTacticUntil(ctx, i, false)(goal) }},
		{"its applicability", func() { RwHypApplies(ctx, i, false, nil)(goal) }},
	} {
		t.Run(row.name, func(t *testing.T) {
			defer func() {
				cut, ok := utils.AsCut(recover())
				require.True(t, ok, "a done context ends the search by a cut, not by an answer")
				require.Contains(t, cut.Where, "inside rw, in a pass of its fixpoint")
				require.ErrorIs(t, cut.Cause, context.Canceled)
			}()
			row.run()
		})
	}
}
