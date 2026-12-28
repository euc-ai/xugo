package tactic

import (
	"testing"

	"github.com/euc-ai/xugo/ext"
	"github.com/euc-ai/xugo/ext/prop"
	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"
)

// TestStripQuantAt_OpensTheFirstBindersOfAPrefix: the ∃-elimination at a
// hypothesis opens the count of binders it is given, from the front of
// the leading ∃-prefix, and leaves the rest bound in the hypothesis that
// replaces it. A prefix opened in parts mints the witnesses it mints
// opened at once, and ends on the same instance; a count the prefix
// does not have declines.
func TestStripQuantAt_OpensTheFirstBindersOfAPrefix(t *testing.T) {
	x, y, z := Var("x", TypeA), Var("y", TypeA), Var("z", TypeA)
	P := Var("P", MakeFun(TypeA, TypeA, TypeA, TypeBool))
	C := Var("C", TypeBool).Core()
	// x is free in the goal as well, so the strip renames its binder.
	held := Var("K", MakeFun(TypeA, TypeBool)).Apply(x).Core()
	pack := Exists(x)(Exists(y)(Exists(z)(P.Apply(x, y, z)))).Core()
	g := testProp(C, pack, held)
	at := hypIndexOf(g, pack)
	instance := func(sg *SubGoals) Term {
		t.Helper()
		require.NotNil(t, sg)
		require.Equal(t, 1, sg.Size())
		child := sg.ChildGoal(0)
		require.Equal(t, g.NumHyps(), child.NumHyps(), "one hypothesis replaced by its instance")
		for h := range child.HypIter() {
			if !h.AlphaEquals(held) {
				return h
			}
		}
		t.Fatalf("no instance in %s", prop.PrintProp(child))
		return nil
	}

	whole := StripQuantAtTactic(g, at)
	all := ExistsWitnessesAt(g, at, 0, nil)
	require.Len(t, all, 3)
	opened := instance(whole)
	assert.True(t, ext.MatchesEXISTS(opened).IsZero(), "the whole prefix is open: %s", ext.PrintTerm(opened))
	assertSubGoals(t, whole, g)

	// Two of three: x and y are fixed as the whole strip fixes them, and z
	// stays bound.
	two := StripQuantAtTacticUnder(g, at, 2, nil)
	rest := instance(two)
	assert.Equal(t, all[:2], ExistsWitnessesAt(g, at, 2, nil), "a part's witnesses are the whole's")
	left := ext.MatchesEXISTS(rest)
	require.False(t, left.IsZero(), "z stays bound: %s", ext.PrintTerm(rest))
	assert.True(t, ext.MatchesEXISTS(left.Body()).IsZero(), "and z alone")
	for _, w := range all[:2] {
		assert.True(t, rest.HasFree(w), "%s is free in the instance", w.Name())
	}
	assertSubGoals(t, two, g)

	// The rest opened next ends on the instance the whole strip gives.
	child := two.ChildGoal(0)
	last := StripQuantAtTacticUnder(child, hypIndexOf(child, rest), 1, nil)
	require.NotNil(t, last)
	assert.True(t, last.ChildGoal(0).AnyHyp(opened.Equals),
		"in parts: %s\nat once: %s", prop.PrintProp(last.ChildGoal(0)), ext.PrintTerm(opened))
	assertSubGoals(t, last, child)

	// A count of the whole prefix is the whole strip, and one past it, a
	// negative one and a hypothesis that is no ∃ decline.
	three := StripQuantAtTacticUnder(g, at, 3, nil)
	assert.True(t, instance(three).Equals(opened))
	assert.Nil(t, StripQuantAtTacticUnder(g, at, 4, nil), "the prefix has three binders")
	assert.Nil(t, ExistsWitnessesAt(g, at, 4, nil))
	assert.Nil(t, StripQuantAtTacticUnder(g, at, -1, nil))
	assert.Nil(t, StripQuantAtTacticUnder(g, hypIndexOf(g, held), 1, nil))
}
