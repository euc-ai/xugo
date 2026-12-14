// condition_held_conjunct_test.go — a By leaf whose goal is a
// conjunction, one conjunct of it a premise as the premise is stated.
// The stage installs a premise that is a conjunction as its conjuncts,
// the ∀-prefix distributed, and strips a conjunct of the goal to its
// atoms: done in that order the conjunct is no premise to an α-match
// any more, and what the strips leave of it is a leaf the rung may not
// read back out of the pieces. The conjunct is closed by assumption
// before either split, and a conjunct the context does not hold is left
// the sequent the stage's own order leaves it.
package proof

import (
	"testing"

	"github.com/stretchr/testify/require"

	"github.com/euc-ai/xugo/ext/prop"
)

const (
	// heldLaw is a premise the stage splits: a conjunction under a ∀,
	// its second conjunct a guarded conjunction of guarded facts;
	// heldLawFirst and heldLawSecond are its two conjuncts.
	heldLawFirst  = "fin(s)"
	heldLawSecond = "∀u:(num → num). R(u, s) ⇒ ∀q:num. (P(q) ⇒ K(u, q)) ∧ (fin(g(q)) ⇒ K(h, q))"
	heldLaw       = "∀s:set(num). " + heldLawFirst + " ∧ (" + heldLawSecond + ")"
	// heldWide is a premise the stage leaves whole, and heldPoint an
	// instance of it the context does not hold.
	heldWide  = "∀q:num. K(h, q)"
	heldPoint = "K(h, 0)"
)

// stepsUnder lists the ministeps of the tree under n, a node before
// its children.
func stepsUnder(n *GoalStackNode) []_Step {
	if n.miniStep == nil {
		return nil
	}
	steps := []_Step{n.miniStep}
	for _, child := range n.Children() {
		steps = append(steps, stepsUnder(child)...)
	}
	return steps
}

// requireNoStripNorPremiseSplit holds a tree to the steps of a goal
// closed conjunct by conjunct as the context held it.
func requireNoStripNorPremiseSplit(t *testing.T, n *GoalStackNode) {
	t.Helper()
	for _, step := range stepsUnder(n) {
		switch step.(type) {
		case _StripQuant1, _StripImp, _SplitHypConj:
			t.Fatalf("the stage ran %v on a conjunct its context held", step)
		}
	}
}

func heldConjunctStage(t *testing.T) *conditioner {
	t.Helper()
	return &conditioner{env: makeStepTestEnv(), ctx: t.Context(), s4: &byS4State{}}
}

var heldConjunctOpts = conditionOpts{applyClose: true, splitConj: true}

// Every conjunct is a premise as stated: one round closes the goal,
// and no premise is split and no conjunct stripped on the way.
func TestConditionLeaf_ConjunctsThePremisesStateCloseBeforeTheSplits(t *testing.T) {
	for name, goal := range map[string]string{
		"the split premise first": "(" + heldLaw + ") ∧ " + heldWide,
		"the split premise last":  "(" + heldWide + ") ∧ (" + heldLaw + ")",
		"between two others":      "((" + heldWide + ") ∧ (" + heldLaw + ")) ∧ " + heldPoint,
	} {
		t.Run(name, func(t *testing.T) {
			root := CreateGoalStack(prop.MakeProp(parseMotiveRedex(t, goal),
				parseMotiveRedex(t, heldLaw), parseMotiveRedex(t, heldWide), parseMotiveRedex(t, heldPoint)))
			cond := heldConjunctStage(t)
			cond.conditionLeaf(root, heldConjunctOpts)
			require.True(t, root.Proved(), "left open:\n%s", openLeaves(root))
			require.True(t, cond.closed)
			requireNoStripNorPremiseSplit(t, root)
		})
	}
}

// The first conjunct is a premise as stated and the second is not held:
// the round closes the first and ends, and the second is the leaf the
// stage's own order leaves it — the premises split, the goal unstripped
// — which the next round closes on the rung.
func TestConditionLeaf_HeldFirstConjunctLeavesTheRestItsOwnRound(t *testing.T) {
	root := CreateGoalStack(prop.MakeProp(parseMotiveRedex(t, "("+heldLaw+") ∧ "+heldPoint),
		parseMotiveRedex(t, heldLaw), parseMotiveRedex(t, heldWide)))
	cond := heldConjunctStage(t)
	cond.conditionLeaf(root, heldConjunctOpts)
	require.True(t, cond.closed, "the round closed the conjunct the context held")
	left := byWorkingLeaves(root, nil)
	require.Len(t, left, 1, "open:\n%s", openLeaves(root))
	ownOrder := prop.MakeProp(parseMotiveRedex(t, heldPoint),
		parseMotiveRedex(t, "∀s:set(num). "+heldLawFirst),
		parseMotiveRedex(t, "∀s:set(num). "+heldLawSecond),
		parseMotiveRedex(t, heldWide))
	require.Equal(t, ownOrder.AlphaKey(), left[0].Goal.AlphaKey(),
		"the conjunct left open has its premises split and is not stripped:\n%s", prop.PrintProp(left[0].Goal))

	cond.conditionLeaf(root, heldConjunctOpts)
	require.True(t, root.Proved(), "left open:\n%s", openLeaves(root))
}

// A later conjunct is a premise as stated and the first is not held:
// the later one is closed by assumption, and the round goes on with the
// first, which the rung closes.
func TestConditionLeaf_HeldLaterConjunctClosesInTheFirstsRound(t *testing.T) {
	root := CreateGoalStack(prop.MakeProp(parseMotiveRedex(t, heldPoint+" ∧ ("+heldLaw+")"),
		parseMotiveRedex(t, heldLaw), parseMotiveRedex(t, heldWide)))
	cond := heldConjunctStage(t)
	cond.conditionLeaf(root, heldConjunctOpts)
	require.True(t, root.Proved(), "left open:\n%s", openLeaves(root))
	conjuncts := root.Children()
	require.Len(t, conjuncts, 2, "the goal is split before a premise is")
	require.IsType(t, _Assumption{}, conjuncts[1].miniStep, "the conjunct the premise states closes by assumption")
}

// The context holds no conjunct: the stage runs in its own order, the
// premises split before the goal, and closes each conjunct on the rung.
func TestConditionLeaf_NoHeldConjunctKeepsTheStagesOrder(t *testing.T) {
	root := CreateGoalStack(prop.MakeProp(parseMotiveRedex(t, "fin(g(0)) ∧ "+heldPoint),
		parseMotiveRedex(t, heldLaw), parseMotiveRedex(t, heldWide)))
	cond := heldConjunctStage(t)
	cond.conditionLeaf(root, heldConjunctOpts)
	require.IsType(t, _SplitHypConj{}, root.miniStep, "a premise is split before the goal")
	for range 2 {
		if root.Proved() {
			break
		}
		cond.conditionLeaf(root, heldConjunctOpts)
	}
	require.True(t, root.Proved(), "left open:\n%s", openLeaves(root))
}

// A conjunct held only once a premise is split is closed by assumption
// too: the context is asked before each split.
func TestConditionLeaf_ConjunctHeldAfterAPremiseSplitCloses(t *testing.T) {
	piece := "∀s:set(num). " + heldLawFirst
	root := CreateGoalStack(prop.MakeProp(parseMotiveRedex(t, "("+piece+") ∧ "+heldWide),
		parseMotiveRedex(t, heldLaw), parseMotiveRedex(t, heldWide)))
	cond := heldConjunctStage(t)
	cond.conditionLeaf(root, heldConjunctOpts)
	require.True(t, root.Proved(), "left open:\n%s", openLeaves(root))
	for _, step := range stepsUnder(root) {
		_, stripped := step.(_StripQuant1)
		require.False(t, stripped, "a conjunct the split context holds is not stripped")
	}
}
