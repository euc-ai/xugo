// condition_membership_beside_test.go — the conditioning stage's
// membership reading for the refuter keeps a row that is a membership,
// or the negation of one, beside its reading where its set-builder also
// stands in the leaf as a term (step_condition.go, keepMemberships;
// tactic.MembershipReadBesideTactic). The refuter unfolds no definition,
// so `m ∈ B` is the one statement it has that ties m to the set-builder
// B; with `B = T` in the leaf the step to `m ∈ T` is one congruence, and
// with the membership read in place the condition it left said nothing
// of T. The same on the goal's side: the conclusion is read and its
// negation stays. A membership inside a compound row is read in place.
package proof

import (
	"testing"

	"github.com/stretchr/testify/require"

	"github.com/euc-ai/xugo/core"
	"github.com/euc-ai/xugo/ext"
	"github.com/euc-ai/xugo/ext/dsl"
	"github.com/euc-ai/xugo/ext/prop"
	"github.com/euc-ai/xugo/prover/tactic"
)

// besideLeaf is the leaf of text, parsed in the scope of the ⇔ tests
// (sets O, Q, W of numbers, numbers x and y, the record zz_mk_s), after
// strips implications are assumed.
func besideLeaf(t *testing.T, text string, strips int) *GoalStackNode {
	t.Helper()
	res := dsl.ParsePropTextInScope(text, iffNoSplitScope())
	require.Empty(t, res.Errors, "%s: %v", text, res.Errors)
	sec := NewScript(makeStepTestEnv()).Section(res.Prop)
	for range strips {
		sec.Do(StripImp())
	}
	leaves := sec.UnsolvedLeaves()
	require.Len(t, leaves, 1)
	return leaves[0]
}

// besideTerm parses a statement of the same scope.
func besideTerm(t *testing.T, text string) core.Term {
	t.Helper()
	res := dsl.ParsePropTextInScope(text, iffNoSplitScope())
	require.Empty(t, res.Errors, "%s: %v", text, res.Errors)
	return res.Prop.Conclusion()
}

func holds(goal Prop, t core.Term) bool { return goal.AnyHyp(t.AlphaEquals) }

func TestMembershipReadBeside_AHypothesisStaysBesideItsReading(t *testing.T) {
	leaf := besideLeaf(t, "{s:num | O(s)} = W ⇒ x ∈ {s:num | O(s)} ⇒ Q(x)", 2)
	membership, condition := besideTerm(t, "x ∈ {s:num | O(s)}"), besideTerm(t, "O(x)")

	// Read in place, as the rung and the arithmetic closer take it.
	plain := tactic.MembershipReadTactic(leaf.Goal)
	require.NotNil(t, plain)
	require.True(t, holds(plain.ChildGoal(0), condition))
	require.False(t, holds(plain.ChildGoal(0), membership))

	require.True(t, leaf.runStep(_MembershipRead{beside: true}))
	child := leaf.Children()[0]
	require.True(t, holds(child.Goal, membership), "the membership is kept: %s", prop.PrintProp(child.Goal))
	require.True(t, holds(child.Goal, condition), "its reading joins it: %s", prop.PrintProp(child.Goal))
	require.Equal(t, leaf.Goal.NumHyps()+1, child.Goal.NumHyps())
	require.False(t, child.runStep(_MembershipRead{beside: true}), "the leaf holds every row the reading gives it")
}

func TestMembershipReadBeside_ALeafWithNoSuchRowIsReadInPlace(t *testing.T) {
	for _, c := range []struct{ why, text string }{
		{"the set-builder stands nowhere else", "W = Q ⇒ x ∈ {s:num | O(s)} ⇒ Q(x)"},
		{"another set-builder stands in the leaf", "{s:num | Q(s)} = W ⇒ x ∈ {s:num | O(s)} ⇒ Q(x)"},
		{"the set-builder stands only under a membership", "y ∈ {s:num | O(s)} ⇒ x ∈ {s:num | O(s)} ⇒ Q(x)"},
		{"the membership under an implication", "{s:num | O(s)} = W ⇒ (Q(y) ⇒ x ∈ {s:num | O(s)}) ⇒ Q(x)"},
		{"the membership under a quantifier", "{s:num | O(s)} = W ⇒ (∀y:num. Q(y) ⇒ y ∈ {s:num | O(s)}) ⇒ Q(x)"},
	} {
		leaf := besideLeaf(t, c.text, 2)
		plain := tactic.MembershipReadTactic(leaf.Goal)
		require.NotNil(t, plain, c.why)
		beside := tactic.MembershipReadBesideTactic(leaf.Goal)
		require.NotNil(t, beside, c.why)
		require.True(t, beside.ChildGoal(0).AlphaEquals(plain.ChildGoal(0)), "%s:\n  beside: %s\n  plain:  %s",
			c.why, prop.PrintProp(beside.ChildGoal(0)), prop.PrintProp(plain.ChildGoal(0)))
	}
}

func TestMembershipReadBeside_TheConclusionStaysNegatedBesideItsReading(t *testing.T) {
	leaf := besideLeaf(t, "W = {s:num | O(s)} ⇒ x ∈ {s:num | O(s)}", 1)
	membership, condition := besideTerm(t, "x ∈ {s:num | O(s)}"), besideTerm(t, "O(x)")

	require.True(t, leaf.runStep(_MembershipRead{beside: true}))
	child := leaf.Children()[0]
	require.True(t, child.Goal.Conclusion().AlphaEquals(condition), "the conclusion is read: %s", prop.PrintProp(child.Goal))
	require.True(t, holds(child.Goal, ext.Not(membership).Core()),
		"the conclusion's negation, as written, joins the hypotheses: %s", prop.PrintProp(child.Goal))
	require.False(t, child.runStep(_MembershipRead{beside: true}),
		"the negation's reading is the row the conclusion already is")
}

func TestMembershipReadBeside_ANegatedMembershipIsARowToo(t *testing.T) {
	leaf := besideLeaf(t, "W = {s:num | O(s)} ⇒ ¬(x ∈ {s:num | O(s)})", 1)
	membership, condition := besideTerm(t, "x ∈ {s:num | O(s)}"), besideTerm(t, "O(x)")

	require.True(t, leaf.runStep(_MembershipRead{beside: true}))
	child := leaf.Children()[0]
	require.True(t, child.Goal.Conclusion().AlphaEquals(ext.Not(condition).Core()), "the conclusion is read: %s", prop.PrintProp(child.Goal))
	require.True(t, holds(child.Goal, membership), "the membership the goal denies joins the hypotheses: %s", prop.PrintProp(child.Goal))
	require.False(t, child.runStep(_MembershipRead{beside: true}))

	leaf = besideLeaf(t, "{s:num | O(s)} = W ⇒ ¬(x ∈ {s:num | O(s)}) ⇒ Q(x)", 2)
	require.True(t, leaf.runStep(_MembershipRead{beside: true}))
	child = leaf.Children()[0]
	require.True(t, holds(child.Goal, ext.Not(membership).Core()), "the negated membership is kept: %s", prop.PrintProp(child.Goal))
	require.True(t, holds(child.Goal, ext.Not(condition).Core()), "its reading joins it: %s", prop.PrintProp(child.Goal))
}

// The row kept names the set as the read leaf holds it: a set-builder
// whose condition spells a membership of its own is kept with that
// membership read, which is how the equation beside it stands.
func TestMembershipReadBeside_TheRowIsStatedAtTheSetAsTheLeafHoldsIt(t *testing.T) {
	leaf := besideLeaf(t, "{s:num | s ∈ {q:num | O(q)}} = W ⇒ x ∈ {s:num | s ∈ {q:num | O(q)}} ⇒ Q(x)", 2)
	require.True(t, leaf.runStep(_MembershipRead{beside: true}))
	child := leaf.Children()[0]
	require.True(t, holds(child.Goal, besideTerm(t, "{s:num | O(s)} = W")), "the equation read: %s", prop.PrintProp(child.Goal))
	require.True(t, holds(child.Goal, besideTerm(t, "x ∈ {s:num | O(s)}")), "the membership at the read set: %s", prop.PrintProp(child.Goal))
	require.True(t, holds(child.Goal, besideTerm(t, "O(x)")), "its reading: %s", prop.PrintProp(child.Goal))
	require.False(t, holds(child.Goal, besideTerm(t, "x ∈ {s:num | s ∈ {q:num | O(q)}}")), "not as written: %s", prop.PrintProp(child.Goal))
	require.False(t, child.runStep(_MembershipRead{beside: true}))
}

// besideSection opens a section on text in the same scope, with the
// record equation of zz_s_set citable by name and installed as the
// record reading's.
func besideSection(t *testing.T, text string) (*Script, *GoalStackNode) {
	t.Helper()
	scope := iffNoSplitScope()
	res := dsl.ParsePropTextInScope(text, scope)
	require.Empty(t, res.Errors, "%s: %v", text, res.Errors)
	ctx := NewScript(makeStepTestEnv())
	for name, ty := range scope.Vars {
		ctx.ParseScope.Vars[name] = ty
	}
	if ctx.ParseScope.ConstMetas == nil {
		ctx.ParseScope.ConstMetas = map[string]core.ConstTermMeta{}
	}
	for name, meta := range iffNoSplitVocabulary() {
		ctx.ParseScope.ConstMetas[name] = meta
	}
	eq := dsl.ParsePropTextInScope("∀S:(num → bool). ∀n:num. zz_s_set(zz_mk_s(S, n)) = S", scope)
	require.Empty(t, eq.Errors, "%v", eq.Errors)
	equation := core.TestThm(eq.Prop.Conclusion())
	serveThm(ctx, "zz_s_set_mk", equation)
	tactic.InstallRecordNormal([]tactic.RecordEquation{{
		Head: "zz_s_set", Constructor: "zz_mk_s", Entry: "zz_s_set_mk", Statement: eq.Prop,
	}}, nil, func(string) *prop.PropWrapper { return prop.WrapProp(equation) })
	t.Cleanup(func() { tactic.InstallRecordNormal(nil, nil, nil) })
	return ctx, ctx.Section(res.Prop)
}

// The membership is spelled at a packed value's part, so the facts do
// not meet as written and the close is the conditioned leaf's: the
// record reading brings the membership to the set-builder the equation
// names, and the membership reading keeps it there.
func TestConditionMembership_AMembershipBesideTheEquationNamingItsSet(t *testing.T) {
	for _, c := range []struct{ why, text string }{
		{"the membership a hypothesis",
			"{s:num | O(s)} = W ⇒ x ∈ zz_s_set(zz_mk_s({s:num | O(s)}, y)) ⇒ x ∈ W"},
		{"the membership the goal",
			"W = {s:num | O(s)} ⇒ x ∈ W ⇒ x ∈ zz_s_set(zz_mk_s({s:num | O(s)}, y))"},
	} {
		t.Run(c.why, func(t *testing.T) {
			ctx, sec := besideSection(t, c.text)
			ok := provesInHand(t, func() *GoalStackNode {
				Derive(func(a *Argument) {
					equation := a.Assume()
					membership := a.Assume()
					a.Show("the membership carried across the equation", By(equation, membership))
				}).applyAction(ctx, sec)
				return sec
			})
			require.True(t, ok != nil && sec.Proved())
		})
	}
}
