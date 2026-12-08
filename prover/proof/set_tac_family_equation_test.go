// set_tac_family_equation_test.go — at a family of sets, the membership
// driver reads the equation between sets a membership rule introduces
// pointwise, as it reads one the goal states.
//
// Phase 0 unfolds a head whose occurrence has a bool result and only set
// arguments. At a family the element is itself a set, so set_member and
// insert pass that test there, and insert's `y = a` reaches the refuter
// as `∀e. y(e) ⇔ a(e)`. Closes at a family that must prove such an
// equation, or match it against one a hypothesis states, stand on that
// reading (the driver's header). At a ground element the equation is not
// one between functions and reaches the refuter as written.

package proof

import (
	"testing"

	"github.com/euc-ai/xugo/core"
	"github.com/euc-ai/xugo/ext"
	"github.com/euc-ai/xugo/ext/prop"
	"github.com/euc-ai/xugo/prover/tactic"
	"github.com/stretchr/testify/require"
)

// hasEquationAt reports whether t holds an equation between two terms of
// type ty.
func hasEquationAt(t core.Term, ty core.HolType) bool {
	for st := range ext.SubTerms(t) {
		if l, _, ok := ext.MatchesEQ(st); ok && l.Type().Equals(ty) {
			return true
		}
	}
	return false
}

// insertMembership is y ∈ insert(a, s) at element type elem, s a set of
// elem, with its three variables.
func insertMembership(m miniSetTheory, elem core.HolType) (goal Prop, y, a, s *ext.TermWrapper) {
	y = ext.Var("y", elem)
	a = ext.Var("a", elem)
	s = ext.Var("s", core.MakeFun(elem, core.TypeBool()))
	concl := m.at(m.in, elem).Apply(y, m.at(m.insert, elem).Apply(a, s))
	return prop.MakeProp(concl.Core()), y, a, s
}

// expandedConclusion runs the membership driver on goal and returns its
// one residual's conclusion.
func expandedConclusion(t *testing.T, goal Prop) core.Term {
	t.Helper()
	sub := tactic.MembershipSetTacExpand(t.Context(), goal, DefaultSetTacConsts())
	require.NotNil(t, sub, "the driver rewrites the membership")
	require.Equal(t, 1, sub.Size())
	return sub.ChildGoal(0).Conclusion()
}

// At the ground element type the equation y = a reaches the refuter as
// written: it is not an equation between functions.
func TestSetTacMembership_InsertKeepsPointEquation(t *testing.T) {
	m := makeMiniSetTheory()
	goal, y, a, s := insertMembership(m, m.elemT)
	residual := expandedConclusion(t, goal)
	want := y.Eq(a).Or(s.Apply(y))
	require.True(t, residual.AlphaEquals(want.Core()), "got %s", ext.PrintTerm(residual))
}

// At a family of sets the equation y = a between sets reaches the
// refuter pointwise.
func TestSetTacMembership_FamilyReadsInsertEquationPointwise(t *testing.T) {
	m := makeMiniSetTheory()
	goal, y, a, s := insertMembership(m, m.setT)
	residual := expandedConclusion(t, goal)
	e := ext.Var("e", m.elemT)
	want := ext.ForAll(e)(y.Apply(e).Eq(a.Apply(e))).Or(s.Apply(y))
	require.True(t, residual.AlphaEquals(want.Core()), "got %s", ext.PrintTerm(residual))
	require.False(t, hasEquationAt(residual, m.setT), "no equation between sets survives: %s", ext.PrintTerm(residual))
}

// builderTheory is the mini set theory with the set-builder's two
// constants, as sets/set_basic defines them.
type builderTheory struct {
	miniSetTheory
	comprehension, spec core.ConstTerm
}

func makeBuilderTheory() builderTheory {
	p := ext.Var("p", core.MakeFun(core.TypeA(), core.TypeBool()))
	v := ext.Var("v", core.TypeA())
	q := ext.Var("q", core.TypeBool())
	t := ext.Var("t", core.TypeA())
	return builderTheory{
		miniSetTheory: makeMiniSetTheory(),
		comprehension: core.NewConstDef(p.To(p).Core(), "set_comprehension"),
		spec:          core.NewConstDef(v.To(q.To(t.To(q.And(v.Eq(t))))).Core(), "comprehension_spec"),
	}
}

// insertFamilies builds, for a set y, a set a and families F(r) indexed
// by r under a condition P(r), the two spellings of one membership: y in
// the union of the families insert(a, F(r)), `y ∈ ⋃{insert(a, F(r)) | r |
// P(r)}`, and y in one of them stated outright, `∃r. P(r) ∧ y ∈ insert(a,
// F(r))`.
func insertFamilies(m builderTheory) (viaUnion, outright Prop) {
	y := ext.Var("y", m.setT)
	a := ext.Var("a", m.setT)
	r := ext.Var("r", m.elemT)
	F := ext.Var("F", core.MakeFun(m.elemT, m.famT))
	P := ext.Var("P", core.MakeFun(m.elemT, core.TypeBool()))
	g := ext.Var("g", m.famT)

	family := m.at(m.insert, m.setT).Apply(a, F.Apply(r))
	builder := m.at(m.comprehension, m.famT).Apply(
		g.To(ext.Exists(r)(m.at(m.spec, m.famT).Apply(g, P.Apply(r), family))))
	in := m.at(m.in, m.setT)
	viaUnion = prop.MakeProp(in.Apply(y, m.at(m.unions, m.setT).Apply(builder)).Core())
	outright = prop.MakeProp(ext.Exists(r)(P.Apply(r).And(in.Apply(y, family))).Core())
	return viaUnion, outright
}

// A membership in a union of families a set-builder ranges over is read
// as the membership in one of the families stated outright: the builder's
// witness is substituted through while the memberships at a family are
// being read, so the equation between sets insert's rule introduces
// reaches the refuter pointwise in both spellings.
func TestSetTacMembership_UnionOfBuiltFamiliesReadsAsItsMember(t *testing.T) {
	m := makeBuilderTheory()
	viaUnion, outright := insertFamilies(m)
	stated := expandedConclusion(t, outright)
	require.False(t, hasEquationAt(stated, m.setT), "the membership stated outright is read pointwise: %s", ext.PrintTerm(stated))
	through := expandedConclusion(t, viaUnion)
	require.True(t, through.AlphaEquals(stated),
		"the union of the built families reads\n  %s\nand its member stated outright\n  %s",
		ext.PrintTerm(through), ext.PrintTerm(stated))
}
