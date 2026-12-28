package engine

import (
	"context"
	"testing"

	"github.com/stretchr/testify/require"
)

// TestByArith_EquationAtACofactorInSight: over ℝ and ℤ an equation premise
// of any shape — it need define no variable and hold no product — is read
// at the cofactor a monomial in sight gives one of its own (omega
// equationMultiples, in the products pass). A goal that is the equation
// times such a cofactor, or a combination of several, closes with no
// coefficient on the premise: the cofactor a variable, a cast, a sum, each
// of two equations at its own, an equation denied, a comparison through
// the equation, and two equations that meet at a monomial neither the
// premises nor the goal spell.
func TestByArith_EquationAtACofactorInSight(t *testing.T) {
	if testing.Short() {
		t.Skip("needs the corpus and the production bundles")
	}
	one := []string{"strip_quant", "strip_imp"}
	two := []string{"strip_quant", "strip_imp", "strip_imp"}
	runByArithRowsIn(t, byArithEngine(t), constSyntax(), []byArithRow{
		{"ℝ, a sum against a sum", "∀p r u v q:real. p + r = u + v ⇒ (p + r) * q = (u + v) * q", one, []int{0}},
		{"ℤ, a sum against a sum", "∀p r u v q:int. p + r = u + v ⇒ (p + r) * q = (u + v) * q", one, []int{0}},
		{"ℝ, a negated side", "∀p q u r:real. -r = p + q ⇒ p * u + q * u = -r * u", one, []int{0}},
		{"ℝ, the cofactor a cast",
			"∀q:num. ∀p r u v:real. p + r = u + v ⇒ (p + r) * &q = (u + v) * &q", one, []int{0}},
		{"ℤ, the cofactor a cast",
			"∀q:num. ∀p r u v:int. p + r = u + v ⇒ (p + r) * int_of_num(q) = (u + v) * int_of_num(q)", one, []int{0}},
		{"ℤ, the cofactor a sum",
			"∀p r u v w:int. p + r = u + v ⇒ (p + r) * (w + int_of_num(2)) = (u + v) * (w + int_of_num(2))", one, []int{0}},
		{"ℤ, an equation with no variable side", "∀u A:int. u * &2 = &0 ⇒ u * A = &0", one, []int{0}},
		{"ℤ, the denial of one", "∀g u:int. ¬(g * u = &0) ⇒ ¬(u * &2 = &0)", one, []int{0}},
		{"ℝ, two equations, each at its own cofactor",
			"∀p q u v b c e:real. p + q = b * c ⇒ u + v = c * e ⇒ (p + q) * e = b * (u + v)", two, []int{0, 1}},
		{"ℝ, a comparison through the equation",
			"∀a b c e:real. a + b = c ⇒ c * e ≤ &1 ⇒ a * e + b * e ≤ &1", two, []int{0, 1}},
		{"ℝ, two equations that meet at a monomial out of sight",
			"∀p q a b c d k:real. p + q = a + b ⇒ a + b = c + d ⇒ (p + q) * k = (c + d) * k", two, []int{0, 1}},
	})
}

// TestByArith_EquationAtACofactorOutOfSight: the reading is one round at
// the monomials the premises and the goal spell. Of three equations in
// relay the middle one, times the cofactor, holds no such monomial — its
// sums meet the first's and the last's only at what those bring — so it is
// not read there and the close wants its coefficient (Scaled): with the
// middle equation scaled, the other two are read at the monomials it now
// spells.
func TestByArith_EquationAtACofactorOutOfSight(t *testing.T) {
	if testing.Short() {
		t.Skip("needs the corpus and the production bundles")
	}
	e := byArithEngine(t)
	ctx := context.Background()
	idx := func(i int) *int { return &i }
	for _, carrier := range []string{"real", "int"} {
		t.Run(carrier, func(t *testing.T) {
			stmt := "∀p q a b u v c d k:" + carrier + ". p + q = a + b ⇒ a + b = u + v ⇒ u + v = c + d ⇒ (p + q) * k = (c + d) * k"
			strips := []string{"strip_quant", "strip_imp", "strip_imp", "strip_imp"}
			sid, gid := scaledGoal(t, e, stmt, strips...)
			bare, err := e.ApplyStep(ctx, sid, &ApplyStepRequest{GoalID: gid,
				Tactic: TacticReq{Type: "by", Arith: true, ByHyps: []ByHypSpec{{HypIndex: idx(0)}, {HypIndex: idx(1)}, {HypIndex: idx(2)}}}})
			require.True(t, err != nil || bare.Effect != "close", "closed with the middle equation unscaled")
			sid, gid = scaledGoal(t, e, stmt, strips...)
			res, err := e.ApplyStep(ctx, sid, &ApplyStepRequest{GoalID: gid,
				Tactic: TacticReq{Type: "by", Arith: true, ByHyps: []ByHypSpec{
					{HypIndex: idx(0)}, {HypIndex: idx(1), Coefficient: "k"}, {HypIndex: idx(2)}}}})
			require.NoError(t, err)
			require.Equal(t, "close", res.Effect, "the middle equation scaled did not close: %+v", res.Diagnostics)
		})
	}
}

// TestByArith_EquationAtASquareOverADifference: a square over a difference
// is one unknown of the linear reader beside its expansion, and an
// equation is read at the cofactors the expansion's monomials give it: the
// square is zero exactly where the two terms are equal, as a goal by
// itself and under a premise the step cites, the terms variables or
// applications.
func TestByArith_EquationAtASquareOverADifference(t *testing.T) {
	if testing.Short() {
		t.Skip("needs the corpus and the production bundles")
	}
	bare := []string{"strip_quant"}
	one := []string{"strip_quant", "strip_imp"}
	runByArithRowsIn(t, byArithEngine(t), constSyntax(), []byArithRow{
		{"ℝ, the zero of a square", "∀f h:real. (f - h) * (f - h) = &0 ⇔ f = h", bare, nil},
		{"ℤ, the zero of a square", "∀f h:int. (f - h) * (f - h) = &0 ⇔ f = h", bare, nil},
		{"ℤ, at an application under a membership",
			"∀f:num→int. ∀s:num. ∀h:int. ∀S:num→bool. s ∈ S ⇒ ((f(s) - h) * (f(s) - h) = &0 ⇔ f(s) = h)", one, []int{0}},
		{"ℝ, a square that is not zero", "∀f h:real. ¬((f - h) * (f - h) = &0) ⇒ ¬(f = h)", one, []int{0}},
	})
}
