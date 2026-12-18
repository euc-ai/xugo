package engine

import (
	"strings"
	"testing"

	"github.com/stretchr/testify/require"
)

// TestByArith_ApplicationDefinition: a premise equation that gives an
// application no ring reads as a term of the ring defines the application,
// as an equation with a variable side defines the variable (omega
// variable_subst.go, "The application-sided rule"). A goal that spells the
// definition multiplied out by a cofactor closes with no coefficient on the
// premise and no rewrite before the close: a map's additive law at a point,
// the equation written either way round, two laws in one product, a law
// whose definition names another law's application, and a comparison read
// through the definition. At ℕ, ℤ, ℝ and ℂ, and at a field on a carrier
// set, where the application left of the equation is another field's sum.
func TestByArith_ApplicationDefinition(t *testing.T) {
	if testing.Short() {
		t.Skip("needs the corpus and the production bundles")
	}
	one := []string{"strip_quant", "strip_imp"}
	fld := []string{"strip_quant", "strip_imp", "strip_quant", "strip_imp"}
	field := "∀F:field_ops(A). field_on(F) ⇒ "
	runByArithRowsIn(t, byArithEngine(t), constSyntax(), []byArithRow{
		{"ℕ", "∀f:num→num. ∀p q u r:num. f(r) = f(p) + f(q) ⇒ f(p) * u + f(q) * u = f(r) * u", one, []int{0}},
		{"ℤ", "∀f:int→int. ∀p q u r:int. f(r) = f(p) + f(q) ⇒ f(p) * u + f(q) * u = f(r) * u", one, []int{0}},
		{"ℝ", "∀f:real→real. ∀p q u r:real. f(r) = f(p) + f(q) ⇒ f(p) * u + f(q) * u = f(r) * u", one, []int{0}},
		{"ℝ, the equation the other way round",
			"∀f:real→real. ∀p q u r:real. f(p) + f(q) = f(r) ⇒ f(p) * u + f(q) * u = f(r) * u", one, []int{0}},
		{"ℝ, a map's law at a point", "∀f:real→real. ∀p q u:real. f(p + q) = f(p) + f(q) ⇒ f(p) * u + f(q) * u = f(p + q) * u", one, []int{0}},
		{"ℝ, two laws in one product",
			"∀f:real→real. ∀p q a b:real. f(p + q) = f(p) + f(q) ∧ f(a + b) = f(a) + f(b) ⇒ " +
				"f(p + q) * f(a + b) = f(p) * f(a) + f(p) * f(b) + f(q) * f(a) + f(q) * f(b)", one, []int{0}},
		{"ℝ, a definition that names another's application",
			"∀f:real→real. ∀a b c u:real. f(a + b + c) = f(a + b) + f(c) ∧ f(a + b) = f(a) + f(b) ⇒ " +
				"f(a + b + c) * u = f(a) * u + f(b) * u + f(c) * u", one, []int{0}},
		{"ℝ, a comparison read through the definition",
			"∀f:real→real. ∀p q u r:real. f(r) = f(p) + f(q) ∧ &0 ≤ f(p) * u ∧ &0 ≤ f(q) * u ⇒ &0 ≤ f(r) * u", one, []int{0}},
		{"ℂ", "∀h:complex→complex. ∀p q u:complex. h(p + q) = h(p) + h(q) ⇒ h(p) * u + h(q) * u = h(p + q) * u", one, []int{0}},
		{"a field on a carrier set",
			field + "∀h:A→A. ∀p q u r:A. h(p) ∈ F.carrier ∧ h(q) ∈ F.carrier ∧ u ∈ F.carrier ∧ h(r) ∈ F.carrier ∧ " +
				"h(r) = F.add(h(p), h(q)) ⇒ F.add(F.mul(h(p), u), F.mul(h(q), u)) = F.mul(h(r), u)",
			fld, []int{0, 1}},
		{"a field on a carrier set, the application at another field's sum",
			field + "∀M:field_ops(A). ∀h:A→A. ∀p q u:A. h(p) ∈ F.carrier ∧ h(q) ∈ F.carrier ∧ u ∈ F.carrier ∧ " +
				"h(M.add(p, q)) = F.add(h(p), h(q)) ⇒ F.add(F.mul(h(p), u), F.mul(h(q), u)) = F.mul(h(M.add(p, q)), u)",
			fld, []int{0, 1}},
	})
}

// TestByArith_ApplicationDefinitionDeclines: the definition is read and
// nothing more. A goal with the wrong cofactor on one summand fails as a
// leaf the closer did not close, and so does an equation neither side of
// which is an application or a variable, which wants its coefficient
// (Scaled): no side of `-r = p + q` is defined by it.
func TestByArith_ApplicationDefinitionDeclines(t *testing.T) {
	if testing.Short() {
		t.Skip("needs the corpus and the production bundles")
	}
	idx := func(i int) *int { return &i }
	e := byArithEngine(t)
	for _, row := range []struct{ stmt, why string }{
		{"∀f:real→real. ∀p q u v r:real. f(r) = f(p) + f(q) ⇒ f(p) * u + f(q) * v = f(r) * u", "false at u ≠ v, f(q) ≠ 0"},
		{"∀p q u r:real. -r = p + q ⇒ p * u + q * u = -r * u", "an equation of no application, read with a coefficient"},
	} {
		res := byArithOutcomeIn(t, e, constSyntax(), row.stmt, []string{"strip_quant", "strip_imp"}, []ByHypSpec{{HypIndex: idx(0)}})
		require.False(t, res.Success, "%s closed, and it is %s", row.stmt, row.why)
		require.NotEmpty(t, res.Diagnostics)
		require.True(t, strings.Contains(res.Diagnostics[0].Message, "Arith"),
			"the failure is not the arith closer's own: %s", res.Diagnostics[0].Message)
	}
}
