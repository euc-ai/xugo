package engine

import (
	"context"
	"math/big"
	"testing"

	"github.com/stretchr/testify/require"

	"github.com/euc-ai/xugo/core"
	"github.com/euc-ai/xugo/ext"
	"github.com/euc-ai/xugo/ext/dsl"
	"github.com/euc-ai/xugo/library/registry"
)

// TestByArith_AnApplicationsLiteralValue: a premise that gives an
// application a numeral value, `f(s, 0) = &1`, is read toward the numeral
// by the simplifier as by the arith closer, though ℂ's `&1` is spelled
// with more symbols than a small application (ext/prop contextEqSwaps).
// Read the other way the numeral is respelled as the application through
// the leaf — `f(s + &1, 0)` as `f(s + f(s, 0), 0)` — and the closer's
// reading of another premise at the value is taken back by the
// simplification after it, so that at ℂ, where no other layer reads the
// value, a close that needs it inside a premise fails. The rows: the value
// under a product in a second premise, with a variable head and a constant
// one, a value other than one, the numeral standing elsewhere in the leaf,
// and the base case of a recurrence, the shape a rising factorial's laws
// arrive in (which closes by its applications' own equations as well).
func TestByArith_AnApplicationsLiteralValue(t *testing.T) {
	if testing.Short() {
		t.Skip("needs the corpus and the production bundles")
	}
	one := []string{"strip_quant", "strip_imp"}
	runByArithRowsIn(t, byArithEngine(t), constSyntax(), []byArithRow{
		{"the value under a product in a second premise",
			"∀f:complex→num→complex. ∀s a b c:complex. f(s, 0) = &1 ∧ a * f(s, 0) = b * f(s, 0) + c ⇒ a = b + c", one, []int{0}},
		{"a constant head",
			"∀s a b c:complex. complex_exp(s) = &1 ∧ a * complex_exp(s) = b * complex_exp(s) + c ⇒ a = b + c", one, []int{0}},
		{"a value other than one",
			"∀f:complex→num→complex. ∀s a b c:complex. f(s, 0) = &2 ∧ a * f(s, 0) = b * f(s, 0) + c ⇒ a + a = b + b + c", one, []int{0}},
		{"the numeral standing elsewhere in the leaf",
			"∀f:complex→num→complex. ∀s a:complex. f(s, 0) = &1 ∧ a * f(s, 0) = s + &1 ⇒ a = s + &1", one, []int{0}},
		{"the base case of a recurrence",
			"∀f:complex→num→complex. ∀s:complex. f(s, 0 + 1) = (s + &0) * f(s, 0) ∧ f(s, 0) = &1 ∧ f(s + &1, 0) = &1 ⇒ " +
				"f(s, 0 + 1) = s * f(s + &1, 0)", one, []int{0}},
	})
}

// TestNumeralLiteral_ACoercionIsAnEmbedding: a constant a chapter declares
// the coercion into its codomain is an embedding of the numerals, so the
// `&1` of ℂ, `complex_of_real(&1)`, is a literal (ext.IsLiteral), as the
// `&1` of ℝ is; the coercion of a variable is not, and neither is another
// constant at a numeral.
func TestNumeralLiteral_ACoercionIsAnEmbedding(t *testing.T) {
	if testing.Short() {
		t.Skip("needs the corpus")
	}
	byArithEngine(t)
	constant := func(name string) core.Term {
		meta, ok := registry.GetConstMetaManager().LoadConstMeta(core.TermName(name))
		require.True(t, ok, "%s is not a registered constant", name)
		return meta.Term()
	}
	realOne := core.Apply(dsl.RealOfNumMeta.Term(), ext.MakeNumeral(big.NewInt(1)))
	x := ext.Var("x", dsl.RealType).Core()
	require.True(t, ext.IsLiteral(realOne), "&1 at ℝ")
	require.True(t, ext.IsLiteral(core.Apply(constant("complex_of_real"), realOne)), "&1 at ℂ")
	require.False(t, ext.IsLiteral(core.Apply(constant("complex_of_real"), x)), "the coercion of a variable")
	require.False(t, ext.IsLiteral(core.Apply(constant("real_exp"), realOne)), "exp(&1) is a term with a value, not a literal")
}

// TestSimplifier_AVariableStandsForItsEmbeddedLiteral: a bare variable
// against `&n` keeps the size rule — the literal is rewritten to the
// variable, `x = &0` read `&0 → x` — so the variable stands for the value
// through the leaf in one spelling, and a law's instance meets it: `&0 <
// x` beside the goal's `x = &0` is `x < x`, which irreflexivity denies,
// and `div(&0, n)` beside `n = &0` is the convention's `div(m, &0)`. The
// session's `expand` closes each; read toward the literal the rewrite
// grows its target, the simplifier refuses it, and the two spellings stay
// apart.
func TestSimplifier_AVariableStandsForItsEmbeddedLiteral(t *testing.T) {
	if testing.Short() {
		t.Skip("needs the corpus and the production bundles")
	}
	e := byArithEngine(t)
	for _, stmt := range []string{
		"∀x:real. (∀y:real. ¬(y < y)) ∧ &0 < x ⇒ x ≠ &0",
		"∀n:int. (∀m:int. int_div(m, &0) = &0) ∧ n = &0 ⇒ int_div(&0, n) = &0",
		"∀m n:int. n = &0 ∧ int_rem(m, &0) = m ∧ &0 ≤ int_rem(m, n) ⇒ &0 ≤ m",
	} {
		sid, gid := scaledGoal(t, e, stmt, "strip_quant")
		res, err := e.ApplyStep(context.Background(), sid, &ApplyStepRequest{GoalID: gid, Tactic: TacticReq{Type: "expand"}})
		require.NoError(t, err, stmt)
		require.True(t, res.Success, "%s: %+v", stmt, res.Diagnostics)
		require.Empty(t, res.Produced, "%s is left open by expand", stmt)
	}
}
