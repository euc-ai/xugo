package engine

import (
	"strings"
	"testing"

	"github.com/stretchr/testify/require"
)

// TestByArith_CondOnACompoundCondition: a COND at ℕ, ℤ or ℝ is split
// whatever its condition is — a disjunction, a conjunction, a negation,
// an equation, a statement that is no comparison — by the condition's
// atoms, one at a time (omega compoundCondSplit), where a COND on one
// `<` or `≤` was the only one split.
func TestByArith_CondOnACompoundCondition(t *testing.T) {
	if testing.Short() {
		t.Skip("needs the corpus and the production bundles")
	}
	none := []string{"strip_quant"}
	one := []string{"strip_quant", "strip_imp"}
	runByArithRowsIn(t, byArithEngine(t), constSyntax(), []byArithRow{
		{"a disjunction, either value in the bound", "∀v t m:num. v + COND(t < m - 1 ∨ t = m, 1, 0) ≤ v + 1", none, nil},
		{"a conjunction", "∀v t m:num. v + COND(t < m ∧ 0 < t, 1, 0) ≤ v + 1", none, nil},
		{"a disjunction the premise decides one way (kuhn.KuhnEarlierBelowExchanged)",
			"∀v t j m:num. j < m ⇒ v + COND(t < j, 1, 0) ≤ v + COND(t < m - 1 ∨ t = m, 1, 0)", one, []int{0}},
		{"an equation", "∀n x:num. COND(n = 0, x, x + 1) ≤ x + 1", none, nil},
		{"an equation whose branch reads it", "∀n x:num. COND(n = 0, x + n, x) = x", none, nil},
		{"a negation", "∀t m x:num. COND(¬(t < m), x, x + 1) ≤ x + 1", none, nil},
		{"an implication", "∀t m x:num. COND(t < m ⇒ m = 0, x, x + 1) ≤ x + 1", none, nil},
		{"over ℤ", "∀a b x:int. COND(a < b ∨ a = b, x, x + &1) ≤ x + &1", none, nil},
		{"over ℤ, each branch on its own facts", "∀a b:int. &0 ≤ COND(a < b ∨ a = b, b - a, a - b)", none, nil},
		{"over ℝ", "∀a b x:real. COND(a < b ∨ a = b, x, x + &1) ≤ x + &1", none, nil},
		{"over ℝ, each branch on its own facts", "∀a b:real. &0 ≤ COND(a < b ∨ a = b, b - a, a - b)", none, nil},
		{"over ℝ, a conjunction that is an equation", "∀a b:real. COND(a ≤ b ∧ b ≤ a, a - b, &0) = &0", none, nil},
		{"a condition that is no comparison", "∀P:bool. ∀x:real. COND(P, x, x + &1) ≤ x + &1", none, nil},
		{"a membership for the condition", "∀S:set(A). ∀p:A. ∀x:num. COND(p ∈ S, x, x + 1) ≤ x + 1", none, nil},
		{"under a product", "∀P Q:bool. ∀x:real. &0 ≤ x ⇒ x * COND(P ∨ Q, &1, &0) ≤ x", one, []int{0}},
		{"under a product on ℕ", "∀x a b:num. x * COND(a < b ∨ a = b, 1, 0) ≤ x", none, nil},
	})
}

// TestByArith_CondOnAnotherCarriersComparison: a COND at one carrier
// whose condition compares at another — a real value given by the
// ranges of a ℕ index — closes where a later condition is settled only
// by an earlier one's atom at that other carrier, a branch is refuted
// only there, and two values are one only by their arguments in a
// branch (omega guard_carrier.go). Each statement `∀…. H ⇒ S` is closed
// as the implication it is stated as and as the sequent `H ⊢ S`, the
// two forms one capability.
func TestByArith_CondOnAnotherCarriersComparison(t *testing.T) {
	if testing.Short() {
		t.Skip("needs the corpus and the production bundles")
	}
	// The two maps of sequences the cosimplicial identities are about, at
	// a sequence s and an index m: a coface puts the value z at i and
	// moves the coordinates from i on up one place, a codegeneracy adds
	// coordinates i and i + 1 and moves the ones past them down one.
	coface := func(i string) string {
		return "(λs:(num → real). λm:num. COND(m < " + i + ", s(m), COND(m = " + i + ", z, s(m - 1))))"
	}
	codegeneracy := func(i string) string {
		return "(λs:(num → real). λm:num. COND(m < " + i + ", s(m), COND(m = " + i + ", s(" + i + ") + s(" + i + " + 1), s(m + 1))))"
	}
	// The composite f after g at the sequence t, coordinate k.
	after := func(f, g string) string { return f + "(" + g + "(t))(k)" }
	sequences := "∀i j k:num. ∀t:(num → real). ∀z:real. "
	var rows []byArithRow
	for _, c := range []struct{ name, stmt string }{
		{"an inner condition the outer atom settles at ℕ",
			"∀i j k:num. ∀x y z:real. ¬(k < i) ∧ k < j ⇒ COND(k = i, y, x) = COND(k = i, y, COND(i < k, x, z))"},
		{"a truncated subtraction in the inner condition",
			"∀i j k:num. ∀t:(num → real). ∀y z:real. i < j ∧ ¬(k < i) ∧ k < j ⇒ " +
				"COND(k = i, y, t(k - 1)) = COND(k = i, y, COND(k - 1 < j - 1, t(k - 1), z))"},
		{"two cofaces",
			sequences + "i < j ⇒ " + after(coface("j"), coface("i")) + " = " + after(coface("i"), coface("(j - 1)"))},
		{"a codegeneracy after a coface below it",
			sequences + "i < j ⇒ " + after(codegeneracy("j"), coface("i")) + " = " + after(coface("i"), codegeneracy("(j - 1)"))},
		{"a codegeneracy after a coface above it",
			sequences + "j + 1 < i ⇒ " + after(codegeneracy("j"), coface("i")) + " = " + after(coface("(i - 1)"), codegeneracy("j"))},
		{"the COND in a hypothesis",
			"∀i k:num. ∀x y a b:real. ¬(k < i) ∧ y = COND(k = i, a, COND(i < k, x, b)) ⇒ y = COND(k = i, a, x)"},
		{"an ℤ value on a ℕ condition",
			"∀i k:num. ∀x y z:int. ¬(k < i) ⇒ COND(k = i, y, x) = COND(k = i, y, COND(i < k, x, z))"},
		{"an ℝ value on an ℤ condition",
			"∀a b:int. ∀x y z:real. ¬(a < b) ⇒ COND(a = b, y, x) = COND(a = b, y, COND(b < a, x, z))"},
		{"a ℕ value on an ℝ condition",
			"∀a b:real. ∀x y z:num. ¬(a < b) ⇒ COND(a = b, y, x) = COND(a = b, y, COND(b < a, x, z))"},
		{"a ℕ value on an ℤ condition",
			"∀a b:int. ∀x y z:num. ¬(a < b) ⇒ COND(a = b, y, x) = COND(a = b, y, COND(b < a, x, z))"},
	} {
		rows = append(rows,
			byArithRow{c.name + ", as the implication", c.stmt, nil, nil},
			byArithRow{c.name + ", as the sequent", c.stmt, []string{"strip_quant", "strip_imp"}, []int{0}})
	}
	rows = append(rows,
		// The antecedent under the outer binders alone, the COND under
		// the inner ones.
		byArithRow{"two cofaces, the sequence and the index bound inside",
			"∀i j:num. ∀z:real. i < j ⇒ ∀t:(num → real). ∀k:num. " +
				after(coface("j"), coface("i")) + " = " + after(coface("i"), coface("(j - 1)")), nil, nil},
		// No hypothesis: the value a coface puts at j, or at j + 1, is a
		// summand of the codegeneracy at j.
		byArithRow{"a codegeneracy after the coface at its own place",
			"∀j k:num. ∀t:(num → real). ∀z:real. " + after(codegeneracy("j"), coface("j")) + " = COND(k = j, z + t(j), t(k))",
			[]string{"strip_quant"}, nil},
		byArithRow{"a codegeneracy after the coface one place up",
			"∀j k:num. ∀t:(num → real). ∀z:real. " + after(codegeneracy("j"), coface("(j + 1)")) + " = COND(k = j, t(j) + z, t(k))",
			[]string{"strip_quant"}, nil})
	runByArithRowsIn(t, byArithEngine(t), constSyntax(), rows)
}

// TestByArith_CondOnAnotherCarriersComparisonDeclines: the same
// statements without the fact that settles the inner condition, false
// where the index is below the range, fail in both forms as a leaf the
// arith closer did not close.
func TestByArith_CondOnAnotherCarriersComparisonDeclines(t *testing.T) {
	if testing.Short() {
		t.Skip("needs the corpus and the production bundles")
	}
	e := byArithEngine(t)
	idx := func(i int) *int { return &i }
	for _, stmt := range []string{
		"∀i j k:num. ∀x y z:real. k < j ⇒ COND(k = i, y, x) = COND(k = i, y, COND(i < k, x, z))",
		"∀a b:real. ∀x y z:num. a ≤ b ⇒ COND(a = b, y, x) = COND(a = b, y, COND(b < a, x, z))",
	} {
		for _, form := range []struct {
			strips []string
			hyps   []ByHypSpec
		}{
			{nil, nil},
			{[]string{"strip_quant", "strip_imp"}, []ByHypSpec{{HypIndex: idx(0)}}},
		} {
			res := byArithOutcomeIn(t, e, constSyntax(), stmt, form.strips, form.hyps)
			require.False(t, res.Success, "%s closed, false below the range", stmt)
			require.NotEmpty(t, res.Diagnostics)
			require.True(t, strings.Contains(res.Diagnostics[0].Message, "Arith"),
				"the failure is not the arith closer's own: %s", res.Diagnostics[0].Message)
		}
	}
}

// TestByArith_CondBranchAtItsEquation: a branch of that reading which
// holds the equation of a variable, a condition's `j = i`, is read at it
// as a hypothesis `j = i` is, so two values that are one only there,
// `t(i + 1)` and `t(j + 1)`, are one unknown of the ring whatever stands
// around them. Each statement closes in both forms, and a variant false
// in that branch in neither.
func TestByArith_CondBranchAtItsEquation(t *testing.T) {
	if testing.Short() {
		t.Skip("needs the corpus and the production bundles")
	}
	codegeneracy := func(i string) string {
		return "(λs:(num → real). λm:num. COND(m < " + i + ", s(m), COND(m = " + i + ", s(" + i + ") + s(" + i + " + 1), s(m + 1))))"
	}
	after := func(f, g string) string { return f + "(" + g + "(t))(k)" }
	branch := "∀i j:num. ∀t:(num → real). ∀c:real. i ≤ j ⇒ "
	sequent := []string{"strip_quant", "strip_imp"}
	var rows []byArithRow
	for _, c := range []struct{ name, stmt string }{
		{"two sums associated apart",
			branch + "COND(j = i, (t(i) + t(i + 1)) + c, c) = COND(j = i, t(i) + (t(j + 1) + c), c)"},
		{"two products",
			branch + "COND(j = i, t(i + 1) * c, c) = COND(j = i, c * t(j + 1), c)"},
		{"a comparison",
			branch + "COND(j = i, t(i + 1) + c, c) ≤ COND(j = i, c + t(j + 1), c)"},
		// At i = j both sides add the three coordinates i, i + 1, i + 2.
		{"two codegeneracies",
			"∀i j k:num. ∀t:(num → real). i ≤ j ⇒ " +
				after(codegeneracy("j"), codegeneracy("i")) + " = " + after(codegeneracy("i"), codegeneracy("(j + 1)"))},
	} {
		rows = append(rows,
			byArithRow{c.name + ", as the implication", c.stmt, nil, nil},
			byArithRow{c.name + ", as the sequent", c.stmt, sequent, []int{0}})
	}
	e := byArithEngine(t)
	runByArithRowsIn(t, e, constSyntax(), rows)

	idx := func(i int) *int { return &i }
	wrong := branch + "COND(j = i, (t(i) + t(i + 1)) + c, c) = COND(j = i, t(i) + (t(j + 2) + c), c)"
	for _, form := range []struct {
		strips []string
		hyps   []ByHypSpec
	}{
		{nil, nil},
		{sequent, []ByHypSpec{{HypIndex: idx(0)}}},
	} {
		res := byArithOutcomeIn(t, e, constSyntax(), wrong, form.strips, form.hyps)
		require.False(t, res.Success, "%s closed, false at j = i", wrong)
		require.NotEmpty(t, res.Diagnostics)
		require.True(t, strings.Contains(res.Diagnostics[0].Message, "Arith"),
			"the failure is not the arith closer's own: %s", res.Diagnostics[0].Message)
	}
}

// TestByArith_CondClosedWithoutTheSplit: two statements over a COND on a
// compound condition that close with the split by atoms and without it —
// an atom the premise states is read at its value, and two applications
// are compared by their arguments.
func TestByArith_CondClosedWithoutTheSplit(t *testing.T) {
	if testing.Short() {
		t.Skip("needs the corpus and the production bundles")
	}
	one := []string{"strip_quant", "strip_imp"}
	runByArithRowsIn(t, byArithEngine(t), constSyntax(), []byArithRow{
		{"the first atom stated", "∀P:bool. ∀x:real. P ⇒ COND(P ∧ &0 ≤ x, x, -x) = x ∨ x < &0", one, []int{0}},
		{"inside an application", "∀f:(num → num). ∀a b:num. a ≤ b ⇒ f(COND(a < b ∨ a = b, a, b)) = f(a)", one, []int{0}},
	})
}

// TestByArith_CondOnACompoundConditionDeclines: a bound one value of the
// COND breaks fails as a leaf the arith closer did not close.
func TestByArith_CondOnACompoundConditionDeclines(t *testing.T) {
	if testing.Short() {
		t.Skip("needs the corpus and the production bundles")
	}
	e := byArithEngine(t)
	for _, row := range []struct{ stmt, why string }{
		{"∀v t m:num. v + COND(t < m - 1 ∨ t = m, 1, 0) ≤ v", "false where the condition holds"},
		{"∀v t m:num. v + 1 ≤ v + COND(t < m ∧ 0 < t, 1, 0)", "false where the condition fails"},
		{"∀a b:real. &0 < COND(a < b ∨ a = b, b - a, a - b)", "false at a = b"},
		{"∀P:bool. ∀x:real. COND(P, x, x + &1) ≤ x", "false where P fails"},
	} {
		res := byArithOutcomeIn(t, e, constSyntax(), row.stmt, []string{"strip_quant"}, nil)
		require.False(t, res.Success, "%s closed: %s", row.stmt, row.why)
		require.NotEmpty(t, res.Diagnostics)
		require.True(t, strings.Contains(res.Diagnostics[0].Message, "Arith"),
			"the failure is not the arith closer's own: %s", res.Diagnostics[0].Message)
	}
}
