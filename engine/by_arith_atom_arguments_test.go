package engine

import (
	"context"
	"strings"
	"testing"

	"github.com/stretchr/testify/require"
)

// TestByArith_AtomArgumentsUnderTheRing: two applications of one head the
// rings do not read are one unknown where their arguments decide equal,
// wherever the leaf spells them — under a sum or a product of the ring's
// own equation or comparison, in the conclusion and in a premise, and not
// only where the two are the whole sides of an equation. At ℕ, ℝ and ℂ,
// and at a field on a carrier set, where the argument equation
// `a · a⁻¹ = 1` rests on the premise that a is not zero: a map's law at
// (a, a⁻¹) and its value at one give the product of the two images, with
// no step stating `a · a⁻¹ = 1`.
func TestByArith_AtomArgumentsUnderTheRing(t *testing.T) {
	if testing.Short() {
		t.Skip("needs the corpus and the production bundles")
	}
	none := []string{"strip_quant"}
	one := []string{"strip_quant", "strip_imp"}
	fld := []string{"strip_quant", "strip_imp", "strip_quant", "strip_imp"}
	field := "∀F:field_ops(A). field_on(F) ⇒ "
	runByArithRowsIn(t, byArithEngine(t), constSyntax(), []byArithRow{
		{"ℕ, under a sum", "∀g:num→num. ∀n:num. g(n + 1 + 1) + 1 = g(n + 2) + 1", none, nil},
		{"ℕ, a premise's atom against the conclusion's", "∀g:num→num. ∀n:num. g(n + 1 + 1) + 1 = 3 ⇒ g(n + 2) = 2", one, []int{0}},
		{"ℝ, under a sum", "∀g:real→real. ∀x y:real. g(x + y - y) + &1 = g(x) + &1", none, nil},
		{"ℝ, a premise's atom against the conclusion's", "∀g:real→real. ∀x y:real. g(x + y - y) + &1 = &3 ⇒ g(x) = &2", one, []int{0}},
		{"ℝ, under a product, in a comparison", "∀g:real→real. ∀x y c:real. c * g(x + y - y) ≤ &1 ⇒ c * g(x) ≤ &1", one, []int{0}},
		{"a comparison of the two applications themselves", "∀g:(num → real). ∀n:num. g(n + 1 + 1) ≤ g(n + 2)", none, nil},
		{"ℂ, under a sum", "∀g:complex→complex. ∀x y:complex. g(x + y - y) + x = g(x) + x", none, nil},
		{"a field on a carrier set, under a sum",
			field + "∀g:A→A. ∀x y:A. x ∈ F.carrier ∧ y ∈ F.carrier ∧ g(x) ∈ F.carrier ⇒ " +
				"F.add(g(F.sub(F.add(x, y), y)), x) = F.add(g(x), x)",
			fld, []int{0, 1}},
		{"a field on a carrier set, a map's law at a point and its inverse",
			field + "∀g:A→A. ∀a:A. a ∈ F.carrier ∧ g(a) ∈ F.carrier ∧ g(F.inv(a)) ∈ F.carrier ∧ a ≠ F.zero ∧ " +
				"g(F.mul(a, F.inv(a))) = F.mul(g(a), g(F.inv(a))) ∧ g(F.one) = F.one ⇒ F.mul(g(a), g(F.inv(a))) = F.one",
			fld, []int{0, 1}},
	})
}

// TestByArith_AtomArgumentsUnderTheRing_Scaled: the same reading beside
// scaled premises, the leaf of field_automorphism.Hilbert90Cocycle's last
// step: f · g(a) = a scaled by g(a⁻¹) and the map's law at (a, a⁻¹) scaled
// by f give f = g(a⁻¹) · (a⁻¹)⁻¹, the law's `g(a · a⁻¹)` read as `g(1)`.
func TestByArith_AtomArgumentsUnderTheRing_Scaled(t *testing.T) {
	if testing.Short() {
		t.Skip("needs the corpus and the production bundles")
	}
	e := byArithEngine(t)
	ctx := context.Background()
	stmt := "∀F:field_ops(A). field_on(F) ⇒ ∀g:A→A. ∀f a:A. " +
		"f ∈ F.carrier ∧ a ∈ F.carrier ∧ g(a) ∈ F.carrier ∧ g(F.inv(a)) ∈ F.carrier ∧ a ≠ F.zero ⇒ " +
		"F.inv(F.inv(a)) = a ⇒ F.mul(f, g(a)) = a ⇒ g(F.mul(a, F.inv(a))) = F.mul(g(a), g(F.inv(a))) ⇒ g(F.one) = F.one ⇒ " +
		"f = F.mul(g(F.inv(a)), F.inv(F.inv(a)))"
	sid, gid := scaledGoal(t, e, stmt,
		"strip_quant", "strip_imp", "strip_quant", "strip_imp", "strip_imp", "strip_imp", "strip_imp", "strip_imp")
	at := func(sub string) *int { return byHypContaining(t, e, sid, gid, sub) }
	res, err := e.ApplyStep(ctx, sid, &ApplyStepRequest{GoalID: gid, Tactic: TacticReq{Type: "by", Arith: true, ByHyps: []ByHypSpec{
		{HypIndex: at("field_on(")},
		{HypIndex: at("∈ field_carrier")},
		{HypIndex: at("field_inv(F₀, field_inv(F₀, a₀)) =")},
		{HypIndex: at("field_mul(F₀, f₀, g₀(a₀)) ="), Coefficient: "g₀(F₀.inv(a₀))"},
		{HypIndex: at("g₀(field_mul(F₀, a₀"), Coefficient: "f₀"},
		{HypIndex: at("g₀(field_one(F₀)) =")},
	}}})
	require.NoError(t, err)
	require.Equal(t, "close", res.Effect, "the scaled law did not close: %+v", res.Diagnostics)
}

// TestByArith_AtomArgumentsUnderTheRingDeclines: two applications whose
// arguments do not decide equal stay two unknowns, and the leaf fails as
// one the closer did not close — the arguments a unit apart, and at a
// field `a · a⁻¹` with no premise that a is not zero.
func TestByArith_AtomArgumentsUnderTheRingDeclines(t *testing.T) {
	if testing.Short() {
		t.Skip("needs the corpus and the production bundles")
	}
	idx := func(i int) *int { return &i }
	e := byArithEngine(t)
	for _, row := range []struct {
		stmt   string
		strips []string
		hyps   int
		why    string
	}{
		{"∀g:num→num. ∀n:num. g(n + 1) + 1 = g(n + 2) + 1", []string{"strip_quant"}, 0, "false where g is one to one"},
		{"∀g:real→real. ∀x y:real. g(x + y) + &1 = &3 ⇒ g(x) = &2", []string{"strip_quant", "strip_imp"}, 1, "false at y = 1, g the identity, x = 1"},
		{"∀F:field_ops(A). field_on(F) ⇒ ∀g:A→A. ∀a:A. a ∈ F.carrier ∧ g(a) ∈ F.carrier ∧ g(F.inv(a)) ∈ F.carrier ∧ " +
			"g(F.mul(a, F.inv(a))) = F.mul(g(a), g(F.inv(a))) ∧ g(F.one) = F.one ⇒ F.mul(g(a), g(F.inv(a))) = F.one",
			[]string{"strip_quant", "strip_imp", "strip_quant", "strip_imp"}, 2, "false at a = 0, g the identity"},
	} {
		var hyps []ByHypSpec
		for i := 0; i < row.hyps; i++ {
			hyps = append(hyps, ByHypSpec{HypIndex: idx(i)})
		}
		res := byArithOutcomeIn(t, e, constSyntax(), row.stmt, row.strips, hyps)
		require.False(t, res.Success, "%s closed, and it is %s", row.stmt, row.why)
		require.NotEmpty(t, res.Diagnostics)
		require.True(t, strings.Contains(res.Diagnostics[0].Message, "Arith"),
			"the failure is not the arith closer's own: %s", res.Diagnostics[0].Message)
	}
}

// TestByArith_DeniedValueOfAnApplication: a target that denies a value to
// an application no ring reads is decided as the same target at a variable
// is (TestByArith_DeniedValue): the value is read into the premises that
// name the application, and a premise it makes false refutes it. A factor
// of a product that equals a term which is not zero, at ℕ, ℝ and ℂ and at
// a field on a carrier set.
func TestByArith_DeniedValueOfAnApplication(t *testing.T) {
	if testing.Short() {
		t.Skip("needs the corpus and the production bundles")
	}
	one := []string{"strip_quant", "strip_imp"}
	fld := []string{"strip_quant", "strip_imp", "strip_quant", "strip_imp"}
	runByArithRowsIn(t, byArithEngine(t), constSyntax(), []byArithRow{
		{"ℕ", "∀g:num→num. ∀u w:num. u * g(w) = w ∧ ¬(w = 0) ⇒ ¬(g(w) = 0)", one, []int{0}},
		{"ℕ, as positivity", "∀g:num→num. ∀u w:num. u * g(w) = w ∧ 0 < w ⇒ 0 < g(w)", one, []int{0}},
		{"ℝ", "∀g:real→real. ∀u w:real. u * g(w) = w ∧ ¬(w = &0) ⇒ ¬(g(w) = &0)", one, []int{0}},
		{"ℝ, the zero on the left", "∀g:real→real. ∀u w:real. u * g(w) = w ∧ ¬(w = &0) ⇒ ¬(&0 = g(w))", one, []int{0}},
		{"ℂ", "∀g:complex→complex. ∀u w:complex. u * g(w) = w ∧ ¬(w = complex_of_real(&0)) ⇒ ¬(g(w) = complex_of_real(&0))",
			one, []int{0}},
		{"a field on a carrier set",
			"∀F:field_ops(A). field_on(F) ⇒ ∀g:A→A. ∀u w:A. u ∈ F.carrier ∧ g(w) ∈ F.carrier ∧ w ∈ F.carrier ∧ " +
				"F.mul(u, g(w)) = w ∧ w ≠ F.zero ⇒ g(w) ≠ F.zero",
			fld, []int{0, 1}},
	})
}

// TestByArith_DeniedValueOfAnApplicationDeclines: the same targets where
// they do not follow fail as a leaf the closer did not close.
func TestByArith_DeniedValueOfAnApplicationDeclines(t *testing.T) {
	if testing.Short() {
		t.Skip("needs the corpus and the production bundles")
	}
	idx := func(i int) *int { return &i }
	e := byArithEngine(t)
	for _, row := range []struct{ stmt, why string }{
		{"∀g:real→real. ∀u w:real. u * g(w) = w ⇒ ¬(g(w) = &0)", "false at w = 0, g zero"},
		{"∀g:real→real. ∀u w:real. u + g(w) = w ∧ ¬(w = &0) ⇒ ¬(g(w) = &0)", "false at u = w = 1, g zero"},
		{"∀g:num→num. ∀u w:num. u * g(w) = w ∧ ¬(w = 0) ⇒ ¬(g(w) = 1)", "false at u = w = 1, g one"},
	} {
		res := byArithOutcomeIn(t, e, constSyntax(), row.stmt, []string{"strip_quant", "strip_imp"}, []ByHypSpec{{HypIndex: idx(0)}})
		require.False(t, res.Success, "%s closed, and it is %s", row.stmt, row.why)
		require.NotEmpty(t, res.Diagnostics)
		require.True(t, strings.Contains(res.Diagnostics[0].Message, "Arith"),
			"the failure is not the arith closer's own: %s", res.Diagnostics[0].Message)
	}
}

// TestByArith_AtomReadings_Members: the two readings as a chapter writes
// them. Each session close is emitted as a Go member, compiled and
// replayed: two applications under a sum that the premise's arguments
// make one, and a value denied to an application.
func TestByArith_AtomReadings_Members(t *testing.T) {
	installTestNatBundle()
	installTestRealBundle()
	rows := []struct {
		name, stmt  string
		strips      int
		hyps        []string // the premises, each by how its print opens
		pkg, member string
	}{
		{"two applications under a sum",
			"∀g:real→real. ∀x y:real. g(x + y - y) + &1 = &3 ⇒ g(x) = &2",
			1, []string{"(g₀("}, "zzatomarguments", "ZzAtomArguments"},
		{"a value denied to an application",
			"∀g:real→real. ∀u w:real. u * g(w) = w ⇒ ¬(w = &0) ⇒ ¬(g(w) = &0)",
			2, []string{"(u₀ * g₀(w₀))", "w₀ ≠"}, "zzdeniedapplication", "ZzDeniedApplication"},
	}
	for _, r := range rows {
		t.Run(r.name, func(t *testing.T) {
			e, s := boundSession(t, "real/real_field")
			addTextGoal(t, s, r.stmt)
			applyOnSoleGoal(t, e, s.ID, TacticReq{Type: "strip_quant"})
			for range r.strips {
				applyOnSoleGoal(t, e, s.ID, TacticReq{Type: "strip_imp"})
			}
			var hyps []ByHypSpec
			for _, prefix := range r.hyps {
				hyps = append(hyps, ByHypSpec{HypIndex: hypAt(t, e, s, sole, prefix)})
			}
			res := applyOnSoleGoal(t, e, s.ID, TacticReq{Type: "by", Arith: true, ByHyps: hyps})
			require.Equal(t, "close", res.Effect, "the step did not close: %+v", res.Diagnostics)
			src := emitInto(t, e, s, r.pkg, r.member)
			require.Contains(t, src, "ByArith(", "--- source: ---\n%s", src)
			replayEmitted(t, r.pkg, r.member, src)
		})
	}
}
