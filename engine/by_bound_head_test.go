package engine

import (
	"fmt"
	"strings"
	"testing"

	"github.com/stretchr/testify/require"
)

// TestBy_BareProductRuleAtAnAbstraction: real_derivative.DerivativeMul
// cited bare closes on the apply rung at every second factor, the
// abstractions that are no partial application among them. The law's
// conclusion states the product and its derivative,
// `real_derivative_at(λx. f(x) * g(x), c, l * g(c) + f(c) * m)`, and the
// head match reads `g(c)` at the abstraction the product bound g to.
func TestBy_BareProductRuleAtAnAbstraction(t *testing.T) {
	if testing.Short() {
		t.Skip("needs the corpus and the production bundles")
	}
	const stmt = "∀f:(real → real). ∀l m k:real. ∀n:num. ∀x y:real. real_derivative_at(f, y, l) ∧ " +
		"real_derivative_at(λt:real. G(t), y, m) ⇒ " +
		"real_derivative_at(λt:real. f(t) * (G(t)), y, l * (G(y)) + f(y) * m)"
	for _, factor := range []string{
		"x - T",
		"(x - T) * k",
		"real_pow(x - T, n + 1)",
		"real_pow(T, n + 1)",
		"real_pow(x - T, 2)",
		"(x - T) / &factorial(n + 1)",
		"k / &factorial(n + 1)",
	} {
		t.Run(factor, func(t *testing.T) {
			at := func(point string) string { return strings.ReplaceAll(factor, "T", point) }
			e, s := boundSession(t, "real/real_taylor")
			addTextGoal(t, s, strings.NewReplacer("G(t)", at("t"), "G(y)", at("y")).Replace(stmt))
			res := applyOnSoleGoal(t, e, s.ID, TacticReq{Type: "by",
				WithLemmas: []LemmaWithSpec{{Key: "real_derivative.DerivativeMul"}}})
			require.Contains(t, fmt.Sprint(res.Diagnostics), "apply/conditioning", "the apply rung closes it")
			require.True(t, s.sections[0].root.Proved())
		})
	}
}

// TestBy_BareClosureLawsOverALargeBody: the closure laws of continuity
// on a set, cited bare, close `real_continuous_on(s, λx. E)` on the
// apply rung by one apply per operator of E, at a body of seventy-one
// operators as at one of three. The rung's work on such a body is
// bounded by its size (prover/proof, TestApplyClose_DescentWorkIsLinearInTheBody).
func TestBy_BareClosureLawsOverALargeBody(t *testing.T) {
	if testing.Short() {
		t.Skip("needs the corpus and the production bundles")
	}
	e1 := "f(x) * g(x) + c * f(x)"
	e2 := "f(x) - g(x)"
	e3 := "(" + e1 + ") * (" + e2 + ")"
	e4 := "(" + e3 + ") + (" + e2 + ") * (" + e1 + ")"
	e5 := "(" + e4 + ") * (" + e3 + ") - (" + e4 + ")"
	e6 := "(" + e5 + ") * (" + e5 + ") + (" + e4 + ")"
	for name, body := range map[string]string{"e1": e1, "e4": e4, "e6": e6} {
		t.Run(name, func(t *testing.T) {
			e, s := boundSession(t, "real/real_taylor")
			addTextGoal(t, s, "∀f g:(real → real). ∀s:set(real). ∀c:real. real_continuous_on(s, f) ∧ "+
				"real_continuous_on(s, g) ⇒ real_continuous_on(s, λx:real. "+body+")")
			res := applyOnSoleGoal(t, e, s.ID, TacticReq{Type: "by", WithLemmas: []LemmaWithSpec{
				{Key: "real_continuous.ContinuousOnAdd"}, {Key: "real_continuous.ContinuousOnSub"},
				{Key: "real_continuous.ContinuousOnMul"}, {Key: "real_continuous.ContinuousOnConst"}}})
			require.Contains(t, fmt.Sprint(res.Diagnostics), "apply/conditioning", "the apply rung closes it")
			require.True(t, s.sections[0].root.Proved())
		})
	}
}
