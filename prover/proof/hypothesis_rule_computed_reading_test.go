package proof

import (
	"testing"

	"github.com/stretchr/testify/require"

	"github.com/euc-ai/xugo/ext"
)

// A HYPOTHESIS GIVEN AS A REWRITE RULE IS READ AS WRITTEN AND IN THE
// INSTANCE NORMAL FORM. A step that computed a projection of a packed
// record in the goal — a Simp, a cited instance — leaves a hypothesis
// that states the projection folded, and a rewrite by that hypothesis
// found no occurrence of the side it states. The equation's computed
// reading, `f(c) = n` for `f(zz_r_carrier(zz_mk_r(c))) = n`, is the
// side the goal holds. The hypothesis stands as its author stated it.

// Rw: where the written left side occurs nowhere, the computed one is
// rewritten.
func TestRw_AHypothesisIsReadInTheInstanceNormalForm(t *testing.T) {
	type natSetFun = ext.Fun[natSet, ext.Nat]
	t.Run("left to right", func(t *testing.T) {
		ctx := recordTestScript(t)
		sec := provesInHand(t, func() *GoalStackNode {
			return ctx.Theorem("∀c:(num → bool). ∀f:((num → bool) → num). ∀n:num. ∀P:(num → bool). "+
				"f(zz_r_carrier(zz_mk_r(c))) = n ⇒ P(n) ⇒ P(f(c))",
				func(a *Argument, c *ext.Expr[natSet], f *ext.Expr[natSetFun], n *ext.Expr[ext.Nat], P *ext.Expr[natSet], folded, holds Fact) {
					a.Do(folded.Rw())
					content, bound := folded.BoundContent()
					require.True(t, bound)
					require.Equal(t, "f₀(zz_r_carrier(zz_mk_r(c₀))) = n₀", ext.PrintTerm(content), "the hypothesis stands as stated")
					a.Show("the rewritten goal is the fact", By(holds))
				})
		})
		require.True(t, sec != nil && sec.Proved())
	})
	t.Run("right to left", func(t *testing.T) {
		ctx := recordTestScript(t)
		sec := provesInHand(t, func() *GoalStackNode {
			return ctx.Theorem("∀c:(num → bool). ∀f:((num → bool) → num). ∀n:num. ∀P:(num → bool). "+
				"n = f(zz_r_carrier(zz_mk_r(c))) ⇒ P(n) ⇒ P(f(c))",
				func(a *Argument, c *ext.Expr[natSet], f *ext.Expr[natSetFun], n *ext.Expr[ext.Nat], P *ext.Expr[natSet], folded, holds Fact) {
					a.Do(folded.RwRev())
					a.Show("the rewritten goal is the fact", By(holds))
				})
		})
		require.True(t, sec != nil && sec.Proved())
	})
	t.Run("the written side is rewritten where it occurs", func(t *testing.T) {
		ctx := recordTestScript(t)
		sec := provesInHand(t, func() *GoalStackNode {
			return ctx.Theorem("∀c:(num → bool). ∀f:((num → bool) → num). ∀n:num. ∀Q:(num → num → bool). "+
				"f(zz_r_carrier(zz_mk_r(c))) = n ⇒ Q(n, f(c)) ⇒ Q(f(zz_r_carrier(zz_mk_r(c))), f(c))",
				func(a *Argument, c *ext.Expr[natSet], f *ext.Expr[natSetFun], n *ext.Expr[ext.Nat], Q *ext.Expr[ext.Fun2[ext.Nat, ext.Nat, ext.Bool]], folded, holds Fact) {
					// The written reading has an occurrence, and it alone
					// is rewritten: f(c) stands on both sides.
					a.Do(folded.Rw())
					a.Show("the rewritten goal is the fact", By(holds))
				})
		})
		require.True(t, sec != nil && sec.Proved())
	})
}

// Simp: a resident hypothesis given as a rule fires on the side it
// states and on the computed one.
func TestSimp_AHypothesisRuleIsReadInTheInstanceNormalForm(t *testing.T) {
	type natSetFun = ext.Fun[natSet, ext.Nat]
	for _, goal := range []string{"P(f(c))", "P(f(zz_r_carrier(zz_mk_r(c))))"} {
		t.Run(goal, func(t *testing.T) {
			ctx := recordTestScript(t)
			sec := provesInHand(t, func() *GoalStackNode {
				return ctx.Theorem("∀c:(num → bool). ∀f:((num → bool) → num). ∀n:num. ∀P:(num → bool). "+
					"f(zz_r_carrier(zz_mk_r(c))) = n ⇒ P(n) ⇒ "+goal,
					func(a *Argument, c *ext.Expr[natSet], f *ext.Expr[natSetFun], n *ext.Expr[ext.Nat], P *ext.Expr[natSet], folded, holds Fact) {
						a.Do(Simp(Fwd(folded)))
						a.Show("the rewritten goal is the fact", By(holds))
					})
			})
			require.True(t, sec != nil && sec.Proved())
		})
	}
}

// Simp: a hypothesis given as a rule is read as the other rules of the
// set reduce it. The driver rewrites the goal by the whole set, so the
// side a hypothesis states stands in the goal as the other rules leave
// it: with `∀x. g(x) = h(x)` in the set, `f(g(a)) = n` rewrites the
// `f(h(a))` an earlier step left. The hypothesis and the rule that
// reduced it are both the step's rules.
func TestSimp_AHypothesisRuleIsReadAsTheOtherRulesReduceIt(t *testing.T) {
	const binders = "∀f g h:(num → num). ∀a n:num. ∀P:(num → bool). "
	prove := func(t *testing.T, statement string, body func(a *Argument, law, folded, holds Fact)) *GoalStackNode {
		t.Helper()
		ctx := NewScript(makeStepTestEnv())
		sec := provesInHand(t, func() *GoalStackNode {
			return ctx.Theorem(statement,
				func(a *Argument, f, g, h *ext.Expr[natFun], x, n *ext.Expr[ext.Nat], P *ext.Expr[natSet], law, folded, holds Fact) {
					body(a, law, folded, holds)
				})
		})
		return sec
	}
	t.Run("the reduced side is rewritten", func(t *testing.T) {
		sec := prove(t, binders+"(∀x:num. g(x) = h(x)) ⇒ f(g(a)) = n ⇒ P(n) ⇒ P(f(h(a)))",
			func(a *Argument, law, folded, holds Fact) {
				a.Do(Simp(Fwd(law), Fwd(folded)))
				a.Show("the rewritten goal is the fact", By(holds))
			})
		require.True(t, sec != nil && sec.Proved())
	})
	// The driver rewrites innermost first, so the other rule reaches
	// g(a) before the hypothesis's written side is tried: the goal that
	// spells the hypothesis's own side needs the reduced reading too.
	t.Run("the written side, which the other rule rewrites first", func(t *testing.T) {
		sec := prove(t, binders+"(∀x:num. g(x) = h(x)) ⇒ f(g(a)) = n ⇒ P(n) ⇒ P(f(g(a)))",
			func(a *Argument, law, folded, holds Fact) {
				a.Do(Simp(Fwd(law), Fwd(folded)))
				a.Show("the rewritten goal is the fact", By(holds))
			})
		require.True(t, sec != nil && sec.Proved())
	})
	t.Run("the hypothesis alone does not reach the reduced side", func(t *testing.T) {
		ctx := NewScript(makeStepTestEnv())
		mustPanicContaining(t, "no rule fired", func() {
			ctx.Theorem(binders+"(∀x:num. g(x) = h(x)) ⇒ f(g(a)) = n ⇒ P(n) ⇒ P(f(h(a)))",
				func(a *Argument, f, g, h *ext.Expr[natFun], x, n *ext.Expr[ext.Nat], P *ext.Expr[natSet], law, folded, holds Fact) {
					a.Do(Simp(Fwd(folded)))
				})
		})
	})
}
