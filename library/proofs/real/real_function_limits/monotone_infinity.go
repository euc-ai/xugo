// monotone_infinity.go — limits at +∞ of a function that does not increase on a
// half-line (a, ∞): bounded below there it has a limit, the infimum of its values, and
// whatever its limit, the limit lies below every value it takes on the half-line.

package real_function_limits

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/real/real_sgn_abs"
	"github.com/euc-ai/xugo/library/proofs/real/real_sup_inf"
	"github.com/euc-ai/xugo/library/registry"
)

// DecreasingLimitAtPosInfinity — a function that does not increase on (a, ∞) and is bounded
// below there has a limit at +∞: the infimum l of its values, since a value f(M) below l + ε
// keeps every f(x) with x > M between l and l + ε.
var DecreasingLimitAtPosInfinity = decreasingLimitAtPosInfinityThm{family.Add(registry.ProofEntry{
	Name: "DecreasingLimitAtPosInfinity",
	Key:  "prop_9e6615e224ef5d8e",
	Build: family.Theorem(Statement{
		Binders: "∀f:(real → real). ∀a b:real.",
		Hypotheses: []string{
			"∀x y:real. a < x ∧ x ≤ y ⇒ f(y) ≤ f(x)",
			"∀x:real. a < x ⇒ b ≤ f(x)",
		},
		Conclusion: "∃l:real. f ⟶ l (at +∞)",
		Abbrev: Abbrev{
			{Name: "values", Text: "{z:real | ∃x:real. a < x ∧ z = f(x)}"},
		},
	}, func(arg *Argument, f *Arrow[Real, Real], a, b *Expr[Real], decreasing, bounded Fact) {
		values := arg.TermAs[Set[Real]]("«values»")
		past := arg.Have(
			"a + 1 lies past a",
			"a < a + &1",
			ByArith())
		inhabited := arg.Have(
			"f(a + 1) is one of the values, so they are not empty",
			"«values» ≠ ∅",
			BySets(past))
		floor := arg.Have(
			"b bounds every value from below",
			"∃c:real. ∀z:real. z ∈ «values» ⇒ c ≤ z",
			Witness(b),
			BySets(bounded))
		l, infimum := arg.ObtainAs[Real](
			"the values have an infimum l",
			"∃l:real. real_has_inf(«values», l)",
			By(inhabited, floor, real_sup_inf.HasInfExists.At(values)))
		lower := arg.Have(
			"l is below every value",
			"∀x:real. a < x ⇒ l ≤ f(x)",
			Derive(func(c *Argument) {
				x := c.FixAs[Real]("x")
				inside := c.Assume()
				value := c.Have(
					"f(x) is one of the values",
					"f(x) ∈ «values»",
					BySets(inside))
				c.Show(
					"an infimum bounds its set from below",
					By(infimum, value, real_sup_inf.HasInfLowerBound.At(values, l, f.Apply(x))))
			}))
		arg.Take(l)
		arg.Show(
			"l is the limit: past a value f(M) below l + ε every value lies between l and l + ε",
			Unfold(RealLimitAtPosInfinityDef),
			Derive(func(c *Argument) {
				c.FixAs[Real]("ε")
				positive := c.Assume()
				below := c.Have(
					"some value lies below l + ε, which lies above l, since l is the greatest lower bound",
					"∃z:real. z ∈ «values» ∧ z < l + ε",
					ByArith(infimum, positive, real_sup_inf.HasInfApproach.At(values, l, c.TermAs[Real]("l + ε"))))
				M, witness := c.ObtainAs[Real](
					"it is the value f(M) at some M > a",
					"∃M:real. a < M ∧ f(M) < l + ε",
					BySets(below))
				c.Take(M)
				x := c.FixAs[Real]("x")
				pastM := c.Assume()
				c.Show(
					"l ≤ f(x) ≤ f(M) < l + ε, as x lies past M > a and f does not increase",
					ByArith(
						lower.At(x),
						decreasing.At(M, x),
						witness,
						pastM,
						real_sgn_abs.RealAbsDef.At(c.TermAs[Real]("f(x) - l"))))
			}))
	}),
})}

// DecreasingAboveLimitAtPosInfinity — a function that does not increase on (a, ∞) stays above
// its limit at +∞: were f(r) below the limit l at some r > a, the values past r would stay at or
// below f(r), never coming within l − f(r) of l.
var DecreasingAboveLimitAtPosInfinity = decreasingAboveLimitAtPosInfinityThm{family.Add(registry.ProofEntry{
	Name: "DecreasingAboveLimitAtPosInfinity",
	Key:  "prop_51d440c9c3250e1f",
	Build: family.Theorem(Statement{
		Binders: "∀f:(real → real). ∀a l r:real.",
		Hypotheses: []string{
			"∀x y:real. a < x ∧ x ≤ y ⇒ f(y) ≤ f(x)",
			"f ⟶ l (at +∞)",
			"a < r",
		},
		Conclusion: "l ≤ f(r)",
	}, func(arg *Argument, f *Arrow[Real, Real], a, l, r *Expr[Real], decreasing, limit, inside Fact) {
		below := arg.SupposeNot()
		approach := arg.Unfolded(limit, RealLimitAtPosInfinityDef)
		_, near := arg.ObtainAs[Real](
			"past some M the values of f lie within l − f(r) of l, a positive distance",
			"∃M:real. ∀x:real. M < x ⇒ |f(x) - l| < l - f(r)",
			ByArith(below, approach.At(arg.TermAs[Real]("l - f(r)"))))
		past := arg.TermAs[Real]("|M| + |r| + &1")
		arg.Show(
			"at a point past M and r the value is at most f(r) < l, yet within l − f(r) of l",
			ByArith(below, decreasing.At(r, past), near.At(past), inside))
	}),
})}
