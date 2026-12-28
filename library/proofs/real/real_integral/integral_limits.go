// integral_limits.go — integrals of a family of functions that vanish away from the zeros of a
// function at the ends of the interval: bounded by B, and zero wherever r·|g| reaches B, their
// integrals tend to zero as r grows.

package real_integral

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/real/real_continuous"
	"github.com/euc-ai/xugo/library/proofs/real/real_function_limits"
	"github.com/euc-ai/xugo/library/registry"
)

// IntegralLimitOffEnds — let g be continuous on ⟦a, b⟧ and nonzero inside it, and for r > 0 let
// φ(r) be continuous on ⟦a, b⟧, bounded by B, and zero at every inner point where r·|g| ≥ B. Then
// the integrals of φ(r) over ⟦a, b⟧ tend to zero as r → +∞. Given ε, two strips of width δ at the
// ends weigh at most 2Bδ < ε; on the compact middle interval |g| has a positive least value m,
// and once r > B/m the function φ(r) vanishes there.
var IntegralLimitOffEnds = integralLimitOffEndsThm{family.Add(registry.ProofEntry{
	Name: "IntegralLimitOffEnds",
	Key:  "prop_8449ead07b8da3d7",
	Build: family.Sections(Statement{
		Binders: "∀a b B:real. ∀g:(real → real). ∀φ:(real → real → real).",
		Hypotheses: []string{
			"a < b",
			"real_continuous_on(⟦a, b⟧, g)",
			"∀t:real. a < t ∧ t < b ⇒ g(t) ≠ &0",
			"∀r:real. &0 < r ⇒ real_continuous_on(⟦a, b⟧, φ(r))",
			"∀r t:real. &0 < r ∧ a ≤ t ∧ t ≤ b ⇒ |φ(r, t)| ≤ B",
			"∀r t:real. &0 < r ∧ a < t ∧ t < b ∧ B ≤ r * |g(t)| ⇒ φ(r, t) = &0",
		},
		Conclusion: "(λr:real. real_integral(φ(r), a, b)) ⟶ &0 (at +∞)",
	}, func(ctx *Script, headline string) *GoalStackNode {
		// A continuous function bounded by B on ⟦a, b⟧ and zero on ⟦c, d⟧ has integral at most B
		// times the length of the two end pieces.
		vanishing := ctx.Lemma(Statement{
			Binders: "∀f:(real → real). ∀a b c d B:real.",
			Hypotheses: []string{
				"real_continuous_on(⟦a, b⟧, f)",
				"a ≤ c",
				"c ≤ d",
				"d ≤ b",
				"∀x:real. a ≤ x ∧ x ≤ b ⇒ |f(x)| ≤ B",
				"∀x:real. c ≤ x ∧ x ≤ d ⇒ f(x) = &0",
			},
			Conclusion: "|real_integral(f, a, b)| ≤ B * (c - a + (b - d))",
		}, func(
			arg *Argument,
			f *Arrow[Real, Real],
			a, b, c, d, B *Expr[Real],
			continuous, ac, cd, db, bounded, zero Fact,
		) {
			ends := arg.Have(
				"c lies below b and d above a",
				"c ≤ b ∧ a ≤ d",
				ByArith(ac, cd, db))
			leftBound := arg.Have(
				"f is bounded by B on ⟦a, c⟧",
				"∀x:real. a ≤ x ∧ x ≤ c ⇒ |f(x)| ≤ B",
				ByArith(bounded, cd, db))
			rightBound := arg.Have(
				"and on ⟦d, b⟧",
				"∀x:real. d ≤ x ∧ x ≤ b ⇒ |f(x)| ≤ B",
				ByArith(bounded, ac, cd))
			middleBound := arg.Have(
				"and by zero on ⟦c, d⟧",
				"∀x:real. c ≤ x ∧ x ≤ d ⇒ |f(x)| ≤ &0",
				Derive(func(inner *Argument) {
					x := inner.FixAs[Real]("x")
					in := inner.Assume()
					inner.Show(
						"f vanishes there",
						ByArith(zero.At(x), in))
				}))
			left := arg.Have(
				"the integral over ⟦a, c⟧ is at most B(c − a) in size",
				"|real_integral(f, a, c)| ≤ B * (c - a)",
				ByArith(
					continuous,
					ac,
					ends,
					leftBound,
					SubintervalHasIntegral.At(f, a, b, a, c),
					HasIntegralBound.At(f, a, c, arg.TermAs[Real]("real_integral(f, a, c)"), B)))
			middle := arg.Have(
				"the integral over ⟦c, d⟧ is zero",
				"real_integral(f, c, d) = &0",
				ByArith(
					continuous,
					ac,
					cd,
					db,
					middleBound,
					SubintervalHasIntegral.At(f, a, b, c, d),
					HasIntegralBound.At(
						f, c, d, arg.TermAs[Real]("real_integral(f, c, d)"), arg.TermAs[Real]("&0"))))
			right := arg.Have(
				"the integral over ⟦d, b⟧ is at most B(b − d) in size",
				"|real_integral(f, d, b)| ≤ B * (b - d)",
				ByArith(
					continuous,
					db,
					ends,
					rightBound,
					SubintervalHasIntegral.At(f, a, b, d, b),
					HasIntegralBound.At(f, d, b, arg.TermAs[Real]("real_integral(f, d, b)"), B)))
			arg.Show(
				"the integral over ⟦a, b⟧ is the sum of the three",
				ByArith(
					continuous,
					ac,
					cd,
					db,
					ends,
					left,
					middle,
					right,
					IntegralAdditive.At(f, a, b, a, c, d),
					IntegralAdditive.At(f, a, b, a, d, b)))
		})
		return ctx.Theorem(headline, func(
			arg *Argument,
			a, b, B *Expr[Real],
			g *Arrow[Real, Real],
			φ *Arrow2[Real, Real, Real],
			ordered, continuousG, apart, continuousφ, bounded, zero Fact,
		) {
			nonneg := arg.Have(
				"B bounds an absolute value, so it is not negative",
				"&0 ≤ B",
				ByArith(ordered, bounded.At(arg.TermAs[Real]("&1"), a)))
			near := arg.Have(
				"for every positive ε, past some bound the integral of φ(r) lies within ε of zero",
				"∀ε:real. &0 < ε ⇒ ∃R:real. ∀r:real. R < r ⇒ |real_integral(φ(r), a, b) - &0| < ε",
				Derive(func(inner *Argument) {
					inner.FixAs[Real]("ε")
					pos := inner.Assume()
					_, δDef := inner.LetAs[Real]("δ", "min((b - a) / &4, ε / (&4 * (B + &1)))")
					sizes := inner.Have(
						"the strips of width δ at the two ends leave a middle interval and weigh less than ε",
						"&0 < δ ∧ a + δ ≤ b - δ ∧ B * (a + δ - a + (b - (b - δ))) < ε",
						ByArith(δDef, ordered, pos, nonneg))
					whole := inner.TermAs[Set[Real]]("⟦a, b⟧")
					low := inner.TermAs[Real]("a + δ")
					high := inner.TermAs[Real]("b - δ")
					pointwise := inner.Have(
						"each point of the middle interval lies in ⟦a, b⟧",
						"∀z:real. a + δ ≤ z ∧ z ≤ b - δ ⇒ a ≤ z ∧ z ≤ b",
						ByArith(sizes))
					inside := inner.Have(
						"so the middle interval lies inside ⟦a, b⟧",
						"⟦a + δ, b - δ⟧ ⊆ ⟦a, b⟧",
						BySets(pointwise))
					size := inner.TermAs[Fun[Real, Real]]("λt:real. |g(t)|")
					sizeContinuous := inner.Have(
						"|g| is continuous on the middle interval",
						"real_continuous_on(⟦a + δ, b - δ⟧, λt:real. |g(t)|)",
						By(
							continuousG,
							inside,
							real_continuous.ContinuousOnAbs.At(g, whole),
							real_continuous.ContinuousOnSubset.At(size, whole, inner.TermAs[Set[Real]]("⟦a + δ, b - δ⟧"))))
					x, least := inner.ObtainAs[Real](
						"on that compact interval |g| attains its least value at some x₀",
						"∃x:real. a + δ ≤ x ∧ x ≤ b - δ ∧ (∀y:real. a + δ ≤ y ∧ y ≤ b - δ ⇒ |g(x)| ≤ |g(y)|)",
						By(sizes, sizeContinuous, real_continuous.ExtremeValueMin.At(size, low, high)),
						Named("x₀"))
					placed := inner.Conjuncts(
						least,
						"x₀ is at least a + δ",
						"x₀ is at most b − δ",
						"|g| is least at x₀")
					positive := inner.Have(
						"x₀ lies strictly inside ⟦a, b⟧, where g does not vanish",
						"&0 < |g(x₀)|",
						ByArith(sizes, placed[0], placed[1], apart.At(x)))
					inner.Take(inner.TermAs[Real]("B / |g(x₀)|"))
					inner.Show(
						"past B/|g(x₀)| the function φ(r) vanishes on the middle interval, leaving the two strips",
						Derive(func(far *Argument) {
							r := far.FixAs[Real]("r")
							past := far.Assume()
							rPositive := far.Have(
								"r is positive",
								"&0 < r",
								ByArith(past, positive, nonneg))
							vanishes := far.Have(
								"on the middle interval r·|g| is at least r·|g(x₀)| > B, so φ(r) vanishes there",
								"∀t:real. a + δ ≤ t ∧ t ≤ b - δ ⇒ φ(r, t) = &0",
								Derive(func(point *Argument) {
									t := point.FixAs[Real]("t")
									in := point.Assume()
									reaches := point.Have(
										"r·|g(t)| reaches B",
										"B ≤ r * |g(t)|",
										ByArith(in, placed[2].At(t), positive, past, nonneg))
									point.Show(
										"t lies strictly inside ⟦a, b⟧",
										ByArith(rPositive, reaches, in, sizes, zero.At(r, t)))
								}))
							boundedR := far.Have(
								"φ(r) is bounded by B on ⟦a, b⟧",
								"∀x:real. a ≤ x ∧ x ≤ b ⇒ |φ(r, x)| ≤ B",
								Derive(func(point *Argument) {
									y := point.FixAs[Real]("x")
									in := point.Assume()
									point.Show(
										"as for every positive r",
										ByArith(rPositive, in, bounded.At(r, y)))
								}))
							far.Show(
								"so the integral is at most the weight of the two strips, below ε",
								ByArith(
									sizes,
									rPositive,
									continuousφ.At(r),
									boundedR,
									vanishes,
									At(vanishing, far.TermAs[Fun[Real, Real]]("φ(r)"), a, b, low, high, B)))
						}))
				}))
			arg.Show(
				"which is the limit at +∞",
				By(near, real_function_limits.RealLimitAtPosInfinityDef))
		})
	}),
})}
