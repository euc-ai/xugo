// sector_width.go — the width of a finite set in a sector read as an integral: over the arc of the
// directions of the sector's slopes the support of the set integrates to twice its width there; and
// the width of a single point scales with the point.

package plane_sector

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/analysis/finite_polyhedra"
	"github.com/euc-ai/xugo/library/proofs/measure/product_coordinates/polar_coordinates"
	"github.com/euc-ai/xugo/library/proofs/real/real_continuous"
	"github.com/euc-ai/xugo/library/proofs/real/real_derivative"
	"github.com/euc-ai/xugo/library/proofs/real/real_integral"
	"github.com/euc-ai/xugo/library/proofs/real/real_inverse_trigonometry"
	"github.com/euc-ai/xugo/library/proofs/real/real_sqrt"
	"github.com/euc-ai/xugo/library/proofs/real/real_trigonometry"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/set_algebra"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_mean_width"
	"github.com/euc-ai/xugo/library/registry"
)

// ArcSectorWidth — the integral of the support of a finite nonempty set over the arc of angles
// from π/2 − arctan(snd(I)) to π/2 − arctan(fst(I)), the directions of the slopes of the sector,
// is twice the width of the set in the sector. The substitution t = π/2 − arctan(s), of rate
// −1/(1 + s²), turns the integral over the arc into one over the slopes; the direction of angle
// π/2 − arctan(s) is the slope direction (s, 1) scaled by 1/√(1 + s²), where the support is that
// in the slope direction divided by √(1 + s²), so the integrand over the slopes is −2 times the
// integrand of the width, which is continuous (SectorWidthIntegrandContinuous).
var ArcSectorWidth = arcSectorWidthThm{family.Add(registry.ProofEntry{
	Name: "ArcSectorWidth",
	Key:  "prop_ea5bb47144654962",
	Build: family.Theorem(Statement{
		Binders: "∀I:prod(real, real). ∀S:set(num → real).",
		Hypotheses: []string{
			"fst(I) < snd(I)",
			"finite(S)",
			"S ≠ ∅",
		},
		Conclusion: "real_integral(«support», π / &2 - arctan(snd(I)), π / &2 - arctan(fst(I))) = " +
			"&2 * sector_width(I, S)",
		Abbrev: Abbrev{
			{Name: "support", Text: "λt:real. plane_support(S, polar_direction(t))"},
		},
	}, func(
		a *Argument,
		I *Expr[Prod[Real, Real]],
		S *Expr[Set[Fun[Nat, Real]]],
		ordered, finite, inhabited Fact,
	) {
		low := a.TermAs[Real]("fst(I)")
		high := a.TermAs[Real]("snd(I)")
		support := a.TermAs[Fun[Real, Real]]("«support»")
		angle := a.TermAs[Fun[Real, Real]]("λs:real. π / &2 - arctan(s)")
		rate := a.TermAs[Fun[Real, Real]]("λs:real. -real_inv(&1 + s * s)")
		line := a.TermAs[Set[Real]]("𝕌")
		slopes := a.TermAs[Set[Real]]("⟦fst(I), snd(I)⟧")
		arcStart := a.TermAs[Real]("π / &2 - arctan(snd(I))")
		arcEnd := a.TermAs[Real]("π / &2 - arctan(fst(I))")
		continuous := a.Have(
			"the support is continuous along the circle of directions",
			"real_continuous_on(𝕌, «support»)",
			By(finite, inhabited, At(tensor_mean_width.PlaneSupportContinuous, S)))
		arcOrdered := a.Have(
			"arctan is increasing, so the arc runs from the angle of snd(I) up to that of fst(I)",
			"fst(I) ≤ snd(I) ∧ π / &2 - arctan(snd(I)) ≤ π / &2 - arctan(fst(I))",
			ByArith(ordered, At(real_inverse_trigonometry.ArctanStrictlyIncreasing, low, high)))
		turning := a.Have(
			"t = π/2 − arctan(s) turns at the rate −1/(1 + s²) and stays strictly between 0 and π",
			"∀s:real. "+
				"    real_derivative_at(λs:real. π / &2 - arctan(s), s, -real_inv(&1 + s * s)) ∧ "+
				"    &0 < π / &2 - arctan(s) ∧ "+
				"    π / &2 - arctan(s) < π",
			Derive(func(b *Argument) {
				s := b.FixAs[Real]("s")
				b.Show(
					"π/2 is constant and arctan has derivative 1/(1 + "+
						"s²); arctan(s) lies strictly between −π/2 and π/2",
					ByArith(
						real_derivative.DerivativeSub.At(
							b.TermAs[Fun[Real, Real]]("λs:real. π / &2"),
							b.TermAs[Fun[Real, Real]]("real_arctan"),
							s,
							b.TermAs[Real]("&0"),
							b.TermAs[Real]("real_inv(&1 + s ^ 2)")),
						real_derivative.DerivativeConst.At(b.TermAs[Real]("π / &2"), s),
						real_inverse_trigonometry.ArctanDerivative.At(s),
						real_inverse_trigonometry.ArctanBounds.At(s)))
			}))
		inverseRate := a.TermAs[Fun[Real, Real]]("λs:real. real_inv(&1 + s * s)")
		oneAddSquare := a.TermAs[Fun[Real, Real]]("λs:real. &1 + s * s")
		square := a.TermAs[Fun[Real, Real]]("λs:real. s * s")
		identity := a.TermAs[Fun[Real, Real]]("λs:real. s")
		nonzero := a.Have(
			"1 + s² is never zero",
			"∀x:real. x ∈ ⟦fst(I), snd(I)⟧ ⇒ &1 + x * x ≠ &0",
			Derive(func(b *Argument) {
				b.FixAs[Real]("x")
				b.Assume()
				b.Show(
					"it is at least one",
					ByArith())
			}))
		rateContinuous := a.Have(
			"the rate −1/(1 + s²) is continuous on the slopes",
			"real_continuous_on(⟦fst(I), snd(I)⟧, λs:real. -real_inv(&1 + s * s))",
			By(
				nonzero,
				real_continuous.ContinuousOnId.At(slopes),
				real_continuous.ContinuousOnMul.At(identity, identity, slopes),
				real_continuous.ContinuousOnConst.At(a.TermAs[Real]("&1"), slopes),
				real_continuous.ContinuousOnAdd.At(a.TermAs[Fun[Real, Real]]("λs:real. &1"), square, slopes),
				real_continuous.ContinuousOnInv.At(oneAddSquare, slopes),
				real_continuous.ContinuousOnNeg.At(inverseRate, slopes)))
		halfTurn := a.TermAs[Set[Real]]("⟦&0, π⟧")
		arcContinuous := a.Have(
			"the support is continuous on ⟦0, π⟧, where the angles lie",
			"real_continuous_on(⟦&0, π⟧, «support»)",
			By(
				continuous,
				set_order.SubsetUniv.At(halfTurn),
				real_continuous.ContinuousOnSubset.At(support, line, halfTurn)))
		substituted := a.Have(
			"substituting t = π/2 − arctan(s) turns the integral over the slopes into one over the arc",
			"real_integral( "+
				"    λs:real. plane_support(S, polar_direction(π / &2 - arctan(s))) * -real_inv(&1 + s * s), "+
				"    fst(I), "+
				"    snd(I)) = "+
				"real_integral(«support», π / &2 - arctan(fst(I)), π / &2 - arctan(snd(I)))",
			By(
				arcOrdered,
				turning,
				rateContinuous,
				arcContinuous,
				real_integral.IntegralSubstitution.At(
					support, angle, rate, low, high, a.TermAs[Real]("&0"), a.TermAs[Real]("π"))))
		arc := a.TermAs[Set[Real]]("⟦π / &2 - arctan(snd(I)), π / &2 - arctan(fst(I))⟧")
		reversed := a.Have(
			"run the other way, the arc integral changes sign",
			"real_integral(«support», π / &2 - arctan(fst(I)), π / &2 - arctan(snd(I))) = "+
				"-real_integral(«support», π / &2 - arctan(snd(I)), π / &2 - arctan(fst(I)))",
			By(
				arcOrdered,
				continuous,
				set_order.SubsetUniv.At(arc),
				real_continuous.ContinuousOnSubset.At(support, line, arc),
				real_integral.ContinuousHasIntegral.At(support, arcStart, arcEnd),
				real_integral.IntegralReverse.At(
					support,
					arcStart,
					arcEnd,
					a.TermAs[Real]("real_integral(«support», π / &2 - arctan(snd(I)), π / &2 - arctan(fst(I)))"))))
		direction := a.Have(
			"in the direction of angle π/2 − arctan(s) the "+
				"support is that in the slope direction over √(1 + s²)",
			"∀s:real. "+
				"    plane_support(S, polar_direction(π / &2 - arctan(s))) = "+
				"    &1 / real_sqrt(&1 + s ^ 2) * plane_support(S, slope_direction(s))",
			Derive(func(b *Argument) {
				b.FixAs[Real]("s")
				pointed := b.Have(
					"the direction of angle π/2 − arctan(s) is (sin(arctan(s)), "+
						"cos(arctan(s))), the slope direction scaled by 1/√(1 + s²)",
					"polar_direction(π / &2 - arctan(s)) = "+
						"(λk:num. &1 / real_sqrt(&1 + s ^ 2) * slope_direction(s, k))",
					Funext(),
					Simp(
						Fwd(polar_coordinates.PolarDirectionDef),
						Fwd(SlopeDirectionDef),
						Fwd(real_trigonometry.CosSubHalfPi),
						Fwd(real_trigonometry.SinSubHalfPi),
						Fwd(real_inverse_trigonometry.CosArctan),
						Fwd(real_inverse_trigonometry.SinArctan)),
					ByArith())
				scale := b.TermAs[Real]("&1 / real_sqrt(&1 + s ^ 2)")
				nonneg := b.Have(
					"the scale is positive",
					"&0 ≤ &1 / real_sqrt(&1 + s ^ 2)",
					ByArith(real_sqrt.SqrtPos.At(b.TermAs[Real]("&1 + s ^ 2"))))
				b.Show(
					"a positive scale of the direction scales the support",
					pointed.Rw(),
					By(
						finite,
						inhabited,
						nonneg,
						At(
							tensor_mean_width.PlaneSupportDirectionScale,
							S,
							scale,
							b.TermAs[Fun[Nat, Real]]("slope_direction(s)"))))
			}))
		widthIntegrand := a.TermAs[Fun[Real, Real]](
			"λs:real. plane_support(S, slope_direction(s)) / (&2 * (&1 + s ^ 2) * real_sqrt(&1 + s ^ 2))")
		pointwise := a.Have(
			"the substituted integrand is −2 times the integrand of the width",
			"∀x:real. "+
				"    plane_support(S, polar_direction(π / &2 - arctan(x))) * -real_inv(&1 + x * x) = "+
				"    -&2 * (plane_support(S, slope_direction(x)) / (&2 * (&1 + x ^ 2) * real_sqrt(&1 + x ^ 2)))",
			Derive(func(b *Argument) {
				x := b.FixAs[Real]("x")
				b.Show(
					"read the support at the angle of x by the direction of the slope",
					ByArith(direction.At(x), real_sqrt.SqrtPos.At(b.TermAs[Real]("&1 + x ^ 2"))))
			}))
		congruent := a.Have(
			"so the two integrals over the slopes agree",
			"real_integral( "+
				"    λs:real. plane_support(S, polar_direction(π / &2 - arctan(s))) * -real_inv(&1 + s * s), "+
				"    fst(I), "+
				"    snd(I)) = "+
				"real_integral(λs:real. "+
				"        -&2 * "+
				"        (plane_support(S, slope_direction(s)) / (&2 * (&1 + s ^ 2) * real_sqrt(&1 + s ^ 2))), "+
				"    fst(I), "+
				"    snd(I))",
			By(
				pointwise,
				real_integral.IntegralCongruence.At(
					a.TermAs[Fun[Real, Real]](
						"λs:real. plane_support(S, polar_direction(π / &2 - arctan(s))) * -real_inv(&1 + s * s)"),
					a.TermAs[Fun[Real, Real]](
						"λs:real. "+
							"    -&2 * (plane_support(S, slope_direction(s)) / (&2 * (&1 + s ^ 2) * real_sqrt(&1 + s ^ 2)))"),
					low,
					high)))
		integrandContinuous := a.Have(
			"the integrand of the width is continuous on the slopes",
			"real_continuous_on(⟦fst(I), snd(I)⟧, "+
				"    λs:real. plane_support(S, slope_direction(s)) / (&2 * (&1 + s ^ 2) * real_sqrt(&1 + s ^ 2)))",
			By(
				finite,
				inhabited,
				SectorWidthIntegrandContinuous.At(S),
				set_order.SubsetUniv.At(slopes),
				real_continuous.ContinuousOnSubset.At(widthIntegrand, line, slopes)))
		scaled := a.Have(
			"so it has an integral, and the integral of −2 times it is −2 times the width",
			"real_integral(λs:real. "+
				"        -&2 * "+
				"        (plane_support(S, slope_direction(s)) / (&2 * (&1 + s ^ 2) * real_sqrt(&1 + s ^ 2))), "+
				"    fst(I), "+
				"    snd(I)) = "+
				"-&2 * sector_width(I, S)",
			By(
				arcOrdered,
				integrandContinuous,
				SectorWidthDef.At(I, S),
				real_integral.ContinuousHasIntegral.At(widthIntegrand, low, high),
				real_integral.RiemannIntegralScale.At(
					widthIntegrand, low, high, a.TermAs[Real]("sector_width(I, S)"), a.TermAs[Real]("-&2"))))
		a.Show(
			"the integral over the slopes is −2 times the width and minus the arc integral",
			ByArith(congruent, scaled, substituted, reversed))
	}),
})}

// SectorWidthPointScale — the width of a single point in a sector scales with the point: the
// width of t·v is t times the width of v. The support of one point is its inner product with the
// direction (PointSupport), which scales with the point, so the integrand of the width at t·v is t
// times the integrand at v; a single point is a finite nonempty set, so that integrand is
// continuous (SectorWidthIntegrandContinuous) and has an integral over the sector, and the
// integral of t times it is t times its integral.
var SectorWidthPointScale = sectorWidthPointScaleThm{family.Add(registry.ProofEntry{
	Name: "SectorWidthPointScale",
	Key:  "prop_38a3a2c65fa1af89",
	Build: family.Theorem(Statement{
		Binders:    "∀I:prod(real, real). ∀t:real. ∀v:(num → real).",
		Hypotheses: []string{"fst(I) ≤ snd(I)"},
		Conclusion: "sector_width(I, {λk:num. t * v(k)}) = t * sector_width(I, {v})",
		Abbrev: Abbrev{
			// The denominator of the angular mass at the slope s, and the integrand of the width of {v}.
			{Name: "denominator", Text: "λs:real. &2 * (&1 + s ^ 2) * real_sqrt(&1 + s ^ 2)"},
			{Name: "integrand", Text: "λs:real. plane_support({v}, slope_direction(s)) / «denominator»(s)"},
		},
	}, func(
		a *Argument,
		I *Expr[Prod[Real, Real]],
		t *Expr[Real],
		v *Arrow[Nat, Real],
		ordered Fact,
	) {
		scaled := a.Have(
			"the integrand at t·v is t times the integrand at v, the support of a point scaling with it",
			"∀s:real. "+
				"    plane_support({λk:num. t * v(k)}, slope_direction(s)) / «denominator»(s) = "+
				"    t * (plane_support({v}, slope_direction(s)) / «denominator»(s))",
			Derive(func(b *Argument) {
				b.FixAs[Real]("s")
				direction := b.TermAs[Fun[Nat, Real]]("slope_direction(s)")
				b.Show(
					"the inner product of t·v is t times that of v",
					ByArith(
						finite_polyhedra.PointSupport.At(b.TermAs[Fun[Nat, Real]]("λk:num. t * v(k)"), direction),
						finite_polyhedra.PointSupport.At(v, direction),
						real_sqrt.SqrtPos.At(b.TermAs[Real]("&1 + s ^ 2")),
						tensor_mean_width.PlaneDotScale.At(t, v, direction)))
			}))
		integrand := a.TermAs[Fun[Real, Real]]("«integrand»")
		low := a.TermAs[Real]("fst(I)")
		high := a.TermAs[Real]("snd(I)")
		slopes := a.TermAs[Set[Real]]("⟦fst(I), snd(I)⟧")
		continuous := a.Have(
			"a single point is a finite nonempty set, so the integrand at v is continuous on the sector",
			"real_continuous_on(⟦fst(I), snd(I)⟧, «integrand»)",
			By(
				finite_set.FiniteSing.At(v),
				set_algebra.InsertNotEmpty.At(a.TermAs[Set[Fun[Nat, Real]]]("∅⟨A:num → real⟩"), v),
				SectorWidthIntegrandContinuous.At(a.TermAs[Set[Fun[Nat, Real]]]("{v}")),
				set_order.SubsetUniv.At(slopes),
				real_continuous.ContinuousOnSubset.At(integrand, a.TermAs[Set[Real]]("𝕌"), slopes)))
		a.Show(
			"a continuous integrand has an integral over the sector, and t times it integrates to t times it",
			Unfold(SectorWidthDef),
			By(
				scaled,
				continuous,
				ordered,
				real_integral.ContinuousHasIntegral.At(integrand, low, high),
				real_integral.RiemannIntegralScale.At(
					integrand,
					low,
					high,
					a.TermAs[Real]("real_integral(«integrand», fst(I), snd(I))"),
					t),
				real_integral.IntegralCongruence.At(
					a.TermAs[Fun[Real, Real]](
						"λs:real. plane_support({λk:num. t * v(k)}, slope_direction(s)) / «denominator»(s)"),
					a.TermAs[Fun[Real, Real]](
						"λs:real. t * (plane_support({v}, slope_direction(s)) / «denominator»(s))"),
					low,
					high)))
	}),
})}
