package product_coordinates

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/measure/density_measure"
	"github.com/euc-ai/xugo/library/proofs/measure/measurable_function"
	"github.com/euc-ai/xugo/library/proofs/measure/measure_integral"
	"github.com/euc-ai/xugo/library/proofs/measure/measure_space"
	"github.com/euc-ai/xugo/library/proofs/measure/nonneg_integral"
	"github.com/euc-ai/xugo/library/proofs/real/tower/real_construction"
	"github.com/euc-ai/xugo/library/proofs/sets/measurable_space"
)

// positiveWeightedIntegral transfers the weighted event identity to real
// integrable functions by absorbing the positive weight in the source measure.
func positiveWeightedIntegral(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀Ω:set(A). " +
			"∀S:set(set(A)). " +
			"∀μ:(set(A) → extended_nonneg_real). " +
			"∀V:set(B). " +
			"∀T:set(set(B)). " +
			"∀ν:(set(B) → extended_nonneg_real). " +
			"∀φ:(A → B). " +
			"∀c:real. " +
			"∀h:(B → real).",
		Hypotheses: []string{
			"measure_on(Ω, S, μ)",
			"measure_on(V, T, ν)",
			"measurable_map(Ω, S, V, T, φ)",
			"&0 < c",
			"∀E:set(B). E ∈ T ⇒ extended_of_real(c) * μ(preimage_on(Ω, φ, E)) = ν(E)",
			"real_integrable(V, T, ν, h)",
		},
		Conclusion: "real_integrable(Ω, S, μ, λx:A. h(φ(x))) ∧ " +
			"c * measure_integral(Ω, S, μ, λx:A. h(φ(x))) = measure_integral(V, T, ν, h)",
	}, func(a *Argument, Ω *Expr[Set[A]], S *Expr[Set[Set[A]]], μ *Arrow[Set[A], ExtendedNonnegReal],
		V *Expr[Set[B]], T *Expr[Set[Set[B]]], ν *Arrow[Set[B], ExtendedNonnegReal],
		φ *Arrow[A, B], c *Expr[Real], h *Arrow[B, Real],
		source, target, measurable, positive, masses, integrable Fact) {
		weight := a.TermAs[ExtendedNonnegReal]("extended_of_real(c)")
		density := a.TermAs[Fun[A, ExtendedNonnegReal]]("λx:A. extended_of_real(c)")
		realWeight := a.TermAs[Fun[A, Real]]("λx:A. c")
		weighted := a.TermAs[Fun[Set[A], ExtendedNonnegReal]]("«scaledMeasure»(Ω, S, μ, c)")
		pulled := a.TermAs[Fun[A, Real]]("λx:A. h(φ(x))")
		scaled := a.TermAs[Fun[A, Real]]("λx:A. c * h(φ(x))")
		sourceSigma := a.Have(
			"the source events form a sigma algebra",
			"sigma_algebra_on(Ω, S)",
			By(source, measure_space.MeasureSigmaAlgebra.At(Ω, S, μ)))
		weightMeasurable := a.Have(
			"the constant weight is measurable",
			"real_measurable(Ω, S, λx:A. c)",
			By(sourceSigma, measurable_function.RealMeasurableConst.At(Ω, S, c)))
		weightedMeasure := a.Have(
			"the nonnegative density gives a source measure",
			"measure_on(Ω, S, «scaledMeasure»(Ω, S, μ, c))",
			By(
				source,
				sourceSigma,
				weightMeasurable,
				measurable_function.ExtendedMeasurableOfReal.At(Ω, S, realWeight),
				density_measure.DensityMeasure.At(Ω, S, μ, density)))
		preserves := a.Have(
			"φ carries the weighted source measure to ν",
			"measure_preserving(Ω, S, «scaledMeasure»(Ω, S, μ, c), V, T, ν, φ)",
			Unfold(measure_space.MeasurePreservingDef),
			SplitConj(
				Case(
					"φ is measurable",
					By(measurable)),
				Case(
					"the weighted source measure gives the target mass to every preimage",
					Derive(func(b *Argument) {
						E := b.FixAs[Set[B]]("E")
						inTarget := b.Assume()
						preimage := b.TermAs[Set[A]]("preimage_on(Ω, φ, E)")
						inSource := b.Have(
							"the preimage is measurable in the source",
							"preimage_on(Ω, φ, E) ∈ S",
							By(measurable, inTarget, measurable_space.MeasurableMapDef.At(Ω, S, V, T, φ)))
						b.Show(
							"a constant density scales the preimage mass",
							By(
								inTarget,
								inSource,
								source,
								masses.At(E),
								density_measure.DensityMeasureDef.At(Ω, S, μ, density, preimage),
								nonneg_integral.NonnegIntegralIndicator.At(Ω, S, μ, preimage, weight)))
					}))))
		hMeasurable := a.Have(
			"the target integrand is measurable",
			"real_measurable(V, T, h)",
			By(integrable, measure_integral.RealIntegrableDef.At(V, T, ν, h)))
		weightedPullback := a.Conjuncts(
			GroupPremises(weightedMeasure, target, preserves, hMeasurable,
				measure_integral.RealIntegralPushforward.At(Ω, S, weighted, V, T, ν, φ, h)),
			"integrability in the weighted source measure is integrability in the target",
			"the weighted pullback integral equals the target integral")
		weightedIntegrable := a.Have(
			"the pullback is integrable in the weighted source measure",
			"real_integrable(Ω, S, «scaledMeasure»(Ω, S, μ, c), λx:A. h(φ(x)))",
			By(integrable, weightedPullback[0]))
		pullMeasurable := a.Have(
			"the pulled integrand is measurable",
			"real_measurable(Ω, S, λx:A. h(φ(x)))",
			By(weightedIntegrable, measure_integral.RealIntegrableDef.At(Ω, S, weighted, pulled)))
		nonnegative := a.Have(
			"the constant weight is nonnegative throughout the source",
			"∀x:A. x ∈ Ω ⇒ &0 ≤ c",
			ByArith(positive))
		densityTransfer := a.Conjuncts(
			GroupPremises(source, weightMeasurable, nonnegative, pullMeasurable,
				density_measure.DensityMeasureIntegral.At(Ω, S, μ, realWeight, pulled)),
			"weighted integrability is integrability of the scaled pullback",
			"the density contributes its factor to the integrand")
		scaledIntegrable := a.Have(
			"the scaled pullback is integrable",
			"real_integrable(Ω, S, μ, λx:A. c * h(φ(x)))",
			By(weightedIntegrable, densityTransfer[0]))
		reciprocal := a.TermAs[Real]("real_inv(c)")
		inverse := a.Have(
			"the reciprocal cancels the positive weight",
			"real_inv(c) * c = &1",
			ByArith(positive, real_construction.MulLeftInverse.At(c)))
		unscale := a.Have(
			"multiplying the scaled pullback by the reciprocal recovers the pullback",
			"(λx:A. real_inv(c) * (c * h(φ(x)))) = λx:A. h(φ(x))",
			Funext(),
			Derive(func(b *Argument) {
				b.FixAs[A]("x")
				b.Show(
					"cancel the two scalar factors",
					Simp(Fwd(real_construction.MulAssoc), Fwd(inverse), Fwd(real_construction.MulLeftId)),
					ByArith())
			}))
		a.Show(
			"the unweighted pullback is integrable and the scalar multiplies its integral",
			SplitConj(
				Case(
					"integrability is preserved under multiplication by the reciprocal",
					By(
						source,
						scaledIntegrable,
						unscale,
						measure_integral.IntegrableScale.At(Ω, S, μ, scaled, reciprocal))),
				Case(
					"move the constant outside the source integral",
					By(
						source,
						weightedPullback[1],
						densityTransfer[1],
						measure_integral.IntegralScale.At(Ω, S, μ, pulled, c)))))
	})
}
