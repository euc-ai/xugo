// pushforward.go — the real integral carried by a measurable map. A map φ
// that carries μ to ν, giving each set of T under ν the μ-measure of its
// preimage, carries the nonnegative integral; the real integral is read
// off the positive part, the negative part and the modulus, so it is
// carried too.

package measure_integral

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/measure/measurable_function"
	"github.com/euc-ai/xugo/library/proofs/measure/measure_space"
	"github.com/euc-ai/xugo/library/proofs/measure/nonneg_integral"
	"github.com/euc-ai/xugo/library/registry"
)

// RealIntegralPushforward — a measurable map φ that carries μ to ν (each set
// of T has under ν the μ-measure of its preimage) carries real integrals: a
// measurable h is ν-integrable exactly when h ∘ φ is μ-integrable, and the
// two integrals agree. The positive part, the negative part and the modulus
// of h each have the same nonnegative integral on both sides
// (NonnegIntegralPushforward).
var RealIntegralPushforward = realIntegralPushforwardThm{family.Add(registry.ProofEntry{
	Name: "RealIntegralPushforward",
	Key:  "prop_7a01055d64c256c5",
	Build: family.Theorem(Statement{
		Binders: "∀Ω:set(A). " +
			"∀S:set(set(A)). " +
			"∀μ:(set(A) → extended_nonneg_real). " +
			"∀V:set(B). " +
			"∀T:set(set(B)). " +
			"∀ν:(set(B) → extended_nonneg_real). " +
			"∀φ:(A → B). " +
			"∀h:(B → real).",
		Hypotheses: []string{
			"measure_on(Ω, S, μ)",
			"measure_on(V, T, ν)",
			"measure_preserving(Ω, S, μ, V, T, ν, φ)",
			"real_measurable(V, T, h)",
		},
		Conclusion: "(real_integrable(V, T, ν, h) ⇔ real_integrable(Ω, S, μ, λx:A. h(φ(x)))) ∧ " +
			"measure_integral(V, T, ν, h) = measure_integral(Ω, S, μ, λx:A. h(φ(x)))",
	}, func(
		a *Argument,
		Ω *Expr[Set[A]],
		S *Expr[Set[Set[A]]],
		μ *Arrow[Set[A], ExtendedNonnegReal],
		V *Expr[Set[B]],
		T *Expr[Set[Set[B]]],
		ν *Arrow[Set[B], ExtendedNonnegReal],
		φ *Arrow[A, B],
		h *Arrow[B, Real],
		measure, target, preserving, hMeasurable Fact,
	) {
		observable := a.TermAs[Fun[A, Real]]("λx:A. h(φ(x))")
		sigma := a.Have(
			"T is a σ-algebra on V",
			"sigma_algebra_on(V, T)",
			By(target, measure_space.MeasureSigmaAlgebra))
		positive := a.Have(
			"the positive parts have one nonnegative integral",
			"nonneg_integral(V, T, ν, λy:B. extended_of_real(h(y))) = "+
				"nonneg_integral(Ω, S, μ, λx:A. extended_of_real(h(φ(x))))",
			By(
				measure,
				target,
				sigma,
				preserving,
				hMeasurable,
				measurable_function.ExtendedMeasurableOfReal,
				nonneg_integral.NonnegIntegralPushforward.At(
					Ω,
					S,
					μ,
					V,
					T,
					ν,
					φ,
					a.TermAs[Fun[B, ExtendedNonnegReal]]("λy:B. extended_of_real(h(y))"))))
		negative := a.Have(
			"so do the negative parts",
			"nonneg_integral(V, T, ν, λy:B. extended_of_real(-h(y))) = "+
				"nonneg_integral(Ω, S, μ, λx:A. extended_of_real(-h(φ(x))))",
			By(
				measure,
				target,
				sigma,
				preserving,
				hMeasurable,
				measurable_function.RealMeasurableNeg,
				measurable_function.ExtendedMeasurableOfReal,
				nonneg_integral.NonnegIntegralPushforward.At(
					Ω,
					S,
					μ,
					V,
					T,
					ν,
					φ,
					a.TermAs[Fun[B, ExtendedNonnegReal]]("λy:B. extended_of_real(-h(y))"))))
		absolute := a.Have(
			"and the moduli",
			"nonneg_integral(V, T, ν, λy:B. extended_of_real(|h(y)|)) = "+
				"nonneg_integral(Ω, S, μ, λx:A. extended_of_real(|h(φ(x))|))",
			By(
				measure,
				target,
				sigma,
				preserving,
				hMeasurable,
				measurable_function.RealMeasurableAbs,
				measurable_function.ExtendedMeasurableOfReal,
				nonneg_integral.NonnegIntegralPushforward.At(
					Ω,
					S,
					μ,
					V,
					T,
					ν,
					φ,
					a.TermAs[Fun[B, ExtendedNonnegReal]]("λy:B. extended_of_real(|h(y)|)"))))
		a.Show(
			"integrability is the finite integral of the modulus, the integral the difference of the parts",
			SplitConj(
				Case(
					"the modulus decides integrability",
					By(
						a.Conjuncts(
							a.Unfolded(preserving, measure_space.MeasurePreservingDef),
							"φ is measurable",
							"and carries μ to ν")[0],
						hMeasurable,
						absolute,
						measurable_function.RealMeasurableAfterMap.At(Ω, S, V, T, φ, h),
						RealIntegrableDef.At(V, T, ν, h),
						RealIntegrableDef.At(Ω, S, μ, observable))),
				Case(
					"the parts decide the integral",
					By(positive, negative, RealIntegralDef.At(V, T, ν, h), RealIntegralDef.At(Ω, S, μ, observable)))))
	}),
})}
