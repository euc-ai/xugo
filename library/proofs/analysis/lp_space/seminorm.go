// seminorm.go — the function layer of the Lebesgue seminorm: positive
// powers of measurable functions, the pth power of |f| for f in Lᵖ and its
// integral ‖f‖ₚᵖ, the functions of seminorm zero, Hölder's inequality for
// conjugate exponents and Minkowski's inequality, and, for p ≥ 1, Lᵖ as a
// submodule of the measurable functions on which ‖·‖ₚ is a seminorm, its
// kernel the null functions.

package lp_space

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/function_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/submodule"
	"github.com/euc-ai/xugo/library/proofs/analysis/hilbert_space"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_abs"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_field"
	"github.com/euc-ai/xugo/library/proofs/measure/almost_everywhere_function"
	"github.com/euc-ai/xugo/library/proofs/measure/complex_measure_integral"
	"github.com/euc-ai/xugo/library/proofs/measure/measurable_function"
	"github.com/euc-ai/xugo/library/proofs/measure/measure_integral"
	"github.com/euc-ai/xugo/library/proofs/measure/measure_space"
	"github.com/euc-ai/xugo/library/proofs/measure/nonneg_integral"
	"github.com/euc-ai/xugo/library/proofs/real/extended_nonneg_real"
	"github.com/euc-ai/xugo/library/proofs/real/real_convex"
	"github.com/euc-ai/xugo/library/proofs/real/real_field"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_field"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_rpow"
	"github.com/euc-ai/xugo/library/proofs/real/real_sgn_abs"
	"github.com/euc-ai/xugo/library/proofs/real/tower/real_construction"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/sigma_algebra"
	"github.com/euc-ai/xugo/library/registry"
)

// RealMeasurableRpow — a positive power of a measurable function is
// measurable. Every power exceeds a negative level, and for c ≥ 0 the power
// u(x)^p exceeds c exactly where u(x) exceeds c^(1/p): where u(x) is not
// positive the power is 0, and on the positive reals the power is
// increasing and the (1/p)th power undoes it.
var RealMeasurableRpow = realMeasurableRpowThm{family.Add(registry.ProofEntry{
	Name: "RealMeasurableRpow",
	Key:  "prop_708ddac22bf3b9da",
	Build: family.Theorem(Statement{
		Binders: "∀Ω:set(A). ∀S:set(set(A)). ∀u:(A → real). ∀p:real.",
		Hypotheses: []string{
			"sigma_algebra_on(Ω, S)",
			"real_measurable(Ω, S, u)",
			"&0 < p",
		},
		Conclusion: "real_measurable(Ω, S, λx:A. real_rpow(u(x), p))",
	}, func(
		a *Argument,
		Ω *Expr[Set[A]],
		S *Expr[Set[Set[A]]],
		u *Arrow[A, Real],
		p *Expr[Real],
		sigma, measurable, positive Fact,
	) {
		inverseP := a.TermAs[Real]("real_inv(p)")
		uRays := a.Have(
			"u exceeds each level on a measurable set",
			"∀r:real. {x:A | x ∈ Ω ∧ r < u(x)} ∈ S",
			By(sigma, measurable, measurable_function.RealMeasurableIffRay.At(Ω, S, u)))
		reciprocal := a.Have(
			"p and 1/p are reciprocal",
			"real_inv(p) * p = &1 ∧ p * real_inv(p) = &1",
			ByArith(positive))
		rays := a.Have(
			"so does u^p",
			"∀c:real. {x:A | x ∈ Ω ∧ c < real_rpow(u(x), p)} ∈ S",
			Derive(func(b *Argument) {
				c := b.FixAs[Real]("c")
				b.Cases(b.Term("&0 ≤ c"))
				b.When(
					"for c ≥ 0, u^p exceeds c exactly where u exceeds c^(1/p)",
					func(d *Argument, nonnegC Fact) {
						root := d.TermAs[Real]("real_rpow(c, real_inv(p))")
						rootFacts := d.Have(
							"c^(1/p) is nonnegative and its pth power is c",
							"&0 ≤ real_rpow(c, real_inv(p)) ∧ real_rpow(real_rpow(c, real_inv(p)), p) = c",
							ByArith(
								nonnegC,
								reciprocal,
								real_rpow.RpowNonneg.At(c, inverseP),
								real_rpow.RpowRpow.At(c, inverseP, p),
								real_rpow.RpowOneExponent.At(c)))
						pointwise := d.Have(
							"c < u(x)^p exactly when c^(1/p) < u(x)",
							"∀x:A. c < real_rpow(u(x), p) ⇔ real_rpow(c, real_inv(p)) < u(x)",
							Derive(func(e *Argument) {
								x := e.FixAs[A]("x")
								power := e.TermAs[Real]("real_rpow(u(x), p)")
								e.Iff()
								e.Forward(
									"the (1/p)th power is increasing, and it takes u(x)^p back to u(x)",
									func(g *Argument, above Fact) {
										positiveU := g.Assuming(
											g.TermAs[Bool]("&0 < u(x)"),
											"where u(x) is not positive its power is 0, which does not exceed c",
											Given(func(h *Argument, notPositive Fact) {
												h.Show(
													"u(x)^p is 0 at a base that is not positive and an exponent that is not 0",
													ByArith(nonnegC, above, positive, notPositive, real_rpow.RealRpowDef.At(u.Apply(x), p)))
											}))
										g.Show(
											"c^(1/p) < (u(x)^p)^(1/p) = u(x)",
											ByArith(
												nonnegC,
												above,
												positive,
												reciprocal,
												positiveU,
												real_rpow.RpowLessBase.At(c, power, inverseP),
												real_rpow.RpowRpow.At(u.Apply(x), p, inverseP),
												real_rpow.RpowOneExponent.At(u.Apply(x))))
									})
								e.Backward(
									"the pth power is increasing, and it takes c^(1/p) back to c",
									func(g *Argument, beyond Fact) {
										g.Show(
											"c = (c^(1/p))^p < u(x)^p",
											ByArith(positive, beyond, rootFacts, real_rpow.RpowLessBase.At(root, u.Apply(x), p)))
									})
							}))
						same := d.Have(
							"so the two sets agree",
							"{x:A | x ∈ Ω ∧ c < real_rpow(u(x), p)} = {x:A | x ∈ Ω ∧ real_rpow(c, real_inv(p)) < u(x)}",
							BySets(pointwise))
						d.Show(
							"and the second is measurable",
							By(same, uRays.At(root)))
					})
				b.Otherwise(
					"every power exceeds a negative level",
					func(d *Argument, negative Fact) {
						above := d.Have(
							"each power is nonnegative, so above c",
							"∀x:A. c < real_rpow(u(x), p)",
							ByArith(negative, real_rpow.RpowNonneg))
						whole := d.Have(
							"so the set is Ω",
							"{x:A | x ∈ Ω ∧ c < real_rpow(u(x), p)} = Ω",
							BySets(above))
						d.Show(
							"which is measurable",
							By(whole, sigma, sigma_algebra.SigmaAlgebraOnDef))
					})
			}))
		a.Show(
			"its rays decide its measurability",
			By(
				sigma,
				rays,
				measurable_function.RealMeasurableIffRay.At(
					Ω, S, a.TermAs[Fun[A, Real]]("λx:A. real_rpow(u(x), p)"))))
	}),
})}

// LpSeminormNonneg — the p-seminorm of a function is nonnegative, being a
// real power.
var LpSeminormNonneg = lpSeminormNonnegThm{family.Add(registry.ProofEntry{
	Name: "LpSeminormNonneg",
	Key:  "prop_3838d5b2f40d6dd3",
	Build: family.Theorem(
		"∀Ω:set(A). ∀S:set(set(A)). ∀μ:(set(A) → extended_nonneg_real). ∀p:real. ∀f:(A → complex). "+
			"    &0 ≤ lp_seminorm(Ω, S, μ, p, f)",
		func(
			a *Argument,
			Ω *Expr[Set[A]],
			S *Expr[Set[Set[A]]],
			μ *Arrow[Set[A], ExtendedNonnegReal],
			p *Expr[Real],
			f *Arrow[A, Complex],
		) {
			a.Show(
				"a real power is nonnegative",
				By(LpSeminormDef.At(Ω, S, μ, p, f), real_rpow.RpowNonneg))
		}),
})}

// LpPowerIntegral — for p > 0 and f in Lᵖ, the pth power of |f| is
// integrable and its integral is ‖f‖ₚᵖ. The power is measurable, a
// positive power of the measurable |f|, and it is its own absolute value,
// so the finiteness lp_functions asks for is its integrability. Being
// nonnegative, its integral is the real value of its nonnegative integral
// I, and ‖f‖ₚᵖ = (I^(1/p))^p = I.
var LpPowerIntegral = lpPowerIntegralThm{family.Add(registry.ProofEntry{
	Name: "LpPowerIntegral",
	Key:  "prop_a0aa4f80e55709ca",
	Build: family.Theorem(Statement{
		Binders: "∀Ω:set(A). " +
			"∀S:set(set(A)). " +
			"∀μ:(set(A) → extended_nonneg_real). " +
			"∀p:real. " +
			"∀f:(A → complex).",
		Hypotheses: []string{
			"sigma_algebra_on(Ω, S)",
			"&0 < p",
			"f ∈ lp_functions(Ω, S, μ, p)",
		},
		Conclusion: "real_integrable(Ω, S, μ, «absPow»(p, f)) ∧ " +
			"measure_integral(Ω, S, μ, «absPow»(p, f)) = real_rpow(lp_seminorm(Ω, S, μ, p, f), p)",
	}, func(
		a *Argument,
		Ω *Expr[Set[A]],
		S *Expr[Set[Set[A]]],
		μ *Arrow[Set[A], ExtendedNonnegReal],
		p *Expr[Real],
		f *Arrow[A, Complex],
		sigma, positive, inLp Fact,
	) {
		power := a.TermAs[Fun[A, Real]]("«absPow»(p, f)")
		integral := a.TermAs[ExtendedNonnegReal]("«absPowIntegral»(Ω, S, μ, p, f)")
		measurableF := a.Have(
			"f is measurable",
			"complex_measurable(Ω, S, f)",
			BySets(
				inLp,
				LpFunctionsDef.At(Ω, S, μ, p),
				almost_everywhere_function.MeasurableFunctionsDef.At(Ω, S)))
		finite := a.Have(
			"and |f|^p has finite nonnegative integral",
			"«absPowIntegral»(Ω, S, μ, p, f) ≠ extended_infinity",
			BySets(inLp, LpFunctionsDef.At(Ω, S, μ, p)))
		measurablePower := a.Have(
			"|f|^p is measurable, a positive power of the measurable |f|",
			"real_measurable(Ω, S, «absPow»(p, f))",
			By(sigma, measurableF, positive, complex_measure_integral.ComplexMeasurableAbs, RealMeasurableRpow))
		ownAbs := a.Have(
			"|f|^p is its own absolute value",
			"(λx:A. extended_of_real(|«absPow»(p, f, x)|)) = (λx:A. extended_of_real(«absPow»(p, f, x)))",
			Funext(),
			ByArith(real_rpow.RpowNonneg))
		integrable := a.Have(
			"so |f|^p is integrable",
			"real_integrable(Ω, S, μ, «absPow»(p, f))",
			By(finite, ownAbs, measurablePower, measure_integral.RealIntegrableDef.At(Ω, S, μ, power)))
		realValue := a.TermAs[Real]("extended_to_real(«absPowIntegral»(Ω, S, μ, p, f))")
		reciprocal := a.Have(
			"1/p and p are reciprocal",
			"real_inv(p) * p = &1",
			ByArith(positive))
		seminorm := a.Have(
			"‖f‖ₚᵖ = (I^(1/p))^p = I",
			"real_rpow(lp_seminorm(Ω, S, μ, p, f), p) = extended_to_real(«absPowIntegral»(Ω, S, μ, p, f))",
			ByArith(
				reciprocal,
				LpSeminormDef.At(Ω, S, μ, p, f),
				real_rpow.RpowRpow.At(realValue, a.TermAs[Real]("real_inv(p)"), p),
				extended_nonneg_real.ToRealNonneg.At(integral),
				real_rpow.RpowOneExponent.At(realValue)))
		a.Show(
			"|f|^p is integrable, and its integral, a nonnegative "+
				"function's, is the real value of I, which is ‖f‖ₚᵖ",
			By(
				integrable,
				seminorm,
				real_rpow.RpowNonneg,
				measure_integral.IntegralOfNonneg.At(Ω, S, μ, power)))
	}),
})}

// LpPowerNonnegIntegral — for p > 0 and f in Lᵖ, the pth power of |f|,
// embedded in ⟦0, ∞⟧, is measurable and has nonnegative integral ‖f‖ₚᵖ.
// The power is an integrable real function whose integral is ‖f‖ₚᵖ
// (LpPowerIntegral); a measurable real function embeds as a measurable
// one, and the nonnegative integral of a nonnegative integrable function is
// the image of its integral.
var LpPowerNonnegIntegral = lpPowerNonnegIntegralThm{family.Add(registry.ProofEntry{
	Name: "LpPowerNonnegIntegral",
	Key:  "prop_79fa3e2ea185c67f",
	Build: family.Theorem(Statement{
		Binders: "∀Ω:set(A). " +
			"∀S:set(set(A)). " +
			"∀μ:(set(A) → extended_nonneg_real). " +
			"∀p:real. " +
			"∀f:(A → complex).",
		Hypotheses: []string{
			"sigma_algebra_on(Ω, S)",
			"&0 < p",
			"f ∈ lp_functions(Ω, S, μ, p)",
		},
		Conclusion: "extended_measurable(Ω, S, λx:A. extended_of_real(«absPow»(p, f, x))) ∧ " +
			"«absPowIntegral»(Ω, S, μ, p, f) = extended_of_real(real_rpow(lp_seminorm(Ω, S, μ, p, f), p))",
	}, func(
		a *Argument,
		Ω *Expr[Set[A]],
		S *Expr[Set[Set[A]]],
		μ *Arrow[Set[A], ExtendedNonnegReal],
		p *Expr[Real],
		f *Arrow[A, Complex],
		sigma, positive, inLp Fact,
	) {
		power := a.TermAs[Fun[A, Real]]("«absPow»(p, f)")
		powerFacts := a.Conjuncts(
			GroupPremises(sigma, positive, inLp, LpPowerIntegral.At(Ω, S, μ, p, f)),
			"|f|^p is integrable",
			"with integral ‖f‖ₚᵖ")
		measurable := a.Have(
			"|f|^p is measurable, so its embedding in ⟦0, ∞⟧ is",
			"extended_measurable(Ω, S, λx:A. extended_of_real(«absPow»(p, f, x)))",
			By(
				sigma,
				powerFacts[0],
				measure_integral.RealIntegrableDef.At(Ω, S, μ, power),
				measurable_function.ExtendedMeasurableOfReal))
		a.Show(
			"and its nonnegative integral is the image of its integral ‖f‖ₚᵖ",
			By(
				measurable,
				powerFacts[0],
				powerFacts[1],
				real_rpow.RpowNonneg,
				measure_integral.IntegralNonnegEmbedding.At(Ω, S, μ, power)))
	}),
})}

// LpFunctionsOfIntegrablePower — a measurable function vanishing off Ω
// whose pth power of modulus is integrable lies in Lᵖ, the converse of the
// integrability LpPowerIntegral states. The power being nonnegative, its
// nonnegative integral is the image of its integral, a real number, so it
// is finite, which is the finiteness Lᵖ asks of a measurable function
// vanishing off Ω.
var LpFunctionsOfIntegrablePower = lpFunctionsOfIntegrablePowerThm{family.Add(registry.ProofEntry{
	Name: "LpFunctionsOfIntegrablePower",
	Key:  "prop_50aa350c04d8423c",
	Build: family.Theorem(Statement{
		Binders: "∀Ω:set(A). " +
			"∀S:set(set(A)). " +
			"∀μ:(set(A) → extended_nonneg_real). " +
			"∀p:real. " +
			"∀f:(A → complex).",
		Hypotheses: []string{
			"f ∈ measurable_functions(Ω, S)",
			"real_integrable(Ω, S, μ, «absPow»(p, f))",
		},
		Conclusion: "f ∈ lp_functions(Ω, S, μ, p)",
	}, func(
		a *Argument,
		Ω *Expr[Set[A]],
		S *Expr[Set[Set[A]]],
		μ *Arrow[Set[A], ExtendedNonnegReal],
		p *Expr[Real],
		f *Arrow[A, Complex],
		measurable, integrable Fact,
	) {
		finite := a.Have(
			"the nonnegative integral of |f|ᵖ is the image of its integral, so finite",
			"«absPowIntegral»(Ω, S, μ, p, f) ≠ extended_infinity",
			By(
				integrable,
				real_rpow.RpowNonneg,
				measure_integral.IntegralNonnegEmbedding.At(Ω, S, μ, a.TermAs[Fun[A, Real]]("«absPow»(p, f)")),
				extended_nonneg_real.OfRealNotInfinity.At(
					a.TermAs[Real]("measure_integral(Ω, S, μ, «absPow»(p, f))"))))
		a.Show(
			"which, f being measurable and zero off Ω, is membership in Lᵖ",
			BySets(measurable, finite, LpFunctionsDef.At(Ω, S, μ, p)))
	}),
})}

// LpSeminormZeroIffAE — for p > 0 and f in Lᵖ, the seminorm of f is zero
// exactly when f vanishes almost everywhere. ‖f‖ₚ is zero exactly when
// ‖f‖ₚᵖ is, which is the nonnegative integral of |f|^p; that integral of a
// measurable function is zero exactly when the function vanishes almost
// everywhere, and |f(x)|^p vanishes exactly where f(x) does.
var LpSeminormZeroIffAE = lpSeminormZeroIffAEThm{family.Add(registry.ProofEntry{
	Name: "LpSeminormZeroIffAE",
	Reading: "Membership in Lᵖ is load-bearing: for a measurable f with ∫|f|^p = ∞ the seminorm " +
		"reads extended_to_real(∞) = 0, so it is 0 although f need not vanish almost everywhere.",
	Key: "prop_2ee6ed0c77acd6e9",
	Build: family.Theorem(Statement{
		Binders: "∀Ω:set(A). " +
			"∀S:set(set(A)). " +
			"∀μ:(set(A) → extended_nonneg_real). " +
			"∀p:real. " +
			"∀f:(A → complex).",
		Hypotheses: []string{
			"measure_on(Ω, S, μ)",
			"&0 < p",
			"f ∈ lp_functions(Ω, S, μ, p)",
		},
		Conclusion: "lp_seminorm(Ω, S, μ, p, f) = &0 ⇔ measure_ae(Ω, S, μ, λx:A. f(x) = &0)",
	}, func(
		a *Argument,
		Ω *Expr[Set[A]],
		S *Expr[Set[Set[A]]],
		μ *Arrow[Set[A], ExtendedNonnegReal],
		p *Expr[Real],
		f *Arrow[A, Complex],
		measure, positive, inLp Fact,
	) {
		embedded := a.TermAs[Fun[A, ExtendedNonnegReal]]("λx:A. extended_of_real(«absPow»(p, f, x))")
		zero := a.TermAs[Real]("&0")
		norm := a.TermAs[Real]("lp_seminorm(Ω, S, μ, p, f)")
		sigma := measure_space.MeasureSigmaAlgebra.Read(measure)
		embedding := a.Conjuncts(
			GroupPremises(sigma, positive, inLp, LpPowerNonnegIntegral.At(Ω, S, μ, p, f)),
			"|f|^p, embedded in ⟦0, ∞⟧, is measurable",
			"and its nonnegative integral I is ‖f‖ₚᵖ")
		vanishing := a.Have(
			"|f(x)|^p embeds as 0 exactly where f(x) = 0",
			"(λx:A. extended_of_real(«absPow»(p, f, x)) = &0) = (λx:A. f(x) = &0)",
			Funext(),
			Derive(func(b *Argument) {
				b.FixAs[A]("x")
				absF := b.TermAs[Real]("|f(x)|")
				b.Iff()
				b.Forward(
					"a nonnegative power that embeds as 0 is 0, and |f(x)|^p is 0 only where |f(x)| is",
					func(c *Argument, embedsZero Fact) {
						c.Show(
							"so |f(x)| = 0, and so f(x) = 0",
							ByArith(
								embedsZero,
								positive,
								real_rpow.RpowNonneg.At(absF, p),
								extended_nonneg_real.OfRealInjective.At(c.TermAs[Real]("«absPow»(p, f, x)"), zero),
								real_rpow.RpowEqZero.At(absF, p)))
					})
				b.Backward(
					"0 to the power p is 0",
					func(c *Argument, vanishes Fact) {
						c.Show(
							"so |f(x)|^p = 0",
							ByArith(vanishes, positive, real_rpow.RpowZeroBase.At(p)))
					})
			}))
		nonneg := LpSeminormNonneg.At(Ω, S, μ, p, f)
		scalar := a.Have(
			"‖f‖ₚ is 0 exactly when ‖f‖ₚᵖ embeds as 0",
			"lp_seminorm(Ω, S, μ, p, f) = &0 ⇔ extended_of_real(real_rpow(lp_seminorm(Ω, S, μ, p, f), p)) = &0",
			Derive(func(b *Argument) {
				b.Iff()
				b.Forward(
					"0 to the power p is 0",
					func(c *Argument, normZero Fact) {
						c.Show(
							"so ‖f‖ₚᵖ embeds as 0",
							ByArith(normZero, positive, real_rpow.RpowZeroBase.At(p)))
					})
				b.Backward(
					"a nonnegative power that embeds as 0 is 0, and ‖f‖ₚᵖ is 0 only where ‖f‖ₚ is",
					func(c *Argument, embedsZero Fact) {
						c.Show(
							"so ‖f‖ₚ = 0",
							ByArith(
								embedsZero,
								nonneg,
								positive,
								real_rpow.RpowNonneg.At(norm, p),
								extended_nonneg_real.OfRealInjective.At(
									c.TermAs[Real]("real_rpow(lp_seminorm(Ω, S, μ, p, f), p)"), zero),
								real_rpow.RpowEqZero.At(norm, p)))
					})
			}))
		a.Show(
			"I is 0 exactly when its integrand vanishes almost everywhere",
			By(
				scalar,
				embedding[1],
				vanishing,
				embedding[0],
				measure,
				nonneg_integral.IntegralZeroIffAE.At(Ω, S, μ, embedded)))
	}),
})}

// LpHolder — Hölder's inequality: for conjugate exponents p, q > 1, the
// product of f in Lᵖ and g in L^q is integrable, and ∫|fg| ≤ ‖f‖ₚ·‖g‖_q.
// Young's inequality ab ≤ aᵖ/p + b^q/q bounds |fg| by an integrable
// function; read at the normalized values |f(x)|/‖f‖ₚ and |g(x)|/‖g‖_q,
// where neither seminorm is 0, and integrated, it gives
// ∫|fg|/(‖f‖ₚ‖g‖_q) ≤ 1/p + 1/q = 1.
var LpHolder = lpHolderThm{family.Add(registry.ProofEntry{
	Name: "LpHolder",
	Reading: "The exponents are strictly above one and there is no " +
		"infinite exponent, so the pairing of L1 with L-infinity is not covered.",
	Key: "prop_12571aab6c3d24c0",
	Build: family.Theorem(Statement{
		Binders: "∀Ω:set(A). " +
			"∀S:set(set(A)). " +
			"∀μ:(set(A) → extended_nonneg_real). " +
			"∀p q:real. " +
			"∀f g:(A → complex).",
		Hypotheses: []string{
			"measure_on(Ω, S, μ)",
			"&1 < p",
			"&1 < q",
			"real_inv(p) + real_inv(q) = &1",
			"f ∈ lp_functions(Ω, S, μ, p)",
			"g ∈ lp_functions(Ω, S, μ, q)",
		},
		Conclusion: "complex_integrable(Ω, S, μ, λx:A. f(x) * g(x)) ∧ " +
			"measure_integral(Ω, S, μ, λx:A. |f(x) * g(x)|) ≤ " +
			"lp_seminorm(Ω, S, μ, p, f) * lp_seminorm(Ω, S, μ, q, g)",
		Abbrev: Abbrev{
			{Name: "‖f‖_p", Text: "lp_seminorm(Ω, S, μ, p, f)"},
			{Name: "‖g‖_q", Text: "lp_seminorm(Ω, S, μ, q, g)"},
			{Name: "|fg|", Text: "λx:A. |f(x) * g(x)|"},
			{Name: "h", Text: "λx:A. " +
				"    real_inv(p * real_rpow(«‖f‖_p», p)) * «absPow»(p, f, x) + " +
				"    real_inv(q * real_rpow(«‖g‖_q», q)) * «absPow»(q, g, x)"},
		},
	}, func(
		a *Argument,
		Ω *Expr[Set[A]],
		S *Expr[Set[Set[A]]],
		μ *Arrow[Set[A], ExtendedNonnegReal],
		p, q *Expr[Real],
		f, g *Arrow[A, Complex],
		measure, pAbove, qAbove, conjugate, fIn, gIn Fact,
	) {
		fPowerTerm := a.TermAs[Fun[A, Real]]("«absPow»(p, f)")
		gPowerTerm := a.TermAs[Fun[A, Real]]("«absPow»(q, g)")
		absProduct := a.TermAs[Fun[A, Real]]("«|fg|»")
		sigma := a.Simplified(measure_space.MeasureSigmaAlgebra.Read(measure))
		positive := a.Have(
			"the exponents are positive",
			"&0 < p ∧ &0 < q",
			ByArith(pAbove, qAbove))
		fPower := a.Conjuncts(
			GroupPremises(sigma, positive, fIn, LpPowerIntegral.At(Ω, S, μ, p, f)),
			"|f|^p is integrable",
			"with integral ‖f‖ₚᵖ")
		gPower := a.Conjuncts(
			GroupPremises(sigma, positive, gIn, LpPowerIntegral.At(Ω, S, μ, q, g)),
			"|g|^q is integrable",
			"with integral ‖g‖_q^q")
		measurable := a.Have(
			"f and g are measurable",
			"complex_measurable(Ω, S, f) ∧ complex_measurable(Ω, S, g)",
			BySets(
				fIn,
				gIn,
				LpFunctionsDef.At(Ω, S, μ, p),
				LpFunctionsDef.At(Ω, S, μ, q),
				almost_everywhere_function.MeasurableFunctionsDef.At(Ω, S)))
		productMeasurable := a.Have(
			"so are fg and |fg|",
			"complex_measurable(Ω, S, λx:A. f(x) * g(x)) ∧ real_measurable(Ω, S, «|fg|»)",
			By(
				sigma,
				measurable,
				complex_measure_integral.ComplexMeasurableMul,
				complex_measure_integral.ComplexMeasurableAbs))
		young := a.Have(
			"Young's inequality at |f(x)| and |g(x)| bounds |fg| by |f|^p/p + |g|^q/q",
			"∀x:A. x ∈ Ω ⇒ ||f(x) * g(x)|| ≤ real_inv(p) * «absPow»(p, f, x) + real_inv(q) * «absPow»(q, g, x)",
			Derive(func(b *Argument) {
				b.FixAs[A]("x")
				b.Assume()
				b.Show(
					"|f(x)g(x)| = |f(x)|·|g(x)|, its own absolute value",
					ByArith(
						conjugate,
						pAbove,
						qAbove,
						real_convex.Young.At(b.TermAs[Real]("|f(x)|"), b.TermAs[Real]("|g(x)|"), p, q)))
			}))
		integrable := a.Have(
			"so |fg| is integrable, dominated by the integrable |f|^p/p + |g|^q/q",
			"real_integrable(Ω, S, μ, «|fg|»)",
			By(
				young,
				productMeasurable,
				measure,
				fPower[0],
				gPower[0],
				measure_integral.IntegrableScale,
				measure_integral.IntegrableAdd,
				measure_integral.IntegrableDominated.At(
					Ω,
					S,
					μ,
					absProduct,
					a.TermAs[Fun[A, Real]]("λx:A. real_inv(p) * «absPow»(p, f, x) + real_inv(q) * «absPow»(q, g, x)"))))
		bound := a.Have(
			"Hölder's inequality",
			"measure_integral(Ω, S, μ, «|fg|») ≤ «‖f‖_p» * «‖g‖_q»",
			Derive(func(b *Argument) {
				fNorm := b.TermAs[Real]("«‖f‖_p»")
				gNorm := b.TermAs[Real]("«‖g‖_q»")
				nonneg := b.Have(
					"the seminorms are nonnegative",
					"&0 ≤ «‖f‖_p» ∧ &0 ≤ «‖g‖_q»",
					By(LpSeminormNonneg.At(Ω, S, μ, p, f), LpSeminormNonneg.At(Ω, S, μ, q, g)))
				b.Cases(b.Term("«‖f‖_p» = &0 ∨ «‖g‖_q» = &0"))
				b.When(
					"a zero seminorm makes its function, and with it |fg|, vanish almost everywhere",
					func(c *Argument, zero Fact) {
						productZero := c.TermAs[Fun[A, Bool]]("λx:A. |f(x) * g(x)| = &0")
						zeroFunction := c.TermAs[Fun[A, Real]]("λx:A. &0")
						vanishes := c.Have(
							"f or g vanishes almost everywhere",
							"measure_ae(Ω, S, μ, λx:A. f(x) = &0) ∨ measure_ae(Ω, S, μ, λx:A. g(x) = &0)",
							By(
								zero,
								measure,
								positive,
								fIn,
								gIn,
								LpSeminormZeroIffAE.At(Ω, S, μ, p, f),
								LpSeminormZeroIffAE.At(Ω, S, μ, q, g)))
						pointwise := c.Have(
							"|fg| is 0 wherever f or g is",
							"∀x:A. (f(x) = &0 ⇒ |f(x) * g(x)| = &0) ∧ (g(x) = &0 ⇒ |f(x) * g(x)| = &0)",
							ByArith())
						productVanishes := c.Have(
							"so |fg| vanishes almost everywhere",
							"measure_ae(Ω, S, μ, λx:A. |f(x) * g(x)| = &0)",
							By(
								vanishes,
								pointwise,
								measure_space.AEMono.At(Ω, S, μ, c.TermAs[Fun[A, Bool]]("λx:A. f(x) = &0"), productZero),
								measure_space.AEMono.At(Ω, S, μ, c.TermAs[Fun[A, Bool]]("λx:A. g(x) = &0"), productZero)))
						integralZero := c.Have(
							"so its integral is that of 0, which is 0",
							"measure_integral(Ω, S, μ, «|fg|») = &0",
							ByArith(
								productVanishes,
								measure,
								measure_integral.IntegralAE.At(Ω, S, μ, absProduct, zeroFunction),
								measure_space.AEEqualDef.At(Ω, S, μ, absProduct, zeroFunction),
								measure_integral.IntegralZero.At(Ω, S, μ)))
						c.Show(
							"and ‖f‖ₚ·‖g‖_q is nonnegative",
							ByArith(integralZero, nonneg))
					})
				b.Otherwise(
					"both seminorms are positive: integrate Young's inequality at |f|/‖f‖ₚ and |g|/‖g‖_q",
					func(c *Argument, nonzero Fact) {
						positiveNorms := c.Have(
							"‖f‖ₚ and ‖g‖_q are positive",
							"&0 < «‖f‖_p» ∧ &0 < «‖g‖_q»",
							ByArith(nonzero, nonneg))
						termwise := c.Have(
							"Young's inequality at |f(x)|/‖f‖ₚ and |g(x)|/‖g‖_q "+
								"bounds |fg|/(‖f‖ₚ‖g‖_q) by the normalized bound h",
							"∀x:A. real_inv(«‖f‖_p» * «‖g‖_q») * |f(x) * g(x)| ≤ «h»(x)",
							Derive(func(d *Argument) {
								d.FixAs[A]("x")
								fQuotient := d.TermAs[Real]("real_inv(«‖f‖_p») * |f(x)|")
								gQuotient := d.TermAs[Real]("real_inv(«‖g‖_q») * |g(x)|")
								fPowerQuotient := d.Have(
									"the pth power of |f(x)|/‖f‖ₚ is |f(x)|^p/‖f‖ₚᵖ",
									"real_rpow(real_inv(«‖f‖_p») * |f(x)|, p) = real_inv(real_rpow(«‖f‖_p», p)) * «absPow»(p, f, x)",
									ByArith(
										positiveNorms,
										real_rpow.RpowMulBase.At(d.TermAs[Real]("real_inv(«‖f‖_p»)"), d.TermAs[Real]("|f(x)|"), p),
										real_rpow.RpowInvBase.At(fNorm, p)))
								gPowerQuotient := d.Have(
									"and the qth power of |g(x)|/‖g‖_q is |g(x)|^q/‖g‖_q^q",
									"real_rpow(real_inv(«‖g‖_q») * |g(x)|, q) = real_inv(real_rpow(«‖g‖_q», q)) * «absPow»(q, g, x)",
									ByArith(
										positiveNorms,
										real_rpow.RpowMulBase.At(d.TermAs[Real]("real_inv(«‖g‖_q»)"), d.TermAs[Real]("|g(x)|"), q),
										real_rpow.RpowInvBase.At(gNorm, q)))
								d.Show(
									"(|f(x)|/‖f‖ₚ)(|g(x)|/‖g‖_q) ≤ (|f(x)|/‖f‖ₚ)^p/p + (|g(x)|/‖g‖_q)^q/q",
									ByArith(
										conjugate,
										pAbove,
										qAbove,
										positiveNorms,
										Scaled(d.TermAs[Real]("real_inv(p)"), fPowerQuotient),
										Scaled(d.TermAs[Real]("real_inv(q)"), gPowerQuotient),
										real_convex.Young.At(fQuotient, gQuotient, p, q)))
							}))
						fCoefficient := c.TermAs[Real]("real_inv(p * real_rpow(«‖f‖_p», p))")
						gCoefficient := c.TermAs[Real]("real_inv(q * real_rpow(«‖g‖_q», q))")
						scaledF := c.TermAs[Fun[A, Real]]("λx:A. real_inv(p * real_rpow(«‖f‖_p», p)) * «absPow»(p, f, x)")
						scaledG := c.TermAs[Fun[A, Real]]("λx:A. real_inv(q * real_rpow(«‖g‖_q», q)) * «absPow»(q, g, x)")
						normalizer := c.TermAs[Real]("real_inv(«‖f‖_p» * «‖g‖_q»)")
						linear := c.Have(
							"h is integrable, its integral the same combination of ∫|f|^p and ∫|g|^q",
							"real_integrable(Ω, S, μ, «h») ∧ "+
								"measure_integral(Ω, S, μ, «h») = "+
								"real_inv(p * real_rpow(«‖f‖_p», p)) * measure_integral(Ω, S, μ, «absPow»(p, f)) + "+
								"real_inv(q * real_rpow(«‖g‖_q», q)) * measure_integral(Ω, S, μ, «absPow»(q, g))",
							By(
								measure,
								fPower[0],
								gPower[0],
								measure_integral.IntegrableScale.At(Ω, S, μ, fPowerTerm, fCoefficient),
								measure_integral.IntegrableScale.At(Ω, S, μ, gPowerTerm, gCoefficient),
								measure_integral.IntegrableAdd,
								measure_integral.IntegralAdd.At(Ω, S, μ, scaledF, scaledG),
								measure_integral.IntegralScale.At(Ω, S, μ, fPowerTerm, fCoefficient),
								measure_integral.IntegralScale.At(Ω, S, μ, gPowerTerm, gCoefficient)))
						integrated := c.Have(
							"integrating the termwise bound bounds ∫|fg|/(‖f‖ₚ‖g‖_q)",
							"real_inv(«‖f‖_p» * «‖g‖_q») * measure_integral(Ω, S, μ, «|fg|») ≤ "+
								"real_inv(p * real_rpow(«‖f‖_p», p)) * measure_integral(Ω, S, μ, «absPow»(p, f)) + "+
								"real_inv(q * real_rpow(«‖g‖_q», q)) * measure_integral(Ω, S, μ, «absPow»(q, g))",
							By(
								linear,
								measure,
								integrable,
								termwise,
								measure_integral.IntegrableScale.At(Ω, S, μ, absProduct, normalizer),
								measure_integral.IntegralMono.At(
									Ω,
									S,
									μ,
									c.TermAs[Fun[A, Real]]("λx:A. real_inv(«‖f‖_p» * «‖g‖_q») * «|fg|»(x)"),
									c.TermAs[Fun[A, Real]]("«h»")),
								measure_integral.IntegralScale.At(Ω, S, μ, absProduct, normalizer)))
						normalized := c.Have(
							"with ∫|f|^p = ‖f‖ₚᵖ and ∫|g|^q = ‖g‖_q^q the right side is 1/p + 1/q = 1",
							"real_inv(«‖f‖_p» * «‖g‖_q») * measure_integral(Ω, S, μ, «|fg|») ≤ &1",
							ByArith(
								integrated,
								fPower[1],
								gPower[1],
								conjugate,
								pAbove,
								qAbove,
								positiveNorms,
								real_rpow.RpowPositive.At(fNorm, p),
								real_rpow.RpowPositive.At(gNorm, q)))
						integralTerm := c.TermAs[Real]("measure_integral(Ω, S, μ, «|fg|»)")
						normProduct := c.TermAs[Real]("«‖f‖_p» * «‖g‖_q»")
						c.Show(
							"clear the positive divisor ‖f‖ₚ·‖g‖_q",
							ByArith(
								normalized,
								positiveNorms,
								real_order_ring.MulPos.At(fNorm, gNorm),
								real_order_field.LessEqDivMulRight.At(integralTerm, c.TermAs[Real]("&1"), normProduct),
								real_field.RealDivDef.At(integralTerm, normProduct)))
					})
			}))
		a.Show(
			"fg is integrable, its modulus |fg| being integrable, and Hölder's inequality bounds ∫|fg|",
			By(
				productMeasurable,
				integrable,
				complex_measure_integral.ComplexIntegrableDef.At(
					Ω, S, μ, a.TermAs[Fun[A, Complex]]("λx:A. f(x) * g(x)")),
				bound))
	}),
})}

// modulusPowerMeasurable has the argument prove that a positive power of the
// modulus of a measurable function vanishing off Ω is measurable: the
// function is measurable, so is its modulus, and a positive power keeps
// measurability. LpMinkowski and LpSeminorm both read it.
func modulusPowerMeasurable(a *Argument, Ω *Expr[Set[A]], S *Expr[Set[Set[A]]], sigma Fact) Fact {
	return a.Have(
		"a positive power of the modulus of a measurable function vanishing off Ω is measurable",
		Statement{
			Binders:    "∀q:real. ∀u:(A → complex).",
			Hypotheses: []string{"&0 < q", "u ∈ measurable_functions(Ω, S)"},
			Conclusion: "real_measurable(Ω, S, «absPow»(q, u))",
		},
		Derive(func(b *Argument) {
			q := b.FixAs[Real]("q")
			u := b.FixAs[Fun[A, Complex]]("u")
			given := b.Assume()
			measurable := b.Have(
				"u is measurable",
				"complex_measurable(Ω, S, u)",
				BySets(given, almost_everywhere_function.MeasurableFunctionsDef.At(Ω, S)))
			b.Show(
				"so is its modulus, and a positive power keeps measurability",
				By(
					sigma,
					given,
					measurable,
					complex_measure_integral.ComplexMeasurableAbs.At(Ω, S, u),
					RealMeasurableRpow.At(Ω, S, b.TermAs[Fun[A, Real]]("λx:A. |u(x)|"), q)))
		}))
}

// LpMinkowski — Minkowski's inequality: for p ≥ 1 the sum of f and g in Lᵖ
// lies in Lᵖ, and ‖f + g‖ₚ ≤ ‖f‖ₚ + ‖g‖ₚ. The sum is measurable, and
// |z + w|ᵖ ≤ 2ᵖ(|z|ᵖ + |w|ᵖ) makes |f + g|ᵖ integrable. At p = 1 the
// inequality is |f + g| ≤ |f| + |g| integrated. For p > 1 it turns on the
// power h = |f + g|^(p−1): multiplying |f + g| ≤ |f| + |g| by h bounds
// |f + g|ᵖ by |f·h| + |g·h|, and h lies in L^q for the conjugate exponent
// q = p/(p − 1), with h^q = |f + g|ᵖ and so ‖h‖_q = ‖f + g‖ₚ^(p−1). Hölder's
// inequality on each product then gives
// ‖f + g‖ₚᵖ ≤ (‖f‖ₚ + ‖g‖ₚ)·‖f + g‖ₚ^(p−1), and dividing by ‖f + g‖ₚ^(p−1),
// where ‖f + g‖ₚ is not 0, leaves the inequality.
var LpMinkowski = lpMinkowskiThm{family.Add(registry.ProofEntry{
	Name: "LpMinkowski",
	Key:  "prop_bf4ff27d42116ad0",
	Build: family.Theorem(Statement{
		Binders: "∀Ω:set(A). " +
			"∀S:set(set(A)). " +
			"∀μ:(set(A) → extended_nonneg_real). " +
			"∀p:real. " +
			"∀f g:(A → complex).",
		Hypotheses: []string{
			"measure_on(Ω, S, μ)",
			"&1 ≤ p",
			"f ∈ lp_functions(Ω, S, μ, p)",
			"g ∈ lp_functions(Ω, S, μ, p)",
		},
		Conclusion: "(λx:A. f(x) + g(x)) ∈ lp_functions(Ω, S, μ, p) ∧ " +
			"lp_seminorm(Ω, S, μ, p, λx:A. f(x) + g(x)) ≤ " +
			"lp_seminorm(Ω, S, μ, p, f) + lp_seminorm(Ω, S, μ, p, g)",
		Abbrev: Abbrev{
			{Name: "v", Text: "lp_seminorm(Ω, S, μ, p)"},
		},
	}, func(
		a *Argument,
		Ω *Expr[Set[A]],
		S *Expr[Set[Set[A]]],
		μ *Arrow[Set[A], ExtendedNonnegReal],
		p *Expr[Real],
		f, g *Arrow[A, Complex],
		measure, exponent, fIn, gIn Fact,
	) {
		sigma := measure_space.MeasureSigmaAlgebra.Read(measure).AsFact()
		positive := a.Have(
			"the exponent is positive",
			"&0 < p",
			ByArith(exponent))
		powerMeasurable := modulusPowerMeasurable(a, Ω, S, sigma)
		integrateBound := a.Have(
			"an integrable function below the sum of two integrable "+
				"functions has integral at most the sum of theirs",
			Statement{
				Binders: "∀w u t:(A → real).",
				Hypotheses: []string{
					"real_integrable(Ω, S, μ, w)",
					"real_integrable(Ω, S, μ, u)",
					"real_integrable(Ω, S, μ, t)",
					"∀x:A. x ∈ Ω ⇒ w(x) ≤ u(x) + t(x)",
				},
				Conclusion: "measure_integral(Ω, S, μ, w) ≤ " +
					"measure_integral(Ω, S, μ, u) + measure_integral(Ω, S, μ, t)",
			},
			Derive(func(b *Argument) {
				w := b.FixAs[Fun[A, Real]]("w")
				u := b.FixAs[Fun[A, Real]]("u")
				t := b.FixAs[Fun[A, Real]]("t")
				bounds := b.Assume()
				b.Show(
					"integrate the pointwise inequality and split the integral of the sum",
					By(
						measure,
						bounds,
						measure_integral.IntegrableAdd.At(Ω, S, μ, u, t),
						measure_integral.IntegralMono.At(Ω, S, μ, w, b.TermAs[Fun[A, Real]]("λx:A. u(x) + t(x)")),
						measure_integral.IntegralAdd.At(Ω, S, μ, u, t)))
			}))
		s, sumDef := a.LetAs[Fun[A, Complex]]("s", "λx:A. f(x) + g(x)")
		powerS := a.TermAs[Fun[A, Real]]("«absPow»(p, s)")
		powerF := a.TermAs[Fun[A, Real]]("«absPow»(p, f)")
		powerG := a.TermAs[Fun[A, Real]]("«absPow»(p, g)")
		normS := a.TermAs[Real]("«v»(s)")
		two := a.TermAs[Real]("&2")
		factor := a.TermAs[Real]("real_rpow(&2, p)")
		parts := a.Have(
			"f and g are measurable and vanish off Ω",
			"complex_measurable(Ω, S, f) ∧ complex_measurable(Ω, S, g) ∧ (∀x:A. x ∉ Ω ⇒ f(x) = &0 ∧ g(x) = &0)",
			BySets(
				fIn,
				gIn,
				LpFunctionsDef.At(Ω, S, μ, p),
				almost_everywhere_function.MeasurableFunctionsDef.At(Ω, S)))
		vanishes := a.Have(
			"so f + g vanishes off Ω, where it is 0 + 0",
			"∀x:A. x ∉ Ω ⇒ s(x) = &0",
			a.ForEach(func(x *Expr[A]) Action {
				return ByArith(sumDef, parts)
			}))
		sumMeasurable := a.Have(
			"and, a sum of measurable functions, f + g is measurable",
			"s ∈ measurable_functions(Ω, S)",
			BySets(
				sumDef,
				sigma,
				parts,
				vanishes,
				complex_measure_integral.ComplexMeasurableAdd.At(Ω, S, f, g),
				almost_everywhere_function.MeasurableFunctionsDef.At(Ω, S)))
		orderedBound := a.Have(
			"for 0 ≤ u ≤ v, a number r between 0 and u + v is at most 2v, so rᵖ ≤ 2ᵖvᵖ ≤ 2ᵖ(uᵖ + vᵖ)",
			Statement{
				Binders:    "∀u v r:real.",
				Hypotheses: []string{"&0 ≤ u", "u ≤ v", "&0 ≤ r", "r ≤ u + v"},
				Conclusion: "real_rpow(r, p) ≤ real_rpow(&2, p) * (real_rpow(u, p) + real_rpow(v, p))",
			},
			Derive(func(b *Argument) {
				u := b.FixAs[Real]("u")
				v := b.FixAs[Real]("v")
				r := b.FixAs[Real]("r")
				given := b.Assume()
				powered := b.Have(
					"r ≤ 2v, so rᵖ ≤ (2v)ᵖ = 2ᵖvᵖ",
					"real_rpow(r, p) ≤ real_rpow(&2, p) * real_rpow(v, p)",
					ByArith(
						given,
						positive,
						real_rpow.RpowLessEqBase.At(r, b.TermAs[Real]("&2 * v"), p),
						real_rpow.RpowMulBase.At(two, v, p)))
				b.Show(
					"and 2ᵖvᵖ ≤ 2ᵖ(uᵖ + vᵖ), uᵖ and 2ᵖ being nonnegative",
					ByArith(
						powered,
						real_rpow.RpowNonneg.At(u, p),
						real_rpow.RpowNonneg.At(two, p),
						real_order_ring.LessEqMulLeft.At(
							factor,
							b.TermAs[Real]("real_rpow(v, p)"),
							b.TermAs[Real]("real_rpow(u, p) + real_rpow(v, p)"))))
			}))
		sumPowerBound := a.Have(
			"so |z + w|ᵖ ≤ 2ᵖ(|z|ᵖ + |w|ᵖ), the bound read in whichever order |z| and |w| come",
			"∀z w:complex. real_rpow(|z + w|, p) ≤ real_rpow(&2, p) * (real_rpow(|z|, p) + real_rpow(|w|, p))",
			Derive(func(b *Argument) {
				z := b.FixAs[Complex]("z")
				w := b.FixAs[Complex]("w")
				absZ := b.TermAs[Real]("|z|")
				absW := b.TermAs[Real]("|w|")
				absSum := b.TermAs[Real]("|z + w|")
				b.Show(
					"|z + w| ≤ |z| + |w|, and |z| ≤ |w| or |w| ≤ |z|",
					ByArith(
						complex_abs.AbsTriangle.At(z, w),
						complex_abs.AbsNonneg.At(z),
						complex_abs.AbsNonneg.At(w),
						complex_abs.AbsNonneg.At(b.TermAs[Complex]("z + w")),
						orderedBound.At(absZ, absW, absSum),
						orderedBound.At(absW, absZ, absSum)))
			}))
		dominant := a.Have(
			"2ᵖ(|f|ᵖ + |g|ᵖ) is integrable, |f|ᵖ and |g|ᵖ being so",
			"real_integrable(Ω, S, μ, λx:A. real_rpow(&2, p) * («absPow»(p, f, x) + «absPow»(p, g, x)))",
			By(
				fIn,
				gIn,
				positive,
				sigma,
				measure,
				LpPowerIntegral.At(Ω, S, μ, p, f),
				LpPowerIntegral.At(Ω, S, μ, p, g),
				measure_integral.IntegrableAdd.At(Ω, S, μ, powerF, powerG),
				measure_integral.IntegrableScale.At(
					Ω, S, μ, a.TermAs[Fun[A, Real]]("λx:A. «absPow»(p, f, x) + «absPow»(p, g, x)"), factor)))
		dominated := a.Have(
			"and it bounds |f + g|ᵖ",
			"∀x:A. x ∈ Ω ⇒ |«absPow»(p, s, x)| ≤ real_rpow(&2, p) * («absPow»(p, f, x) + «absPow»(p, g, x))",
			Derive(func(b *Argument) {
				x := b.FixAs[A]("x")
				b.Assume()
				b.Show(
					"|f(x) + g(x)|ᵖ, nonnegative, is its own absolute value",
					By(
						sumDef,
						sumPowerBound.At(f.Apply(x), g.Apply(x)),
						real_rpow.RpowNonneg.At(b.TermAs[Real]("|s(x)|"), p),
						real_sgn_abs.AbsFixedIffNonneg.At(b.TermAs[Real]("«absPow»(p, s, x)"))))
			}))
		powerIntegrable := a.Have(
			"so |f + g|ᵖ, measurable, is integrable by domination",
			"real_integrable(Ω, S, μ, «absPow»(p, s))",
			By(
				positive,
				sumMeasurable,
				dominant,
				dominated,
				powerMeasurable.At(p, s),
				measure_integral.IntegrableDominated.At(
					Ω,
					S,
					μ,
					powerS,
					a.TermAs[Fun[A, Real]]("λx:A. real_rpow(&2, p) * («absPow»(p, f, x) + «absPow»(p, g, x))"))))
		sumIn := a.Have(
			"so f + g lies in Lᵖ",
			"s ∈ lp_functions(Ω, S, μ, p)",
			By(sumMeasurable, powerIntegrable, LpFunctionsOfIntegrablePower.At(Ω, S, μ, p, s)))
		absTriangle := a.Have(
			"pointwise, |f + g| ≤ |f| + |g|",
			"∀x:A. |s(x)| ≤ |f(x)| + |g(x)|",
			a.ForEach(func(x *Expr[A]) Action {
				return By(Normalized, sumDef, complex_abs.AbsTriangle.At(f.Apply(x), g.Apply(x)))
			}))
		triangle := a.Have(
			"Minkowski's inequality",
			"«v»(s) ≤ «v»(f) + «v»(g)",
			Derive(func(b *Argument) {
				b.Cases(b.Term("p = &1"))
				b.When(
					"at p = 1, integrate |f + g| ≤ |f| + |g|",
					func(c *Argument, one Fact) {
						pointwise := c.Have(
							"the first powers keep the pointwise bound",
							"∀x:A. x ∈ Ω ⇒ «absPow»(p, s, x) ≤ «absPow»(p, f, x) + «absPow»(p, g, x)",
							Derive(func(d *Argument) {
								x := d.FixAs[A]("x")
								d.Assume()
								d.Show(
									"the first power of each modulus is the modulus",
									ByArith(
										one,
										absTriangle.At(x),
										complex_abs.AbsNonneg.At(d.TermAs[Complex]("s(x)")),
										complex_abs.AbsNonneg.At(f.Apply(x)),
										complex_abs.AbsNonneg.At(g.Apply(x)),
										real_rpow.RpowOneExponent.At(d.TermAs[Real]("|s(x)|")),
										real_rpow.RpowOneExponent.At(d.TermAs[Real]("|f(x)|")),
										real_rpow.RpowOneExponent.At(d.TermAs[Real]("|g(x)|"))))
							}))
						integral := c.Have(
							"so the integrals keep it",
							"measure_integral(Ω, S, μ, «absPow»(p, s)) ≤ "+
								"measure_integral(Ω, S, μ, «absPow»(p, f)) + measure_integral(Ω, S, μ, «absPow»(p, g))",
							By(
								fIn,
								gIn,
								sumIn,
								sigma,
								positive,
								pointwise,
								integrateBound.At(powerS, powerF, powerG),
								LpPowerIntegral.At(Ω, S, μ, p, s),
								LpPowerIntegral.At(Ω, S, μ, p, f),
								LpPowerIntegral.At(Ω, S, μ, p, g)))
						firstPower := c.Have(
							"at p = 1, ∫|u| = ‖u‖₁",
							Statement{
								Binders:    "∀u:(A → complex).",
								Hypotheses: []string{"u ∈ lp_functions(Ω, S, μ, p)"},
								Conclusion: "measure_integral(Ω, S, μ, «absPow»(p, u)) = «v»(u)",
							},
							Derive(func(d *Argument) {
								u := d.FixAs[Fun[A, Complex]]("u")
								uIn := d.Assume()
								d.Show(
									"∫|u| = ‖u‖₁¹ = ‖u‖₁",
									ByArith(
										one,
										sigma,
										positive,
										uIn,
										LpPowerIntegral.At(Ω, S, μ, p, u),
										LpSeminormNonneg.At(Ω, S, μ, p, u),
										real_rpow.RpowOneExponent.At(d.TermAs[Real]("«v»(u)"))))
							}))
						c.Show(
							"which, at p = 1, is ‖f + g‖₁ ≤ ‖f‖₁ + ‖g‖₁",
							ByArith(integral, sumIn, fIn, gIn, firstPower.At(s), firstPower.At(f), firstPower.At(g)))
					})
				b.Otherwise(
					"for p > 1, bound |f + g|ᵖ by |f|·|f + g|^(p−1) + "+
						"|g|·|f + g|^(p−1) and apply Hölder's inequality to each",
					func(c *Argument, aboveOne Fact) {
						q, qDef := c.LetAs[Real]("q", "p / (p - &1)")
						lower := c.TermAs[Real]("p - &1")
						conjugate := c.Have(
							"q = p/(p − 1) is the exponent conjugate to p, and (p − 1)q = p",
							"&1 < p ∧ &1 < q ∧ &0 < p - &1 ∧ &0 < q ∧ (p - &1) * q = p ∧ real_inv(p) + real_inv(q) = &1",
							Simp(Fwd(qDef)),
							ByArith(exponent, aboveOne))
						h, hDef := c.LetAs[Fun[A, Complex]]("h", "λx:A. complex_of_real(«absPow»(p - &1, s, x))")
						normH := c.TermAs[Real]("lp_seminorm(Ω, S, μ, q, h)")
						hFactor := c.TermAs[Real]("real_rpow(«v»(s), p - &1)")
						hMeasurable := c.Have(
							"h = |f + g|^(p−1) is measurable: its real part is "+
								"a positive power of |f + g|, its imaginary part 0",
							"complex_measurable(Ω, S, h)",
							Simp(Fwd(hDef), Fwd(complex_measure_integral.ComplexMeasurableDef), Fwd(complex_field.PartsOfReal)),
							By(
								sigma,
								sumMeasurable,
								conjugate,
								powerMeasurable.At(lower, s),
								measurable_function.RealMeasurableConst.At(Ω, S, c.TermAs[Real]("&0"))))
						hOutside := c.Have(
							"h vanishes off Ω, where f + g does",
							"∀x:A. x ∉ Ω ⇒ h(x) = complex_of_real(&0)",
							Derive(func(d *Argument) {
								x := d.FixAs[A]("x")
								outside := d.Assume()
								d.Show(
									"a positive power of 0 is 0",
									ByArith(hDef, outside, vanishes.At(x), conjugate, real_rpow.RpowZeroBase.At(lower)))
							}))
						hRep := c.Have(
							"so h is a measurable function vanishing off Ω",
							"h ∈ measurable_functions(Ω, S)",
							BySets(hMeasurable, hOutside, almost_everywhere_function.MeasurableFunctionsDef.At(Ω, S)))
						hModulus := c.Have(
							"|h| = |f + g|^(p−1), a nonnegative real",
							"∀x:A. |h(x)| = «absPow»(p - &1, s, x)",
							Derive(func(d *Argument) {
								d.FixAs[A]("x")
								d.Show(
									"the embedding of a nonnegative real keeps it as its modulus",
									By(
										Normalized,
										hDef,
										real_rpow.RpowNonneg.At(d.TermAs[Real]("|s(x)|"), lower),
										complex_abs.AbsOfNonnegReal.At(d.TermAs[Real]("«absPow»(p - &1, s, x)"))))
							}))
						equalPowerFunctions := c.Have(
							"|h|^q = |f + g|ᵖ",
							"«absPow»(q, h) = «absPow»(p, s)",
							Funext(),
							Derive(func(d *Argument) {
								x := d.FixAs[A]("x")
								d.Show(
									"powers compose, and (p − 1)q = p",
									By(
										conjugate,
										hModulus.At(x),
										complex_abs.AbsNonneg.At(d.TermAs[Complex]("s(x)")),
										real_rpow.RpowRpow.At(d.TermAs[Real]("|s(x)|"), lower, q)))
							}))
						hIn := c.Have(
							"so h lies in L^q, its qth power being the integrable |f + g|ᵖ",
							"h ∈ lp_functions(Ω, S, μ, q)",
							By(
								sigma,
								positive,
								sumIn,
								hRep,
								equalPowerFunctions,
								LpFunctionsOfIntegrablePower.At(Ω, S, μ, q, h),
								LpPowerIntegral.At(Ω, S, μ, p, s)))
						hPower := c.Simplified(
							GroupPremises(sigma, conjugate, hIn, LpPowerIntegral.At(Ω, S, μ, q, h)),
							Fwd(equalPowerFunctions))
						equalNormPowers := c.Have(
							"and ‖h‖_q^q = ∫|h|^q = ∫|f + g|ᵖ = ‖f + g‖ₚᵖ",
							"real_rpow(lp_seminorm(Ω, S, μ, q, h), q) = real_rpow(«v»(s), p)",
							By(hPower, sigma, positive, sumIn, LpPowerIntegral.At(Ω, S, μ, p, s)))
						hNorm := c.Have(
							"so ‖h‖_q = ‖f + g‖ₚ^(p−1), both sides of ‖h‖_q^q = (‖f + g‖ₚ^(p−1))^q being nonnegative",
							"lp_seminorm(Ω, S, μ, q, h) = real_rpow(«v»(s), p - &1)",
							By(
								conjugate,
								equalNormPowers,
								real_rpow.RpowBaseInjective.At(normH, hFactor, q),
								LpSeminormNonneg.At(Ω, S, μ, p, s),
								LpSeminormNonneg.At(Ω, S, μ, q, h),
								real_rpow.RpowNonneg.At(normS, lower),
								real_rpow.RpowRpow.At(normS, lower, q)))
						exponents := c.Have(
							"one more power gives exponent p",
							"p - &1 + &1 = p",
							ByArith())
						productBound := c.Have(
							"multiplying |f + g| ≤ |f| + |g| by |h| = |f + g|^(p−1) bounds |f + g|ᵖ by |f·h| + |g·h|",
							"∀x:A. x ∈ Ω ⇒ «absPow»(p, s, x) ≤ |f(x) * h(x)| + |g(x) * h(x)|",
							Derive(func(d *Argument) {
								x := d.FixAs[A]("x")
								d.Assume()
								hx := d.TermAs[Complex]("h(x)")
								absS := d.TermAs[Real]("|s(x)|")
								hValue := d.TermAs[Real]("«absPow»(p - &1, s, x)")
								scaledTriangle := d.Have(
									"|f + g|^(p−1) is nonnegative, so it keeps the triangle inequality",
									"|s(x)| * «absPow»(p - &1, s, x) ≤ (|f(x)| + |g(x)|) * «absPow»(p - &1, s, x)",
									By(
										absTriangle.At(x),
										real_rpow.RpowNonneg.At(absS, lower),
										real_order_ring.LessEqMulRight.At(absS, d.TermAs[Real]("|f(x)| + |g(x)|"), hValue)))
								d.Show(
									"the left side is |f + g|ᵖ, and the right side the moduli of f·h and g·h",
									ByArith(
										conjugate,
										exponents,
										scaledTriangle,
										hModulus.At(x),
										complex_abs.AbsNonneg.At(d.TermAs[Complex]("s(x)")),
										real_rpow.RpowAddOne.At(absS, lower),
										complex_abs.AbsMul.At(f.Apply(x), hx),
										complex_abs.AbsMul.At(g.Apply(x), hx)))
							}))
						holder := c.Have(
							"Hölder's inequality bounds ∫|f·h| by ‖f‖ₚ‖h‖_q and ∫|g·h| by ‖g‖ₚ‖h‖_q",
							"real_integrable(Ω, S, μ, λx:A. |f(x) * h(x)|) ∧ "+
								"real_integrable(Ω, S, μ, λx:A. |g(x) * h(x)|) ∧ "+
								"measure_integral(Ω, S, μ, λx:A. |f(x) * h(x)|) ≤ «v»(f) * lp_seminorm(Ω, S, μ, q, h) ∧ "+
								"measure_integral(Ω, S, μ, λx:A. |g(x) * h(x)|) ≤ «v»(g) * lp_seminorm(Ω, S, μ, q, h)",
							By(
								measure,
								conjugate,
								fIn,
								gIn,
								hIn,
								LpHolder.At(Ω, S, μ, p, q, f, h),
								LpHolder.At(Ω, S, μ, p, q, g, h),
								complex_measure_integral.ComplexIntegrableDef.At(
									Ω, S, μ, c.TermAs[Fun[A, Complex]]("λx:A. f(x) * h(x)")),
								complex_measure_integral.ComplexIntegrableDef.At(
									Ω, S, μ, c.TermAs[Fun[A, Complex]]("λx:A. g(x) * h(x)"))))
						sumIntegral := c.Have(
							"integrating the bound, ∫|f + g|ᵖ ≤ ∫|f·h| + ∫|g·h|",
							"measure_integral(Ω, S, μ, «absPow»(p, s)) ≤ "+
								"measure_integral(Ω, S, μ, λx:A. |f(x) * h(x)|) + measure_integral(Ω, S, μ, λx:A. |g(x) * h(x)|)",
							By(
								sigma,
								positive,
								sumIn,
								holder,
								productBound,
								integrateBound.At(
									powerS,
									c.TermAs[Fun[A, Real]]("λx:A. |f(x) * h(x)|"),
									c.TermAs[Fun[A, Real]]("λx:A. |g(x) * h(x)|")),
								LpPowerIntegral.At(Ω, S, μ, p, s)))
						powerBound := c.Have(
							"so ‖f + g‖ₚᵖ ≤ (‖f‖ₚ + ‖g‖ₚ)·‖f + g‖ₚ^(p−1)",
							"real_rpow(«v»(s), p) ≤ («v»(f) + «v»(g)) * real_rpow(«v»(s), p - &1)",
							ByArith(sigma, positive, sumIn, hNorm, holder, sumIntegral, LpPowerIntegral.At(Ω, S, μ, p, s)))
						c.Cases(c.Term("«v»(s) = &0"))
						c.When(
							"if ‖f + g‖ₚ = 0 the inequality holds, the right side being nonnegative",
							func(d *Argument, vanish Fact) {
								d.Show(
									"‖f‖ₚ and ‖g‖ₚ are nonnegative",
									ByArith(vanish, LpSeminormNonneg.At(Ω, S, μ, p, f), LpSeminormNonneg.At(Ω, S, μ, p, g)))
							})
						c.Otherwise(
							"otherwise divide by the positive ‖f + g‖ₚ^(p−1)",
							func(d *Argument, nonzero Fact) {
								positiveFactor := d.Have(
									"‖f + g‖ₚ^(p−1) is positive",
									"&0 < real_rpow(«v»(s), p - &1)",
									ByArith(nonzero, LpSeminormNonneg.At(Ω, S, μ, p, s), real_rpow.RpowPositive.At(normS, lower)))
								factored := d.Have(
									"‖f + g‖ₚᵖ = ‖f + g‖ₚ·‖f + g‖ₚ^(p−1)",
									"real_rpow(«v»(s), p) = «v»(s) * real_rpow(«v»(s), p - &1)",
									ByArith(
										conjugate,
										exponents,
										LpSeminormNonneg.At(Ω, S, μ, p, s),
										real_rpow.RpowAddOne.At(normS, lower)))
								d.Show(
									"cancel the positive factor",
									ByArith(positiveFactor, powerBound, factored))
							})
					})
			}))
		a.Show(
			"f + g lies in Lᵖ, and Minkowski's inequality holds",
			By(sumIn, triangle))
	}),
})}

// LpSeminorm — for p ≥ 1 the functions of Lᵖ form a submodule of the
// measurable functions, ‖·‖ₚ is a seminorm on it, and its kernel is the
// null functions. Minkowski's inequality gives closure under addition and
// the triangle inequality. A scalar multiple cf has |cf|ᵖ = |c|ᵖ|f|ᵖ, so
// pulling |c|ᵖ out of the integral gives ‖cf‖ₚᵖ = (|c|·‖f‖ₚ)ᵖ, and
// cancelling the pth power of the two nonnegative sides gives
// ‖cf‖ₚ = |c|·‖f‖ₚ. A null function has |f|ᵖ = 0 almost everywhere, so it
// lies in Lᵖ, and there ‖f‖ₚ = 0 exactly when f vanishes almost everywhere,
// which identifies the kernel.
var LpSeminorm = lpSeminormThm{family.Add(registry.ProofEntry{
	Name: "LpSeminorm",
	Reading: "1 ≤ p is load-bearing: at p = 0 the zero function " +
		"has seminorm one, and Minkowski fails for 0 < p < 1.",
	Key: "prop_2867f2f66aac9467",
	Build: family.Theorem(Statement{
		Binders:    "∀Ω:set(A). ∀S:set(set(A)). ∀μ:(set(A) → extended_nonneg_real). ∀p:real.",
		Hypotheses: []string{"measure_on(Ω, S, μ)", "&1 ≤ p"},
		Conclusion: "submodule(complex_ring, " +
			"    measurable_function_module(Ω, S), " +
			"    lp_functions(Ω, S, μ, p)) ∧ " +
			"complex_seminorm(lp_function_module(Ω, S, μ, p), lp_seminorm(Ω, S, μ, p)) ∧ " +
			"seminorm_kernel(lp_function_module(Ω, S, μ, p), lp_seminorm(Ω, S, μ, p)) = " +
			"null_functions(Ω, S, μ)",
		Abbrev: Abbrev{
			{Name: "P", Text: "lp_functions(Ω, S, μ, p)"},
			{Name: "M", Text: "lp_function_module(Ω, S, μ, p)"},
			{Name: "v", Text: "lp_seminorm(Ω, S, μ, p)"},
		},
	}, func(
		a *Argument,
		Ω *Expr[Set[A]],
		S *Expr[Set[Set[A]]],
		μ *Arrow[Set[A], ExtendedNonnegReal],
		p *Expr[Real],
		measure, exponent Fact,
	) {
		M := a.TermAs[module_record.ModuleOps[Complex, Fun[A, Complex]]]("«M»")
		v := a.TermAs[Fun[Fun[A, Complex], Real]]("«v»")
		P := a.TermAs[Set[Fun[A, Complex]]]("«P»")
		sigma := measure_space.MeasureSigmaAlgebra.Read(measure).AsFact()
		positive := a.Have(
			"the exponent is positive",
			"&0 < p",
			ByArith(exponent))
		restriction := a.Have(
			"restriction selects the carrier and preserves the module operations",
			"«M».carrier = «P» ∧ "+
				"«M».add = measurable_function_module(Ω, S).add ∧ "+
				"«M».smul = measurable_function_module(Ω, S).smul ∧ "+
				"«M».zero = measurable_function_module(Ω, S).zero ∧ "+
				"measurable_function_module(Ω, S).carrier = measurable_functions(Ω, S)",
			Simp(
				Fwd(LpFunctionModuleDef),
				Fwd(almost_everywhere_function.MeasurableFunctionModuleDef),
				Fwd(module_record.RestrictModuleFields)),
			Basic())
		powerMeasurable := modulusPowerMeasurable(a, Ω, S, sigma)
		nullInLp := a.Have(
			"a null representative has finite power integral",
			"∀f:(A → complex). f ∈ null_functions(Ω, S, μ) ⇒ f ∈ «P»",
			Derive(func(b *Argument) {
				f := b.FixAs[Fun[A, Complex]]("f")
				null := b.Assume()
				nullFacts := b.Have(
					"a null representative is measurable and vanishes almost everywhere",
					"f ∈ measurable_functions(Ω, S) ∧ measure_ae(Ω, S, μ, λx:A. f(x) = complex_of_real(&0))",
					BySets(null, almost_everywhere_function.NullFunctionsDef.At(Ω, S, μ)))
				lift := b.TermAs[Fun[A, ExtendedNonnegReal]]("λx:A. extended_of_real(«absPow»(p, f, x))")
				measurablePower := b.Have(
					"the embedded power is measurable",
					"extended_measurable(Ω, S, λx:A. extended_of_real(«absPow»(p, f, x)))",
					By(
						nullFacts,
						positive,
						sigma,
						powerMeasurable.At(p, f),
						measurable_function.ExtendedMeasurableOfReal.At(Ω, S, b.TermAs[Fun[A, Real]]("«absPow»(p, f)"))))
				zeros := b.Have(
					"the power vanishes wherever the representative vanishes",
					"∀x:A. x ∈ Ω ∧ f(x) = complex_of_real(&0) ⇒ extended_of_real(«absPow»(p, f, x)) = &0",
					Derive(func(c *Argument) {
						c.FixAs[A]("x")
						atZero := c.Assume()
						c.Show(
							"zero to a positive power is zero",
							ByArith(positive, atZero, real_rpow.RpowZeroBase.At(p)))
					}))
				zeroIntegral := b.Have(
					"the power vanishes almost everywhere and has integral zero",
					"«absPowIntegral»(Ω, S, μ, p, f) = extended_of_real(&0)",
					By(
						nullFacts,
						zeros,
						measurablePower,
						measure,
						measure_space.AEMono.At(Ω, S, μ,
							b.TermAs[Set[A]]("λx:A. f(x) = complex_of_real(&0)"),
							b.TermAs[Set[A]]("λx:A. extended_of_real(«absPow»(p, f, x)) = &0")),
						nonneg_integral.IntegralZeroIffAE.At(Ω, S, μ, lift)))
				b.Show(
					"zero is finite",
					BySets(
						nullFacts,
						zeroIntegral,
						LpFunctionsDef.At(Ω, S, μ, p),
						extended_nonneg_real.ZeroNotInfinity))
			}))
		kernel := a.Have(
			"the kernel consists of the normalized measurable null functions",
			"seminorm_kernel(«M», «v») = null_functions(Ω, S, μ)",
			Simp(Fwd(set_basic.Extension)),
			Derive(func(b *Argument) {
				f := b.FixAs[Fun[A, Complex]]("f")
				b.Show(
					"on the p-integrable carrier, zero seminorm is equivalent to vanishing almost everywhere",
					BySets(
						measure,
						positive,
						nullInLp.At(f),
						hilbert_space.SeminormKernelDef.At(M, v),
						almost_everywhere_function.NullFunctionsDef.At(Ω, S, μ),
						LpFunctionsDef.At(Ω, S, μ, p),
						LpSeminormZeroIffAE.At(Ω, S, μ, p, f)))
			}))
		ambient := a.Have(
			"the measurable representatives form a complex module",
			"module_on(complex_ring, measurable_function_module(Ω, S))",
			By(sigma, almost_everywhere_function.MeasurableFunctionModule.At(Ω, S)))
		additive := module.AddGroupOn.Read(ambient)
		within := a.Have(
			"p-integrable representatives lie in the ambient carrier",
			"«P» ⊆ measurable_function_module(Ω, S).carrier",
			BySets(LpFunctionsDef.At(Ω, S, μ, p)))
		vanishingZero := a.Have(
			"the zero vector vanishes pointwise",
			"∀x:A. measurable_function_module(Ω, S).zero(x) = complex_of_real(&0)",
			Simp(
				Fwd(almost_everywhere_function.MeasurableFunctionModuleDef),
				Fwd(complex_field.ComplexRingDef),
				Fwd(module_record.RestrictModuleFields),
				Fwd(function_module.FunZeroDef)),
			Basic())
		nullZero := a.Have(
			"the zero vector is a null representative",
			"measurable_function_module(Ω, S).zero ∈ null_functions(Ω, S, μ)",
			BySets(
				measure,
				vanishingZero,
				group.OneIn.Read(additive),
				measure_space.AEOfEverywhere.At(Ω, S, μ,
					a.TermAs[Set[A]]("λx:A. measurable_function_module(Ω, S).zero(x) = complex_of_real(&0)")),
				almost_everywhere_function.NullFunctionsDef.At(Ω, S, μ)))
		zeroIn := a.Have(
			"so it lies in Lᵖ, as every null function does",
			"measurable_function_module(Ω, S).zero ∈ «P»",
			By(nullZero, nullInLp.At(a.TermAs[Fun[A, Complex]]("measurable_function_module(Ω, S).zero"))))
		zeroNorm := a.Have(
			"and the zero of the Lᵖ function module, the same function, lies in the kernel: its seminorm is 0",
			"«v»(«M».zero) = &0",
			BySets(nullZero, kernel, hilbert_space.SeminormKernelDef.At(M, v)))
		powerScale := a.Have(
			"the power of a scaled modulus splits into a scalar factor and the original power",
			"∀c z:complex. real_rpow(|c * z|, p) = real_rpow(|c|, p) * real_rpow(|z|, p)",
			Derive(func(b *Argument) {
				c := b.FixAs[Complex]("c")
				z := b.FixAs[Complex]("z")
				b.Show(
					"the modulus and the power of nonnegative bases both multiply",
					By(
						complex_abs.AbsMul.At(c, z),
						complex_abs.AbsNonneg.At(c),
						complex_abs.AbsNonneg.At(z),
						real_rpow.RpowMulBase.At(b.TermAs[Real]("|c|"), b.TermAs[Real]("|z|"), p)))
			}))
		scaled := a.Have(
			"scaling preserves p-integrability and multiplies the seminorm by the scalar modulus",
			Statement{
				Binders:    "∀c:complex. ∀f:(A → complex).",
				Hypotheses: []string{"f ∈ «P»"},
				Conclusion: "measurable_function_module(Ω, S).smul(c, f) ∈ «P» ∧ " +
					"«v»(measurable_function_module(Ω, S).smul(c, f)) = |c| * «v»(f)",
			},
			Derive(func(b *Argument) {
				c := b.FixAs[Complex]("c")
				f := b.FixAs[Fun[A, Complex]]("f")
				inLp := b.Assume()
				cf := b.TermAs[Fun[A, Complex]]("measurable_function_module(Ω, S).smul(c, f)")
				fPow := b.TermAs[Fun[A, Real]]("«absPow»(p, f)")
				factor := b.TermAs[Real]("real_rpow(|c|, p)")
				absC := b.TermAs[Real]("|c|")
				normF := b.TermAs[Real]("«v»(f)")
				scaledMeas := b.Have(
					"the ambient module contains the scalar multiple",
					"measurable_function_module(Ω, S).smul(c, f) ∈ measurable_functions(Ω, S)",
					BySets(inLp, within, module.SmulIn.Read(ambient).AsFact().At(c, f)))
				powers := b.Have(
					"its power function is a scalar multiple of the original power",
					"«absPow»(p, measurable_function_module(Ω, S).smul(c, f)) = "+
						"(λx:A. real_rpow(|c|, p) * «absPow»(p, f, x))",
					Funext(),
					Derive(func(d *Argument) {
						d.FixAs[A]("x")
						d.Show(
							"read scaling pointwise and split the product of the moduli",
							Simp(
								Fwd(almost_everywhere_function.MeasurableFunctionModuleDef),
								Fwd(module_record.RestrictModuleFields),
								Fwd(function_module.FunSmulDef),
								Fwd(complex_field.ComplexRingDef)),
							By(powerScale.At(c, d.TermAs[Complex]("f(x)"))))
					}))
				integrable := b.Have(
					"a constant multiple of the integrable power is integrable",
					"real_integrable(Ω, S, μ, «absPow»(p, measurable_function_module(Ω, S).smul(c, f)))",
					By(
						inLp,
						sigma,
						measure,
						positive,
						powers,
						LpPowerIntegral.At(Ω, S, μ, p, f),
						measure_integral.IntegrableScale.At(Ω, S, μ, fPow, factor)))
				scaledIn := b.Have(
					"the scalar multiple lies in Lᵖ",
					"measurable_function_module(Ω, S).smul(c, f) ∈ «P»",
					By(scaledMeas, integrable, LpFunctionsOfIntegrablePower.At(Ω, S, μ, p, cf)))
				equalPowers := b.Have(
					"moving the scalar factor out of the integral gives equality of the pth powers",
					"real_rpow(«v»(measurable_function_module(Ω, S).smul(c, f)), p) = real_rpow(|c| * «v»(f), p)",
					By(
						inLp,
						scaledIn,
						sigma,
						positive,
						measure,
						powers,
						LpPowerIntegral.At(Ω, S, μ, p, f),
						LpPowerIntegral.At(Ω, S, μ, p, cf),
						measure_integral.IntegralScale.At(Ω, S, μ, fPow, factor),
						LpSeminormNonneg.At(Ω, S, μ, p, f),
						complex_abs.AbsNonneg.At(c),
						real_rpow.RpowMulBase.At(absC, normF, p)))
				b.Show(
					"both sides are nonnegative, so cancel the pth power",
					By(
						scaledIn,
						positive,
						equalPowers,
						real_rpow.RpowBaseInjective.At(
							b.TermAs[Real]("«v»(measurable_function_module(Ω, S).smul(c, f))"),
							b.TermAs[Real]("|c| * «v»(f)"),
							p),
						LpSeminormNonneg.At(Ω, S, μ, p, f),
						LpSeminormNonneg.At(Ω, S, μ, p, cf),
						complex_abs.AbsNonneg.At(c),
						real_construction.LessEqMul.At(absC, normF)))
			}))
		pointwiseAdd := a.Have(
			"the ambient addition is pointwise",
			"∀f g:(A → complex). measurable_function_module(Ω, S).add(f, g) = (λx:A. f(x) + g(x))",
			Simp(
				Fwd(almost_everywhere_function.MeasurableFunctionModuleDef),
				Fwd(module_record.RestrictModuleFields),
				Fwd(function_module.FunAddDef),
				Fwd(complex_field.ComplexRingDef)),
			Basic())
		minkowski := a.Have(
			"so Lᵖ is closed under the ambient addition, with Minkowski's inequality",
			Statement{
				Binders:    "∀f g:(A → complex).",
				Hypotheses: []string{"f ∈ «P»", "g ∈ «P»"},
				Conclusion: "measurable_function_module(Ω, S).add(f, g) ∈ «P» ∧ " +
					"«v»(measurable_function_module(Ω, S).add(f, g)) ≤ «v»(f) + «v»(g)",
			},
			Derive(func(b *Argument) {
				f := b.FixAs[Fun[A, Complex]]("f")
				g := b.FixAs[Fun[A, Complex]]("g")
				members := b.Assume()
				b.Show(
					"the ambient sum is f + g, where Minkowski's inequality holds",
					Simp(Fwd(pointwiseAdd)),
					By(measure, exponent, members, LpMinkowski.At(Ω, S, μ, p, f, g)))
			}))
		isSubmodule := a.Have(
			"the p-integrable representatives form a submodule",
			"submodule(complex_ring, measurable_function_module(Ω, S), «P»)",
			By(within, zeroIn, minkowski, scaled, submodule.SubmoduleCriterion.Read(ambient).At(P)))
		isModule := a.Have(
			"restricting the ambient module to the submodule gives the Lᵖ function module",
			"module_on(complex_ring, «M»)",
			By(
				isSubmodule,
				submodule.SubmoduleModuleOn.Read(ambient).At(P),
				LpFunctionModuleDef.At(Ω, S, μ, p)))
		moduleTriangle := a.Have(
			"the restricted addition has the same triangle inequality",
			"∀f g:(A → complex). f ∈ «M».carrier ∧ g ∈ «M».carrier ⇒ «v»(«M».add(f, g)) ≤ «v»(f) + «v»(g)",
			Derive(func(b *Argument) {
				f := b.FixAs[Fun[A, Complex]]("f")
				g := b.FixAs[Fun[A, Complex]]("g")
				members := b.Assume()
				b.Show(
					"restriction keeps addition unchanged",
					By(restriction, members, minkowski.At(f, g)))
			}))
		moduleScale := a.Have(
			"the restricted scalar multiplication has the same homogeneity law",
			"∀c:complex. ∀f:(A → complex). f ∈ «M».carrier ⇒ «v»(«M».smul(c, f)) = |c| * «v»(f)",
			Derive(func(b *Argument) {
				c := b.FixAs[Complex]("c")
				f := b.FixAs[Fun[A, Complex]]("f")
				member := b.Assume()
				b.Show(
					"restriction keeps scalar multiplication unchanged",
					By(restriction, member, scaled.At(c, f)))
			}))
		seminorm := a.Have(
			"the function module and the four laws give a complex seminorm",
			"complex_seminorm(«M», «v»)",
			By(
				isModule,
				zeroNorm,
				LpSeminormNonneg,
				moduleTriangle,
				moduleScale,
				hilbert_space.SeminormDef.At(M, v)))
		a.Show(
			"the submodule, seminorm and kernel are as claimed",
			By(isSubmodule, seminorm, kernel))
	}),
})}

// LpDistance — the distance the p-seminorm induces on the functions of Lᵖ
// is the seminorm of the difference: d(f, g) = ‖f − g‖ₚ. The distance of f
// and g is the seminorm of f plus the negative of g, and the measurable
// functions add and negate pointwise, so f + (−g) is f − g.
var LpDistance = lpDistanceThm{family.Add(registry.ProofEntry{
	Name: "LpDistance",
	Key:  "prop_762b1f56444f5c71",
	Build: family.Theorem(Statement{
		Binders: "∀Ω:set(A). ∀S:set(set(A)). ∀μ:(set(A) → extended_nonneg_real). ∀p:real.",
		Conclusion: "norm_distance(lp_function_module(Ω, S, μ, p), lp_seminorm(Ω, S, μ, p)) = " +
			"(λf:(A → complex). λg:(A → complex). lp_seminorm(Ω, S, μ, p, λx:A. f(x) - g(x)))",
	}, func(
		a *Argument,
		Ω *Expr[Set[A]],
		S *Expr[Set[Set[A]]],
		μ *Arrow[Set[A], ExtendedNonnegReal],
		p *Expr[Real],
	) {
		difference := a.Have(
			"in the measurable functions, f plus the negative of g is f − g",
			"∀f g:(A → complex). "+
				"    measurable_function_module(Ω, S).add(f, measurable_function_module(Ω, S).neg(g)) = "+
				"    λx:A. f(x) - g(x)",
			Derive(func(b *Argument) {
				b.FixAs[Fun[A, Complex]]("f")
				b.FixAs[Fun[A, Complex]]("g")
				b.Show(
					"the module adds and negates pointwise, and f(x) + −g(x) is f(x) − g(x)",
					Simp(
						Fwd(almost_everywhere_function.MeasurableFunctionModuleRecord),
						Fwd(module_record.ModAddDef),
						Fwd(module_record.ModNegDef)),
					Funext(),
					Simp(Fwd(complex_field.ComplexSubDef)),
					Basic())
			}))
		a.Show(
			"the two distance functions agree at every pair of functions",
			Funext(),
			Derive(func(b *Argument) {
				f := b.FixAs[Fun[A, Complex]]("f")
				g := b.FixAs[Fun[A, Complex]]("g")
				b.Show(
					"the distance of f and g is the seminorm of f plus the negative of g, which is f − g",
					Simp(Fwd(LpFunctionModuleDef), Fwd(hilbert_space.NormDistanceDef)),
					By(Normalized, difference.At(f, g)))
			}))
	}),
})}
