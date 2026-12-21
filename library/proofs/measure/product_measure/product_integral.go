// product_integral.go — the integral of a product u(x)·v(y) against the
// product of two σ-finite measures is the product of the integrals, and
// integrating a product-measurable function in one variable leaves a
// measurable function of the other.

package product_measure

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/measure/measurable_function"
	"github.com/euc-ai/xugo/library/proofs/measure/measure_integral"
	"github.com/euc-ai/xugo/library/proofs/measure/measure_space"
	"github.com/euc-ai/xugo/library/proofs/measure/nonneg_integral"
	"github.com/euc-ai/xugo/library/proofs/real/extended_nonneg_real"
	"github.com/euc-ai/xugo/library/proofs/real/real_sgn_abs"
	"github.com/euc-ai/xugo/library/proofs/sets/measurable_space"
	"github.com/euc-ai/xugo/library/registry"
)

// RealProductIntegral — for σ-finite measures, the product u(x)·v(y) of an
// integrable u and an integrable v is integrable on the product, with
// integral ∫u·∫v. By Tonelli (ProductNonnegIntegral) the modulus integrates
// to ∫|u|·∫|v|, finite; by Fubini (ProductIntegral) the inner integral at x is
// u(x)·∫v, whose integral is ∫u·∫v.
var RealProductIntegral = realProductIntegralThm{family.Add(registry.ProofEntry{
	Name: "RealProductIntegral",
	Key:  "prop_23920ce403c6ef14",
	Build: family.Theorem(Statement{
		Binders: "∀Ω:set(A). " +
			"∀S:set(set(A)). " +
			"∀μ:(set(A) → extended_nonneg_real). " +
			"∀V:set(B). " +
			"∀T:set(set(B)). " +
			"∀ν:(set(B) → extended_nonneg_real). " +
			"∀u:(A → real). " +
			"∀v:(B → real).",
		Hypotheses: []string{
			"sigma_finite_on(Ω, S, μ)",
			"sigma_finite_on(V, T, ν)",
			"real_integrable(Ω, S, μ, u)",
			"real_integrable(V, T, ν, v)",
		},
		Conclusion: "real_integrable(set_cross(Ω, V), " +
			"    product_sigma(Ω, S, V, T), " +
			"    product_measure(Ω, S, μ, ν), " +
			"    «product») ∧ " +
			"measure_integral(set_cross(Ω, V), " +
			"    product_sigma(Ω, S, V, T), " +
			"    product_measure(Ω, S, μ, ν), " +
			"    «product») = " +
			"measure_integral(Ω, S, μ, u) * measure_integral(V, T, ν, v)",
		Abbrev: Abbrev{
			{Name: "product", Text: "λp:prod(A, B). u(fst(p)) * v(snd(p))"},
		},
	}, func(
		a *Argument,
		Ω *Expr[Set[A]],
		S *Expr[Set[Set[A]]],
		μ *Arrow[Set[A], extended_nonneg_real.ExtendedNonnegReal],
		V *Expr[Set[B]],
		T *Expr[Set[Set[B]]],
		ν *Arrow[Set[B], extended_nonneg_real.ExtendedNonnegReal],
		u *Arrow[A, Real],
		v *Arrow[B, Real],
		finiteμ, finiteν, integrableU, integrableV Fact,
	) {
		pairs := a.TermAs[Set[Prod[A, B]]]("set_cross(Ω, V)")
		events := a.TermAs[Set[Set[Prod[A, B]]]]("product_sigma(Ω, S, V, T)")
		measureμ := a.Conjuncts(
			a.Unfolded(finiteμ, measure_space.SigmaFiniteDef),
			"μ is a measure",
			"with a cover of finite measure")[0]
		measureν := a.Conjuncts(
			a.Unfolded(finiteν, measure_space.SigmaFiniteDef),
			"ν is a measure",
			"with a cover of finite measure")[0]
		sigmaS := a.Have(
			"S is a σ-algebra on Ω",
			"sigma_algebra_on(Ω, S)",
			By(measureμ, measure_space.MeasureSigmaAlgebra))
		sigmaT := a.Have(
			"T is a σ-algebra on V",
			"sigma_algebra_on(V, T)",
			By(measureν, measure_space.MeasureSigmaAlgebra))
		projections := a.Conjuncts(
			GroupPremises(sigmaS, sigmaT, measurable_space.ProductSigmaProjections.At(Ω, S, V, T)),
			"the product σ-algebra is a σ-algebra on Ω × V",
			"containing the rectangles",
			"the first projection is measurable",
			"so is the second")
		partsU := a.Conjuncts(
			a.Unfolded(integrableU, measure_integral.RealIntegrableDef),
			"u is measurable",
			"with a finite integral of its modulus")
		partsV := a.Conjuncts(
			a.Unfolded(integrableV, measure_integral.RealIntegrableDef),
			"v is measurable",
			"with a finite integral of its modulus")
		first := a.Have(
			"u read on the first coordinate is measurable",
			"real_measurable(set_cross(Ω, V), product_sigma(Ω, S, V, T), λp:prod(A, B). u(fst(p)))",
			By(
				projections[2],
				partsU[0],
				measurable_function.RealMeasurableAfterMap.At(
					pairs, events, Ω, S, a.TermAs[Fun[Prod[A, B], A]]("λp:prod(A, B). fst(p)"), u)))
		second := a.Have(
			"v read on the second coordinate is measurable",
			"real_measurable(set_cross(Ω, V), product_sigma(Ω, S, V, T), λp:prod(A, B). v(snd(p)))",
			By(
				projections[3],
				partsV[0],
				measurable_function.RealMeasurableAfterMap.At(
					pairs, events, V, T, a.TermAs[Fun[Prod[A, B], B]]("λp:prod(A, B). snd(p)"), v)))
		measurable := a.Have(
			"so is their product",
			"real_measurable(set_cross(Ω, V), product_sigma(Ω, S, V, T), «product»)",
			By(projections[0], first, second, measurable_function.RealMeasurableMul))
		massV := a.TermAs[extended_nonneg_real.ExtendedNonnegReal](
			"nonneg_integral(V, T, ν, λy:B. extended_of_real(|v(y)|))")
		massVReal := a.Have(
			"the finite integral of |v| is a real",
			"extended_of_real(extended_to_real(nonneg_integral(V, T, ν, λy:B. extended_of_real(|v(y)|)))) = "+
				"nonneg_integral(V, T, ν, λy:B. extended_of_real(|v(y)|))",
			By(partsV[1], extended_nonneg_real.OfRealToReal.At(massV)))
		inner := a.Have(
			"at each x the inner integral of |u(x)|·|v| is |u(x)| times that of |v|",
			"∀x:A. "+
				"    nonneg_integral(V, T, ν, λy:B. extended_of_real(|u(x)| * |v(y)|)) = "+
				"    extended_of_real( "+
				"        extended_to_real(nonneg_integral(V, T, ν, λy:B. extended_of_real(|v(y)|)))) * "+
				"    extended_of_real(|u(x)|)",
			Derive(func(c *Argument) {
				x := c.FixAs[A]("x")
				size := c.TermAs[Real]("|u(x)|")
				c.Show(
					"take the constant |u(x)| out",
					By(
						massVReal,
						measureν,
						extended_nonneg_real.MulComm,
						real_sgn_abs.AbsNonneg.At(u.Apply(x)),
						nonneg_integral.NonnegIntegralScale.At(
							V,
							T,
							ν,
							c.TermAs[Fun[B, extended_nonneg_real.ExtendedNonnegReal]]("λy:B. extended_of_real(|v(y)|)"),
							size),
						c.Have(
							"the product of the moduli is the product in [0, ∞]",
							"(λy:B. extended_of_real(|u(x)| * |v(y)|)) = "+
								"(λy:B. extended_of_real(|u(x)|) * extended_of_real(|v(y)|))",
							Funext(),
							Derive(func(d *Argument) {
								d.FixAs[B]("y")
								d.Show(
									"both factors are nonnegative",
									By(
										real_sgn_abs.AbsNonneg.At(u.Apply(x)),
										extended_nonneg_real.OfRealMul.At(size, d.TermAs[Real]("|v(y)|"))))
							}))))
			}))
		modulusMeasurable := a.Have(
			"the product of the moduli is measurable on Ω × V",
			"extended_measurable(set_cross(Ω, V), "+
				"    product_sigma(Ω, S, V, T), "+
				"    λp:prod(A, B). extended_of_real(|u(fst(p))| * |v(snd(p))|))",
			By(
				projections[0],
				first,
				second,
				measurable_function.RealMeasurableAbs,
				measurable_function.RealMeasurableMul,
				measurable_function.ExtendedMeasurableOfReal))
		integrable := a.Have(
			"by Tonelli the modulus integrates to ∫|u|·∫|v|, finite",
			"real_integrable(set_cross(Ω, V), "+
				"    product_sigma(Ω, S, V, T), "+
				"    product_measure(Ω, S, μ, ν), "+
				"    «product»)",
			By(
				measurable,
				measure_integral.RealIntegrableDef.At(
					pairs,
					events,
					a.TermAs[Fun[Set[Prod[A, B]], extended_nonneg_real.ExtendedNonnegReal]](
						"product_measure(Ω, S, μ, ν)"),
					a.TermAs[Fun[Prod[A, B], Real]]("«product»")),
				finiteμ,
				finiteν,
				modulusMeasurable,
				ProductNonnegIntegral.At(
					Ω,
					S,
					μ,
					V,
					T,
					ν,
					a.TermAs[Fun2[A, B, extended_nonneg_real.ExtendedNonnegReal]](
						"λx:A. λy:B. extended_of_real(|u(x)| * |v(y)|)")),
				inner,
				partsU[1],
				measureμ,
				extended_nonneg_real.MulEqInfinity,
				extended_nonneg_real.OfRealNotInfinity,
				extended_nonneg_real.ToRealNonneg.At(massV),
				nonneg_integral.NonnegIntegralScale.At(
					Ω,
					S,
					μ,
					a.TermAs[Fun[A, extended_nonneg_real.ExtendedNonnegReal]]("λx:A. extended_of_real(|u(x)|)"),
					a.TermAs[Real]("extended_to_real(nonneg_integral(V, T, ν, λy:B. extended_of_real(|v(y)|)))")),
				a.Have(
					"the modulus of the product is the product of the moduli",
					"(λp:prod(A, B). extended_of_real(|u(fst(p)) * v(snd(p))|)) = "+
						"(λp:prod(A, B). extended_of_real(|u(fst(p))| * |v(snd(p))|))",
					Funext(),
					Derive(func(d *Argument) {
						d.FixAs[Prod[A, B]]("p")
						d.Show(
							"the modulus is multiplicative",
							By(real_sgn_abs.AbsMul.At(d.TermAs[Real]("u(fst(p))"), d.TermAs[Real]("v(snd(p))"))))
					}))))
		a.Show(
			"the product of the two integrals",
			ByArith(
				integrable,
				a.Have(
					"by Fubini the inner integral at x is u(x)·∫v",
					"measure_integral(set_cross(Ω, V), "+
						"    product_sigma(Ω, S, V, T), "+
						"    product_measure(Ω, S, μ, ν), "+
						"    «product») = "+
						"measure_integral(V, T, ν, v) * measure_integral(Ω, S, μ, u)",
					By(
						integrable,
						finiteμ,
						finiteν,
						ProductIntegral.At(
							Ω, S, μ, V, T, ν, a.TermAs[Fun2[A, B, Real]]("λx:A. λy:B. u(x) * v(y)")),
						a.Have(
							"the inner integral at x is u(x)·∫v",
							"(λx:A. measure_integral(V, T, ν, λy:B. u(x) * v(y))) = "+
								"(λx:A. measure_integral(V, T, ν, v) * u(x))",
							Funext(),
							a.ForEach(func(x *Expr[A]) Action {
								return ByArith(measure_integral.IntegralScale.At(V, T, ν, v, u.Apply(x)), measureν)
							})),
						measure_integral.IntegralScale.At(Ω, S, μ, u, a.TermAs[Real]("measure_integral(V, T, ν, v)")),
						measureμ))))
	}),
})}

// SectionIntegralMeasurable — integrating out the second variable of a
// function measurable on the product of two σ-finite measure spaces leaves a
// measurable function of the first. By Tonelli (ProductNonnegIntegral) the
// integrals of the positive and negative parts are measurable in x, and the
// integral in y is their difference.
var SectionIntegralMeasurable = sectionIntegralMeasurableThm{family.Add(registry.ProofEntry{
	Name: "SectionIntegralMeasurable",
	Key:  "prop_c7c45ee4a988218d",
	Build: family.Theorem(Statement{
		Binders: "∀Ω:set(A). " +
			"∀S:set(set(A)). " +
			"∀μ:(set(A) → extended_nonneg_real). " +
			"∀V:set(B). " +
			"∀T:set(set(B)). " +
			"∀ν:(set(B) → extended_nonneg_real). " +
			"∀f:(A → B → real).",
		Hypotheses: []string{
			"sigma_finite_on(Ω, S, μ)",
			"sigma_finite_on(V, T, ν)",
			"real_measurable(set_cross(Ω, V), product_sigma(Ω, S, V, T), λp:prod(A, B). f(fst(p), snd(p)))",
		},
		Conclusion: "real_measurable(Ω, S, λx:A. measure_integral(V, T, ν, λy:B. f(x, y)))",
	}, func(
		a *Argument,
		Ω *Expr[Set[A]],
		S *Expr[Set[Set[A]]],
		μ *Arrow[Set[A], ExtendedNonnegReal],
		V *Expr[Set[B]],
		T *Expr[Set[Set[B]]],
		ν *Arrow[Set[B], ExtendedNonnegReal],
		f *Arrow2[A, B, Real],
		μFinite, νFinite, measurable Fact,
	) {
		positivePart := a.TermAs[Fun[A, Real]](
			"λx:A. extended_to_real(nonneg_integral(V, T, ν, λy:B. extended_of_real(f(x, y))))")
		negativePart := a.TermAs[Fun[A, Real]](
			"λx:A. -extended_to_real(nonneg_integral(V, T, ν, λy:B. extended_of_real(-f(x, y))))")
		fields := a.Have(
			"both σ-finite measures live on σ-algebras",
			"sigma_algebra_on(Ω, S) ∧ sigma_algebra_on(V, T)",
			By(
				μFinite,
				νFinite,
				measure_space.SigmaFiniteDef.At(Ω, S, μ),
				measure_space.MeasureSigmaAlgebra.At(Ω, S, μ),
				measure_space.SigmaFiniteDef.At(V, T, ν),
				measure_space.MeasureSigmaAlgebra.At(V, T, ν)))
		productAlgebra := a.Have(
			"so does the product",
			"sigma_algebra_on(set_cross(Ω, V), product_sigma(Ω, S, V, T))",
			By(fields, measurable_space.ProductSigmaProjections.At(Ω, S, V, T)))
		extended := a.Have(
			"f and −f are extended-measurable on the product",
			"extended_measurable(set_cross(Ω, V), "+
				"    product_sigma(Ω, S, V, T), "+
				"    λq:prod(A, B). extended_of_real(f(fst(q), snd(q)))) ∧ "+
				"extended_measurable(set_cross(Ω, V), "+
				"    product_sigma(Ω, S, V, T), "+
				"    λq:prod(A, B). extended_of_real(-f(fst(q), snd(q))))",
			By(
				measurable,
				productAlgebra,
				measurable_function.RealMeasurableNeg,
				measurable_function.ExtendedMeasurableOfReal))
		tonelli := a.Have(
			"by Tonelli the masses of the two parts are measurable in x",
			"extended_measurable(Ω, S, λx:A. nonneg_integral(V, T, ν, λy:B. extended_of_real(f(x, y)))) ∧ "+
				"extended_measurable(Ω, S, λx:A. nonneg_integral(V, T, ν, λy:B. extended_of_real(-f(x, y))))",
			By(
				μFinite,
				νFinite,
				extended,
				ProductNonnegIntegral.At(
					Ω,
					S,
					μ,
					V,
					T,
					ν,
					a.TermAs[Fun2[A, B, ExtendedNonnegReal]]("λx:A. λy:B. extended_of_real(f(x, y))")),
				ProductNonnegIntegral.At(
					Ω,
					S,
					μ,
					V,
					T,
					ν,
					a.TermAs[Fun2[A, B, ExtendedNonnegReal]]("λx:A. λy:B. extended_of_real(-f(x, y))"))))
		parts := a.Have(
			"their real parts are measurable",
			"real_measurable(Ω, "+
				"    S, "+
				"    λx:A. extended_to_real(nonneg_integral(V, T, ν, λy:B. extended_of_real(f(x, y))))) ∧ "+
				"real_measurable(Ω, "+
				"    S, "+
				"    λx:A. -extended_to_real(nonneg_integral(V, T, ν, λy:B. extended_of_real(-f(x, y)))))",
			By(
				fields,
				tonelli,
				measurable_function.ExtendedMeasurableToReal,
				measurable_function.RealMeasurableNeg))
		split := a.Have(
			"the integral in y is the difference of the two parts",
			"(λx:A. measure_integral(V, T, ν, λy:B. f(x, y))) = "+
				"λx:A. "+
				"    extended_to_real(nonneg_integral(V, T, ν, λy:B. extended_of_real(f(x, y)))) + "+
				"    -extended_to_real(nonneg_integral(V, T, ν, λy:B. extended_of_real(-f(x, y))))",
			Funext(),
			Derive(func(b *Argument) {
				b.FixAs[A]("x")
				b.Show(
					"the definition of the integral",
					ByArith(
						Normalized,
						measure_integral.RealIntegralDef.At(V, T, ν, b.TermAs[Fun[B, Real]]("λy:B. f(x, y)"))))
			}))
		a.Show(
			"a sum of measurable functions",
			By(
				fields,
				parts,
				split,
				measurable_function.RealMeasurableAdd.At(Ω, S, positivePart, negativePart)))
	}),
})}
