// pushforward.go — the complex integral carried by a measurable map that
// carries one measure to another, and the integral of a product g(x)·h(y)
// against a product of σ-finite measures.

package complex_measure_integral

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_abs"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_field"
	"github.com/euc-ai/xugo/library/proofs/measure/measurable_function"
	"github.com/euc-ai/xugo/library/proofs/measure/measure_integral"
	"github.com/euc-ai/xugo/library/proofs/measure/measure_space"
	"github.com/euc-ai/xugo/library/proofs/measure/product_measure"
	"github.com/euc-ai/xugo/library/proofs/real/extended_nonneg_real"
	"github.com/euc-ai/xugo/library/proofs/sets/measurable_space"
	"github.com/euc-ai/xugo/library/registry"
)

// ComplexIntegralPushforward — a measurable map φ that carries μ to ν (each
// set of T has under ν the μ-measure of its preimage) carries integrals:
// a measurable complex F is ν-integrable exactly when F ∘ φ is μ-integrable,
// and the two integrals agree. The real part, the imaginary part and the
// modulus of F are each carried as real integrals (RealIntegralPushforward).
var ComplexIntegralPushforward = complexIntegralPushforwardThm{family.Add(registry.ProofEntry{
	Name: "ComplexIntegralPushforward",
	Key:  "prop_cf0c7d75a421def0",
	Build: family.Theorem(Statement{
		Binders: "∀Ω:set(A). " +
			"∀S:set(set(A)). " +
			"∀μ:(set(A) → extended_nonneg_real). " +
			"∀V:set(B). " +
			"∀T:set(set(B)). " +
			"∀ν:(set(B) → extended_nonneg_real). " +
			"∀φ:(A → B). " +
			"∀F:(B → complex).",
		Hypotheses: []string{
			"measure_on(Ω, S, μ)",
			"measure_on(V, T, ν)",
			"measure_preserving(Ω, S, μ, V, T, ν, φ)",
			"complex_measurable(V, T, F)",
		},
		Conclusion: "(complex_integrable(V, T, ν, F) ⇔ complex_integrable(Ω, S, μ, λx:A. F(φ(x)))) ∧ " +
			"complex_measure_integral(V, T, ν, F) = complex_measure_integral(Ω, S, μ, λx:A. F(φ(x)))",
	}, func(
		a *Argument,
		Ω *Expr[Set[A]],
		S *Expr[Set[Set[A]]],
		μ *Arrow[Set[A], extended_nonneg_real.ExtendedNonnegReal],
		V *Expr[Set[B]],
		T *Expr[Set[Set[B]]],
		ν *Arrow[Set[B], extended_nonneg_real.ExtendedNonnegReal],
		φ *Arrow[A, B],
		F *Arrow[B, complex_field.Complex],
		measure, target, preserving, fMeasurable Fact,
	) {
		pulled := a.TermAs[Fun[A, complex_field.Complex]]("λx:A. F(φ(x))")
		sigma := a.Have(
			"T is a σ-algebra on V",
			"sigma_algebra_on(V, T)",
			By(target, measure_space.MeasureSigmaAlgebra))
		parts := a.Conjuncts(
			a.Unfolded(fMeasurable, ComplexMeasurableDef),
			"the real part of F is measurable",
			"so is its imaginary part")
		realPart := a.TermAs[Fun[B, Real]]("λy:B. re(F(y))")
		imaginaryPart := a.TermAs[Fun[B, Real]]("λy:B. im(F(y))")
		modulus := a.TermAs[Fun[B, Real]]("λy:B. |F(y)|")
		a.Show(
			"the real part, the imaginary part and the modulus each carry over",
			By(
				fMeasurable,
				measure_integral.RealIntegralPushforward.At(Ω, S, μ, V, T, ν, φ, realPart),
				measure_integral.RealIntegralPushforward.At(Ω, S, μ, V, T, ν, φ, imaginaryPart),
				measure_integral.RealIntegralPushforward.At(Ω, S, μ, V, T, ν, φ, modulus),
				measure,
				target,
				preserving,
				parts[0],
				parts[1],
				a.Have(
					"the modulus of F is measurable",
					"real_measurable(V, T, λy:B. |F(y)|)",
					By(sigma, fMeasurable, ComplexMeasurableAbs.At(V, T, F))),
				a.Have(
					"the pulled-back function is measurable, part by part",
					"complex_measurable(Ω, S, λx:A. F(φ(x)))",
					By(
						parts[0],
						parts[1],
						a.Conjuncts(
							a.Unfolded(preserving, measure_space.MeasurePreservingDef),
							"φ is measurable",
							"and carries μ to ν")[0],
						ComplexMeasurableDef.At(Ω, S, pulled),
						measurable_function.RealMeasurableAfterMap.At(Ω, S, V, T, φ, realPart),
						measurable_function.RealMeasurableAfterMap.At(Ω, S, V, T, φ, imaginaryPart))),
				ComplexIntegrableDef.At(V, T, ν, F),
				ComplexIntegrableDef.At(Ω, S, μ, pulled),
				ComplexIntegralDef.At(V, T, ν, F),
				ComplexIntegralDef.At(Ω, S, μ, pulled)))
	}),
})}

// ComplexProductIntegral — for σ-finite measures, the product g(x)·h(y) of an
// integrable complex g and an integrable complex h is integrable on the
// product, with integral ∫g·∫h. Its modulus is |g(x)|·|h(y)|, and its real
// and imaginary parts are sums of products of the parts of g and h, each
// integrated as a product of real integrals (RealProductIntegral).
var ComplexProductIntegral = complexProductIntegralThm{family.Add(registry.ProofEntry{
	Name: "ComplexProductIntegral",
	Key:  "prop_1f9256b891fe877f",
	Build: family.Theorem(Statement{
		Binders: "∀Ω:set(A). " +
			"∀S:set(set(A)). " +
			"∀μ:(set(A) → extended_nonneg_real). " +
			"∀V:set(B). " +
			"∀T:set(set(B)). " +
			"∀ν:(set(B) → extended_nonneg_real). " +
			"∀g:(A → complex). " +
			"∀h:(B → complex).",
		Hypotheses: []string{
			"sigma_finite_on(Ω, S, μ)",
			"sigma_finite_on(V, T, ν)",
			"complex_integrable(Ω, S, μ, g)",
			"complex_integrable(V, T, ν, h)",
		},
		Conclusion: "complex_integrable(set_cross(Ω, V), " +
			"    product_sigma(Ω, S, V, T), " +
			"    product_measure(Ω, S, μ, ν), " +
			"    «product») ∧ " +
			"complex_measure_integral(set_cross(Ω, V), " +
			"    product_sigma(Ω, S, V, T), " +
			"    product_measure(Ω, S, μ, ν), " +
			"    «product») = " +
			"complex_measure_integral(Ω, S, μ, g) * complex_measure_integral(V, T, ν, h)",
		Abbrev: Abbrev{
			{Name: "product", Text: "λp:prod(A, B). g(fst(p)) * h(snd(p))"},
		},
	}, func(
		a *Argument,
		Ω *Expr[Set[A]],
		S *Expr[Set[Set[A]]],
		μ *Arrow[Set[A], extended_nonneg_real.ExtendedNonnegReal],
		V *Expr[Set[B]],
		T *Expr[Set[Set[B]]],
		ν *Arrow[Set[B], extended_nonneg_real.ExtendedNonnegReal],
		g *Arrow[A, complex_field.Complex],
		h *Arrow[B, complex_field.Complex],
		finiteμ, finiteν, integrableG, integrableH Fact,
	) {
		pairs := a.TermAs[Set[Prod[A, B]]]("set_cross(Ω, V)")
		events := a.TermAs[Set[Set[Prod[A, B]]]]("product_sigma(Ω, S, V, T)")
		productMeasure := a.TermAs[Fun[Set[Prod[A, B]], extended_nonneg_real.ExtendedNonnegReal]](
			"product_measure(Ω, S, μ, ν)")
		product := a.TermAs[Fun[Prod[A, B], complex_field.Complex]]("«product»")
		measureμ := a.Conjuncts(
			a.Unfolded(finiteμ, measure_space.SigmaFiniteDef),
			"μ is a measure",
			"with a cover of finite measure")[0]
		measureν := a.Conjuncts(
			a.Unfolded(finiteν, measure_space.SigmaFiniteDef),
			"ν is a measure",
			"with a cover of finite measure")[0]
		projections := a.Conjuncts(
			GroupPremises(
				a.Have(
					"S is a σ-algebra on Ω",
					"sigma_algebra_on(Ω, S)",
					By(measureμ, measure_space.MeasureSigmaAlgebra)),
				a.Have(
					"T is a σ-algebra on V",
					"sigma_algebra_on(V, T)",
					By(measureν, measure_space.MeasureSigmaAlgebra)),
				measurable_space.ProductSigmaProjections.At(Ω, S, V, T)),
			"the product σ-algebra is a σ-algebra on Ω × V",
			"containing the rectangles",
			"the first projection is measurable",
			"so is the second")
		partsG := a.Conjuncts(
			GroupPremises(integrableG, ComplexIntegrableParts.At(Ω, S, μ, g)),
			"re g is integrable",
			"so is im g")
		partsH := a.Conjuncts(
			GroupPremises(integrableH, ComplexIntegrableParts.At(V, T, ν, h)),
			"re h is integrable",
			"so is im h")
		moduliG := a.Conjuncts(
			a.Unfolded(integrableG, ComplexIntegrableDef),
			"g is measurable",
			"|g| is integrable")
		moduliH := a.Conjuncts(
			a.Unfolded(integrableH, ComplexIntegrableDef),
			"h is measurable",
			"|h| is integrable")
		measurableG := a.Conjuncts(
			a.Unfolded(moduliG[0], ComplexMeasurableDef),
			"re g is measurable",
			"so is im g")
		measurableH := a.Conjuncts(
			a.Unfolded(moduliH[0], ComplexMeasurableDef),
			"re h is measurable",
			"so is im h")
		first := a.TermAs[Fun[Prod[A, B], A]]("λp:prod(A, B). fst(p)")
		second := a.TermAs[Fun[Prod[A, B], B]]("λp:prod(A, B). snd(p)")
		reG, imG := a.TermAs[Fun[A, Real]]("λx:A. re(g(x))"), a.TermAs[Fun[A, Real]]("λx:A. im(g(x))")
		reH, imH := a.TermAs[Fun[B, Real]]("λy:B. re(h(y))"), a.TermAs[Fun[B, Real]]("λy:B. im(h(y))")
		measurable := a.Have(
			"g(x)·h(y) is measurable, a product of measurable functions",
			"complex_measurable(set_cross(Ω, V), product_sigma(Ω, S, V, T), «product»)",
			By(
				projections[0],
				ComplexMeasurableMul,
				a.Have(
					"g read on the first coordinate is measurable",
					"complex_measurable(set_cross(Ω, V), product_sigma(Ω, S, V, T), λp:prod(A, B). g(fst(p)))",
					By(
						projections[2],
						measurableG[0],
						measurableG[1],
						ComplexMeasurableDef.At(
							pairs, events, a.TermAs[Fun[Prod[A, B], complex_field.Complex]]("λp:prod(A, B). g(fst(p))")),
						measurable_function.RealMeasurableAfterMap.At(pairs, events, Ω, S, first, reG),
						measurable_function.RealMeasurableAfterMap.At(pairs, events, Ω, S, first, imG))),
				a.Have(
					"h read on the second coordinate is measurable",
					"complex_measurable(set_cross(Ω, V), product_sigma(Ω, S, V, T), λp:prod(A, B). h(snd(p)))",
					By(
						projections[3],
						measurableH[0],
						measurableH[1],
						ComplexMeasurableDef.At(
							pairs, events, a.TermAs[Fun[Prod[A, B], complex_field.Complex]]("λp:prod(A, B). h(snd(p))")),
						measurable_function.RealMeasurableAfterMap.At(pairs, events, V, T, second, reH),
						measurable_function.RealMeasurableAfterMap.At(pairs, events, V, T, second, imH)))))
		integrable := a.Have(
			"its modulus |g(x)|·|h(y)| is integrable",
			"complex_integrable(set_cross(Ω, V), "+
				"    product_sigma(Ω, S, V, T), "+
				"    product_measure(Ω, S, μ, ν), "+
				"    «product»)",
			By(
				measurable,
				ComplexIntegrableDef.At(pairs, events, productMeasure, product),
				GroupPremises(
					finiteμ,
					finiteν,
					moduliG[1],
					moduliH[1],
					At(
						product_measure.RealProductIntegral,
						Ω,
						S,
						μ,
						V,
						T,
						ν,
						a.TermAs[Fun[A, Real]]("λx:A. |g(x)|"),
						a.TermAs[Fun[B, Real]]("λy:B. |h(y)|"))),
				a.Have(
					"the modulus of the product is the product of the moduli",
					"(λp:prod(A, B). |g(fst(p)) * h(snd(p))|) = (λp:prod(A, B). |g(fst(p))| * |h(snd(p))|)",
					Funext(),
					Derive(func(d *Argument) {
						d.FixAs[Prod[A, B]]("p")
						d.Show(
							"the modulus is multiplicative",
							By(complex_abs.AbsMul.At(
								d.TermAs[complex_field.Complex]("g(fst(p))"), d.TermAs[complex_field.Complex]("h(snd(p))"))))
					}))))
		rr := At(product_measure.RealProductIntegral, Ω, S, μ, V, T, ν, reG, reH)
		ii := At(product_measure.RealProductIntegral, Ω, S, μ, V, T, ν, imG, imH)
		ri := At(product_measure.RealProductIntegral, Ω, S, μ, V, T, ν, reG, imH)
		ir := At(product_measure.RealProductIntegral, Ω, S, μ, V, T, ν, imG, reH)
		reProduct := a.TermAs[Fun[Prod[A, B], Real]]("λp:prod(A, B). re(g(fst(p))) * re(h(snd(p)))")
		imProduct := a.TermAs[Fun[Prod[A, B], Real]]("λp:prod(A, B). im(g(fst(p))) * im(h(snd(p)))")
		crossRI := a.TermAs[Fun[Prod[A, B], Real]]("λp:prod(A, B). re(g(fst(p))) * im(h(snd(p)))")
		crossIR := a.TermAs[Fun[Prod[A, B], Real]]("λp:prod(A, B). im(g(fst(p))) * re(h(snd(p)))")
		realPart := a.Have(
			"the real part of the product integrates to ∫re g·∫re h − ∫im g·∫im h",
			"measure_integral(set_cross(Ω, V), "+
				"    product_sigma(Ω, S, V, T), "+
				"    product_measure(Ω, S, μ, ν), "+
				"    λp:prod(A, B). re(«product»(p))) = "+
				"measure_integral(Ω, S, μ, λx:A. re(g(x))) * measure_integral(V, T, ν, λy:B. re(h(y))) - "+
				"measure_integral(Ω, S, μ, λx:A. im(g(x))) * measure_integral(V, T, ν, λy:B. im(h(y)))",
			By(
				GroupPremises(finiteμ, finiteν, partsG[0], partsH[0], rr),
				GroupPremises(finiteμ, finiteν, partsG[1], partsH[1], ii),
				measure_integral.IntegralSub.At(pairs, events, productMeasure, reProduct, imProduct),
				a.Have(
					"the real part of a product",
					"(λp:prod(A, B). re(«product»(p))) = "+
						"(λp:prod(A, B). re(g(fst(p))) * re(h(snd(p))) - im(g(fst(p))) * im(h(snd(p))))",
					Funext(),
					Derive(func(d *Argument) {
						d.FixAs[Prod[A, B]]("p")
						d.Show(
							"by the parts of a product",
							By(complex_field.PartsMul.At(
								d.TermAs[complex_field.Complex]("g(fst(p))"), d.TermAs[complex_field.Complex]("h(snd(p))"))))
					})),
				measureμ,
				measureν,
				product_measure.ProductMeasureOn.At(Ω, S, μ, V, T, ν)))
		imaginaryPart := a.Have(
			"its imaginary part integrates to ∫re g·∫im h + ∫im g·∫re h",
			"measure_integral(set_cross(Ω, V), "+
				"    product_sigma(Ω, S, V, T), "+
				"    product_measure(Ω, S, μ, ν), "+
				"    λp:prod(A, B). im(«product»(p))) = "+
				"measure_integral(Ω, S, μ, λx:A. re(g(x))) * measure_integral(V, T, ν, λy:B. im(h(y))) + "+
				"measure_integral(Ω, S, μ, λx:A. im(g(x))) * measure_integral(V, T, ν, λy:B. re(h(y)))",
			By(
				GroupPremises(finiteμ, finiteν, partsG[0], partsH[1], ri),
				GroupPremises(finiteμ, finiteν, partsG[1], partsH[0], ir),
				measure_integral.IntegralAdd.At(pairs, events, productMeasure, crossRI, crossIR),
				a.Have(
					"the imaginary part of a product",
					"(λp:prod(A, B). im(«product»(p))) = "+
						"(λp:prod(A, B). re(g(fst(p))) * im(h(snd(p))) + im(g(fst(p))) * re(h(snd(p))))",
					Funext(),
					Derive(func(d *Argument) {
						d.FixAs[Prod[A, B]]("p")
						d.Show(
							"by the parts of a product",
							By(complex_field.PartsMul.At(
								d.TermAs[complex_field.Complex]("g(fst(p))"), d.TermAs[complex_field.Complex]("h(snd(p))"))))
					})),
				measureμ,
				measureν,
				product_measure.ProductMeasureOn.At(Ω, S, μ, V, T, ν)))
		integralG := a.TermAs[complex_field.Complex]("complex_measure_integral(Ω, S, μ, g)")
		integralH := a.TermAs[complex_field.Complex]("complex_measure_integral(V, T, ν, h)")
		a.Show(
			"compare real and imaginary parts",
			ByArith(
				integrable,
				realPart,
				imaginaryPart,
				ComplexIntegralParts.At(pairs, events, productMeasure, product),
				ComplexIntegralParts.At(Ω, S, μ, g),
				ComplexIntegralParts.At(V, T, ν, h),
				complex_field.PartsMul.At(integralG, integralH),
				complex_field.ComplexEq.At(
					a.TermAs[complex_field.Complex](
						"complex_measure_integral(set_cross(Ω, V), "+
							"    product_sigma(Ω, S, V, T), "+
							"    product_measure(Ω, S, μ, ν), "+
							"    «product»)"),
					a.TermAs[complex_field.Complex](
						"complex_measure_integral(Ω, S, μ, g) * complex_measure_integral(V, T, ν, h)"))))
	}),
})}
