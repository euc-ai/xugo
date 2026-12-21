package lattice_poisson

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_exp"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_field"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_power_series"
	"github.com/euc-ai/xugo/library/proofs/complex/path_integral"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/measure/borel_function"
	"github.com/euc-ai/xugo/library/proofs/measure/complex_measure_integral"
	"github.com/euc-ai/xugo/library/proofs/measure/measurable_function"
	"github.com/euc-ai/xugo/library/proofs/measure/product_coordinates/product_coordinates"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/real/extended_nonneg_real"
	"github.com/euc-ai/xugo/library/proofs/real/lebesgue_integral"
	"github.com/euc-ai/xugo/library/proofs/real/lebesgue_measure"
	"github.com/euc-ai/xugo/library/proofs/real/lebesgue_riemann"
	"github.com/euc-ai/xugo/library/proofs/real/real_continuous"
	"github.com/euc-ai/xugo/library/proofs/real/real_int"
	"github.com/euc-ai/xugo/library/proofs/real/real_integral"
	"github.com/euc-ai/xugo/library/proofs/real/real_trigonometry"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/registry"
)

// UnitIntervalCharacter — on the line the character e^{2πisd} cut to
// [0, 1] is Borel measurable and integrable, with integral 1 when d = 0 and
// 0 otherwise. On [0, 1] a continuous function integrates as its Riemann
// integral (LebesgueIntegralInterval), and the substitution t = 2πs turns
// ∫₀¹ e^{2πisd}·2π ds into ∫₀^{2π} e^{idt} dt (ComplexIntegralAffine), which
// is 2π when d = 0 and 0 otherwise (CircleCharacterIntegral).
var UnitIntervalCharacter = unitIntervalCharacterThm{family.Add(registry.ProofEntry{
	Name: "UnitIntervalCharacter",
	Key:  "prop_3c4b5d1293c6b4ab",
	Build: family.Sections(Statement{
		Binders: "∀d:int.",
		Conclusion: "complex_measurable(𝕌, borel_sets(real_topology), «factor») ∧ " +
			"complex_integrable(𝕌, «lebesgueSets», lebesgue_outer_measure, «factor») ∧ " +
			"complex_measure_integral(𝕌, «lebesgueSets», lebesgue_outer_measure, «factor») = " +
			"COND(d = &0, complex_of_real(&1), &0)",
		Abbrev: Abbrev{
			{Name: "factor", Text: "λs:real. " +
				"    COND(&0 ≤ s ∧ s ≤ &1, exp(complex_i * complex_of_real(&2 * π * (s * real_of_int(d)))), &0)"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		window := ctx.Lemma(Statement{
			Binders:    "∀h:(real → real).",
			Hypotheses: []string{"real_continuous_on(𝕌, h)"},
			Conclusion: "lebesgue_integrable(λs:real. COND(&0 ≤ s ∧ s ≤ &1, h(s), &0)) ∧ " +
				"lebesgue_integral(λs:real. COND(&0 ≤ s ∧ s ≤ &1, h(s), &0)) = real_integral(h, &0, &1)",
		}, func(a *Argument, h *Arrow[Real, Real], continuous Fact) {
			carrier := a.TermAs[Set[Real]]("𝕌")
			interval := a.TermAs[Set[Real]]("⟦&0, &1⟧")
			cut := a.TermAs[Fun[Real, Real]]("λs:real. COND(&0 ≤ s ∧ s ≤ &1, h(s), &0)")
			zero, one := a.TermAs[Real]("&0"), a.TermAs[Real]("&1")
			inside := a.Have(
				"on [0, 1] the cut is h",
				"∀s:real. s ∈ ⟦&0, &1⟧ ⇒ h(s) = COND(&0 ≤ s ∧ s ≤ &1, h(s), &0)",
				Derive(func(b *Argument) {
					b.FixAs[Real]("s")
					within := b.Assume()
					b.Show(
						"the condition holds",
						By(within))
				}))
			continuousInside := a.Have(
				"so the cut is continuous on [0, 1]",
				"real_continuous_on(⟦&0, &1⟧, λs:real. COND(&0 ≤ s ∧ s ≤ &1, h(s), &0))",
				By(
					continuous,
					inside,
					set_order.SubsetUniv.At(interval),
					real_continuous.ContinuousOnSubset.At(h, carrier, interval),
					real_continuous.ContinuousOnCongruence.At(interval, h, cut)))
			outside := a.Have(
				"off [0, 1] it vanishes",
				"∀s:real. s ∉ ⟦&0, &1⟧ ⇒ COND(&0 ≤ s ∧ s ≤ &1, h(s), &0) = &0",
				Derive(func(b *Argument) {
					b.FixAs[Real]("s")
					beyond := b.Assume()
					b.Show(
						"the condition fails",
						By(beyond))
				}))
			same := a.Have(
				"over [0, 1] it integrates as h",
				"real_integral(λs:real. COND(&0 ≤ s ∧ s ≤ &1, h(s), &0), &0, &1) = real_integral(h, &0, &1)",
				By(
					a.Have(
						"between the ends the two agree",
						"∀s:real. min(&0, &1) ≤ s ∧ s ≤ max(&0, &1) ⇒ COND(&0 ≤ s ∧ s ≤ &1, h(s), &0) = h(s)",
						Derive(func(b *Argument) {
							b.FixAs[Real]("s")
							between := b.Assume()
							b.Show(
								"the condition holds",
								ByArith(between))
						})),
					real_integral.IntegralCongruence.At(cut, h, zero, one)))
			a.Show(
				"a continuous function on [0, 1], zero outside it",
				By(continuousInside, outside, same, lebesgue_riemann.LebesgueIntegralInterval.At(cut, zero, one)))
		})

		return ctx.Theorem(headline, func(a *Argument, d *Expr[Int]) {
			carrier := a.TermAs[Set[Real]]("𝕌")
			lebesgue := a.TermAs[Set[Set[Real]]]("«lebesgueSets»")
			borel := a.TermAs[Set[Set[Real]]]("borel_sets(real_topology)")
			factor := a.TermAs[Fun[Real, Complex]]("«factor»")
			direction := a.TermAs[Complex]("complex_i * complex_of_real(&2 * π * real_of_int(d))")
			line := a.Have(
				"the character runs along the line through 2πid",
				"(λs:real. exp(complex_i * complex_of_real(&2 * π * (s * real_of_int(d))))) = "+
					"(λs:real. exp(complex_of_real(s) * (complex_i * complex_of_real(&2 * π * real_of_int(d)))))",
				Funext(),
				Derive(func(b *Argument) {
					s := b.FixAs[Real]("s")
					b.Show(
						"the real factor s splits off",
						ByArith(Scaled(
							b.TermAs[Complex]("complex_i"),
							complex_field.OfRealMul.At(s, b.TermAs[Real]("&2 * π * real_of_int(d)")))))
				}))
			waveParts := a.Conjuncts(
				ExpLineContinuous.At(direction),
				"the real part of the exponential along the line is continuous",
				"so is its imaginary part")
			realWave := a.TermAs[Fun[Real, Real]](
				"λs:real. re(exp(complex_i * complex_of_real(&2 * π * (s * real_of_int(d)))))")
			imaginaryWave := a.TermAs[Fun[Real, Real]](
				"λs:real. im(exp(complex_i * complex_of_real(&2 * π * (s * real_of_int(d)))))")
			continuous := a.Have(
				"the parts of the character are continuous",
				"real_continuous_on(𝕌, "+
					"    λs:real. re(exp(complex_i * complex_of_real(&2 * π * (s * real_of_int(d)))))) ∧ "+
					"real_continuous_on(𝕌, "+
					"    λs:real. im(exp(complex_i * complex_of_real(&2 * π * (s * real_of_int(d))))))",
				line.Rw(),
				By(waveParts[0], waveParts[1]))
			parts := a.Have(
				"the parts of the cut character are the cut parts",
				"(λs:real. re(«factor»(s))) = "+
					"(λs:real. "+
					"    COND(&0 ≤ s ∧ s ≤ &1, "+
					"        re(exp(complex_i * complex_of_real(&2 * π * (s * real_of_int(d))))), "+
					"        &0)) ∧ "+
					"(λs:real. im(«factor»(s))) = "+
					"(λs:real. "+
					"    COND(&0 ≤ s ∧ s ≤ &1, "+
					"        im(exp(complex_i * complex_of_real(&2 * π * (s * real_of_int(d))))), "+
					"        &0))",
				Derive(func(b *Argument) {
					pointwise := b.Have(
						"at each point",
						"∀s:real. "+
							"    re(«factor»(s)) = "+
							"    COND(&0 ≤ s ∧ s ≤ &1, "+
							"        re(exp(complex_i * complex_of_real(&2 * π * (s * real_of_int(d))))), "+
							"        &0) ∧ "+
							"    im(«factor»(s)) = "+
							"    COND(&0 ≤ s ∧ s ≤ &1, "+
							"        im(exp(complex_i * complex_of_real(&2 * π * (s * real_of_int(d))))), "+
							"        &0)",
						Derive(func(c *Argument) {
							c.FixAs[Real]("s")
							c.Cases(c.Term("&0 ≤ s ∧ s ≤ &1"))
							c.When(
								"on [0, 1]",
								func(e *Argument, within Fact) {
									e.Show(
										"the cut is the character",
										CondRewrite(),
										ByArith(within))
								})
							c.Otherwise(
								"off it",
								func(e *Argument, beyond Fact) {
									e.Show(
										"the cut is 0",
										CondRewrite(),
										ByArith(beyond, complex_field.PartsOfReal.At(e.TermAs[Real]("&0"))))
								})
						}))
					b.Show(
						"as functions",
						By(pointwise))
				}))
			realCut := a.TermAs[Fun[Real, Real]](
				"λs:real. " +
					"    COND(&0 ≤ s ∧ s ≤ &1, " +
					"        re(exp(complex_i * complex_of_real(&2 * π * (s * real_of_int(d))))), " +
					"        &0)")
			imaginaryCut := a.TermAs[Fun[Real, Real]](
				"λs:real. " +
					"    COND(&0 ≤ s ∧ s ≤ &1, " +
					"        im(exp(complex_i * complex_of_real(&2 * π * (s * real_of_int(d))))), " +
					"        &0)")
			continuousParts := a.Conjuncts(
				continuous,
				"the real part is continuous",
				"and the imaginary part")
			realWindow := a.Conjuncts(
				GroupPremises(continuousParts[0], At(window, realWave)),
				"the cut real part is integrable",
				"with its Riemann integral over [0, 1]")
			imaginaryWindow := a.Conjuncts(
				GroupPremises(continuousParts[1], At(window, imaginaryWave)),
				"the cut imaginary part is integrable",
				"with its Riemann integral over [0, 1]")
			measure := a.TermAs[Fun[Set[Real], extended_nonneg_real.ExtendedNonnegReal]](
				"lebesgue_outer_measure")
			integrable := a.Have(
				"the cut character is integrable, its cut parts being integrable",
				"complex_integrable(𝕌, «lebesgueSets», lebesgue_outer_measure, «factor»)",
				By(
					parts,
					realWindow[0],
					imaginaryWindow[0],
					lebesgue_measure.LebesgueMeasureOn,
					lebesgue_integral.LebesgueIntegrableIff.At(realCut),
					lebesgue_integral.LebesgueIntegrableIff.At(imaginaryCut),
					complex_measure_integral.ComplexIntegrableOfParts.At(carrier, lebesgue, measure, factor)))
			interval := a.TermAs[Set[Real]]("⟦&0, &1⟧")
			borelMeasurable := a.Have(
				"the cut character is Borel measurable",
				"complex_measurable(𝕌, borel_sets(real_topology), «factor»)",
				By(
					parts,
					continuousParts[0],
					continuousParts[1],
					borel_function.LineBorelSigmaAlgebra,
					borel_function.ClosedIntervalBorel.At(a.TermAs[Real]("&0"), a.TermAs[Real]("&1")),
					borel_function.ContinuousBorelMeasurable.At(realWave),
					borel_function.ContinuousBorelMeasurable.At(imaginaryWave),
					measurable_function.RealMeasurableOnEvent.At(carrier, borel, interval, realWave),
					measurable_function.RealMeasurableOnEvent.At(carrier, borel, interval, imaginaryWave),
					complex_measure_integral.ComplexMeasurableDef.At(carrier, borel, factor)))
			wave := a.TermAs[Fun[Real, Complex]](
				"λs:real. exp(complex_i * complex_of_real(&2 * π * (s * real_of_int(d))))")
			zero, one := a.TermAs[Real]("&0"), a.TermAs[Real]("&1")
			value := a.Have(
				"the integral of the cut character is the Riemann integral over [0, 1]",
				"complex_measure_integral(𝕌, «lebesgueSets», lebesgue_outer_measure, «factor») = "+
					"complex_integral(λs:real. exp(complex_i * complex_of_real(&2 * π * (s * real_of_int(d)))), "+
					"    &0, "+
					"    &1)",
				By(
					parts,
					realWindow[1],
					imaginaryWindow[1],
					lebesgue_integral.LebesgueIntegralEq.At(realCut),
					lebesgue_integral.LebesgueIntegralEq.At(imaginaryCut),
					complex_measure_integral.ComplexIntegralParts.At(carrier, lebesgue, measure, factor),
					a.Have(
						"the parts of the Riemann integral",
						"re(complex_integral(λs:real. exp(complex_i * complex_of_real(&2 * π * (s * real_of_int(d)))), "+
							"        &0, "+
							"        &1)) = "+
							"real_integral(λs:real. re(exp(complex_i * complex_of_real(&2 * π * (s * real_of_int(d))))), "+
							"    &0, "+
							"    &1) ∧ "+
							"im(complex_integral(λs:real. exp(complex_i * complex_of_real(&2 * π * (s * real_of_int(d)))), "+
							"        &0, "+
							"        &1)) = "+
							"real_integral(λs:real. im(exp(complex_i * complex_of_real(&2 * π * (s * real_of_int(d))))), "+
							"    &0, "+
							"    &1)",
						Simp(Fwd(path_integral.ComplexIntegralDef)),
						Basic()),
					complex_field.ComplexEq.At(
						a.TermAs[Complex]("complex_measure_integral(𝕌, «lebesgueSets», lebesgue_outer_measure, «factor»)"),
						a.TermAs[Complex](
							"complex_integral(λs:real. exp(complex_i * complex_of_real(&2 * π * (s * real_of_int(d)))), "+
								"    &0, "+
								"    &1)"))))
			unit := a.TermAs[Set[Real]]("⟦&0, &1⟧")
			onUnit := a.Have(
				"the parts of the character are continuous on [0, 1]",
				"real_continuous_on(⟦&0, &1⟧, "+
					"    λs:real. re(exp(complex_i * complex_of_real(&2 * π * (s * real_of_int(d)))))) ∧ "+
					"real_continuous_on(⟦&0, &1⟧, "+
					"    λs:real. im(exp(complex_i * complex_of_real(&2 * π * (s * real_of_int(d))))))",
				By(
					continuousParts[0],
					continuousParts[1],
					set_order.SubsetUniv.At(unit),
					real_continuous.ContinuousOnSubset.At(realWave, carrier, unit),
					real_continuous.ContinuousOnSubset.At(imaginaryWave, carrier, unit)))
			I, hasIntegral := a.ObtainAs[Complex](
				"the character has a Riemann integral I over [0, 1]",
				"∃I:complex. "+
					"    complex_has_integral( "+
					"        λs:real. exp(complex_i * complex_of_real(&2 * π * (s * real_of_int(d)))), &0, &1, I)",
				By(onUnit, path_integral.ComplexContinuousIntegrable.At(wave, zero, one)))
			twoPi := a.TermAs[Real]("&2 * π")
			scale := a.TermAs[Complex]("complex_of_real(&2 * π)")
			scaled := a.Have(
				"so 2π times it has the integral 2πI",
				"complex_integral(λs:real. "+
					"        complex_of_real(&2 * π) * "+
					"        exp(complex_i * complex_of_real(&2 * π * (s * real_of_int(d)))), "+
					"    &0, "+
					"    &1) = "+
					"complex_of_real(&2 * π) * I ∧ "+
					"complex_integral(λs:real. exp(complex_i * complex_of_real(&2 * π * (s * real_of_int(d)))), "+
					"    &0, "+
					"    &1) = "+
					"I",
				By(
					hasIntegral,
					path_integral.ComplexHasIntegralScale.At(wave, zero, one, scale, I),
					path_integral.ComplexHasIntegralValue.At(
						a.TermAs[Fun[Real, Complex]](
							"λs:real. "+
								"    complex_of_real(&2 * π) * exp(complex_i * complex_of_real(&2 * π * (s * real_of_int(d))))"),
						zero,
						one,
						a.TermAs[Complex]("complex_of_real(&2 * π) * I")),
					path_integral.ComplexHasIntegralValue.At(wave, zero, one, I)))
			circle := a.TermAs[Fun[Real, Complex]](
				"λt:real. exp(complex_i * complex_of_real(real_of_int(d) * t))")
			circleLine := a.Have(
				"e^{idt} runs along the line through id",
				"(λt:real. exp(complex_i * complex_of_real(real_of_int(d) * t))) = "+
					"(λt:real. exp(complex_of_real(t) * (complex_i * complex_of_real(real_of_int(d)))))",
				Funext(),
				Derive(func(b *Argument) {
					t := b.FixAs[Real]("t")
					b.Show(
						"the real factor t splits off",
						ByArith(Scaled(
							b.TermAs[Complex]("complex_i"),
							complex_field.OfRealMul.At(t, b.TermAs[Real]("real_of_int(d)")))))
				}))
			span := a.TermAs[Set[Real]]("⟦&0, &2 * π⟧")
			circleParts := a.Conjuncts(
				a.Have(
					"the parts of e^{idt} are continuous",
					"real_continuous_on(𝕌, λt:real. re(exp(complex_i * complex_of_real(real_of_int(d) * t)))) ∧ "+
						"real_continuous_on(𝕌, λt:real. im(exp(complex_i * complex_of_real(real_of_int(d) * t))))",
					circleLine.Rw(),
					By(ExpLineContinuous.At(a.TermAs[Complex]("complex_i * complex_of_real(real_of_int(d))")))),
				"the real part of e^{idt} is continuous",
				"so is its imaginary part")
			substitution := a.Have(
				"t = 2πs carries e^{idt}·2π to 2π times the character",
				"(λs:real. "+
					"    exp(complex_i * complex_of_real(real_of_int(d) * (&0 + &2 * π * s))) * "+
					"    complex_of_real(&2 * π)) = "+
					"(λs:real. "+
					"    complex_of_real(&2 * π) * exp(complex_i * complex_of_real(&2 * π * (s * real_of_int(d)))))",
				Funext(),
				Derive(func(b *Argument) {
					b.FixAs[Real]("s")
					b.Show(
						"the two exponents agree",
						ByArith(b.Have(
							"d(0 + 2πs) = 2π(sd)",
							"real_of_int(d) * (&0 + &2 * π * s) = &2 * π * (s * real_of_int(d))",
							ByArith())))
				}))
			pi := a.Conjuncts(
				real_trigonometry.PiBounds,
				"π is positive",
				"and below 4")
			circular := a.Have(
				"∫₀¹ 2π e^{2πisd} ds is ∫₀^{2π} e^{idt} dt, 2π or 0",
				"complex_integral(λs:real. "+
					"        complex_of_real(&2 * π) * "+
					"        exp(complex_i * complex_of_real(&2 * π * (s * real_of_int(d)))), "+
					"    &0, "+
					"    &1) = "+
					"COND(d = &0, complex_of_real(&2 * π), &0)",
				substitution.RwRev(),
				By(
					a.Have(
						"[0, 2π] holds its ends",
						"&0 ≤ &0 ∧ &0 ≤ &2 * π ∧ &0 ≤ &0 + &2 * π ∧ &0 + &2 * π ≤ &2 * π ∧ &0 + &2 * π = &2 * π",
						ByArith(pi[0])),
					circleParts[0],
					circleParts[1],
					set_order.SubsetUniv.At(span),
					real_continuous.ContinuousOnSubset.At(
						a.TermAs[Fun[Real, Real]]("λt:real. re(exp(complex_i * complex_of_real(real_of_int(d) * t)))"),
						carrier,
						span),
					real_continuous.ContinuousOnSubset.At(
						a.TermAs[Fun[Real, Real]]("λt:real. im(exp(complex_i * complex_of_real(real_of_int(d) * t)))"),
						carrier,
						span),
					path_integral.ComplexIntegralAffine.At(circle, zero, twoPi, twoPi, zero),
					path_integral.CircleCharacterIntegral.At(d)))
			a.Show(
				"measurable, integrable, and the integral is I",
				By(
					borelMeasurable,
					integrable,
					value,
					scaled,
					a.Have(
						"I is 1 or 0",
						"I = COND(d = &0, complex_of_real(&1), &0)",
						Derive(func(b *Argument) {
							b.Cases(b.TermAs[Bool]("d = &0"))
							b.When(
								"d = 0: 2πI = 2π",
								func(c *Argument, zero Fact) {
									c.Show(
										"divide by 2π",
										ByArith(zero, pi[0], scaled, circular))
								})
							b.Otherwise(
								"d ≠ 0: 2πI = 0",
								func(c *Argument, nonzero Fact) {
									c.Show(
										"divide by 2π",
										ByArith(nonzero, pi[0], scaled, circular))
								})
						}))))
		})
	}),
})}

// CubeCharacterIntegral — the character x ↦ e^{2πi⟨x, d⟩} of an integer
// vector d, cut to the unit cube [0, 1]ⁿ, is integrable on ℝⁿ with integral
// 1 when d vanishes below n and 0 otherwise. The cut character is the
// product of the one-dimensional characters at the coordinates, each cut to
// [0, 1], whose integrals are 1 or 0 by d(j) (UnitIntervalCharacter); the
// integral of the product is the product of the integrals
// (CoordinateProductIntegral), and a product of 1s and 0s is 1 exactly when
// every factor is.
var CubeCharacterIntegral = cubeCharacterIntegralThm{family.Add(registry.ProofEntry{
	Name: "CubeCharacterIntegral",
	Key:  "prop_c7829087e8daad98",
	Build: family.Theorem(Statement{
		Binders: "∀d:(num → int). ∀n:num.",
		Conclusion: "complex_integrable(«space»(n), " +
			"    borel_sets(euclidean_topology(n)), " +
			"    product_lebesgue(n), " +
			"    «character»(n)) ∧ " +
			"complex_measure_integral(«space»(n), " +
			"    borel_sets(euclidean_topology(n)), " +
			"    product_lebesgue(n), " +
			"    «character»(n)) = " +
			"COND(∀j:num. j < n ⇒ d(j) = &0, complex_of_real(&1), &0)",
		Abbrev: Abbrev{
			{Name: "space", Text: "λn:num. {x:num → real | vec⟨n⟩(real_of_num(0), x)}"},
			{Name: "character", Text: "λm:num. λx:(num → real). " +
				"    COND(∀j:num. j < m ⇒ &0 ≤ x(j) ∧ x(j) ≤ &1, " +
				"        exp(complex_i * complex_of_real(&2 * π * Σ_{j<m} x(j) * real_of_int(d(j)))), " +
				"        &0)"},
			{Name: "factor", Text: "λm:num. λs:real. " +
				"    COND(&0 ≤ s ∧ s ≤ &1, " +
				"        exp(complex_i * complex_of_real(&2 * π * (s * real_of_int(d(m))))), " +
				"        &0)"},
		},
	}, func(a *Argument, d *Arrow[Nat, Int], n *Expr[Nat]) {
		lastSplit := a.Have(
			"a condition on the indices below m + 1 is one below m and one at m",
			"∀m:num. ∀P:(num → bool). (∀j:num. j < m + 1 ⇒ P(j)) ⇔ (∀j:num. j < m ⇒ P(j)) ∧ P(m)",
			Derive(func(c *Argument) {
				m := c.FixAs[Nat]("m")
				c.FixAs[Fun[Nat, Bool]]("P")
				c.Iff()
				c.Forward(
					"below m + 1 covers below m and m",
					func(e *Argument, all Fact) {
						e.Show(
							"each lies below m + 1",
							By(all, nat_order.LessThanSucClause, nat_arith.Add1.At(m)))
					})
				c.Backward(
					"an index below m + 1 lies below m or is m",
					func(e *Argument, both Fact) {
						e.Show(
							"by the two cases",
							By(both, nat_order.LessThanSucClause, nat_arith.Add1.At(m)))
					})
			}))
		characters := a.Have(
			"the cut character is the product of the cut one-dimensional characters",
			"∀m:num. ∀x:num → real. "+
				"    «character»(m, x) = complex_product({j:num | j < m}, λj:num. «factor»(j, x(j)))",
			Derive(func(b *Argument) {
				m := b.FixAs[Nat]("m")
				b.Induct(m)
				b.Base(
					"on ℝ⁰ the cube condition is empty and the sum is 0, so the character is 1, the empty product",
					func(c *Argument) {
						c.FixAs[Fun[Nat, Real]]("x")
						vacuous := c.Have(
							"the cube condition on ℝ⁰ holds",
							"∀j:num. j < 0 ⇒ &0 ≤ x(j) ∧ x(j) ≤ &1",
							Derive(func(e *Argument) {
								e.FixAs[Nat]("j")
								below := e.Assume()
								e.Show(
									"no j lies below 0",
									ByArith(below))
							}))
						c.Show(
							"the empty sum is 0 and e⁰ = 1",
							ByArith(
								vacuous,
								c.Have(
									"the sum and the product over no index are 0 and 1",
									"Σ_{j<0} x(j) * real_of_int(d(j)) = &0 ∧ "+
										"complex_product({j:num | j < 0}, λj:num. «factor»(j, x(j))) = complex_of_real(&1)",
									By(
										real_sum.BelowClauses.At(c.TermAs[Fun[Nat, Real]]("λj:num. x(j) * real_of_int(d(j))")),
										complex_field.ComplexProductBelowClauses.At(
											c.TermAs[Fun[Nat, Complex]]("λj:num. «factor»(j, x(j))")))),
								complex_exp.ExpZero))
					})
				b.Step(
					"one more coordinate splits off its cut character",
					func(c *Argument, ih Fact) {
						x := c.FixAs[Fun[Nat, Real]]("x")
						sumLast := c.Have(
							"one more term",
							"Σ_{j<m + 1} x(j) * real_of_int(d(j)) = "+
								"Σ_{j<m} x(j) * real_of_int(d(j)) + x(m) * real_of_int(d(m))",
							By(
								real_sum.BelowClauses.At(c.TermAs[Fun[Nat, Real]]("λj:num. x(j) * real_of_int(d(j))")),
								nat_arith.Add1.At(m)))
						inner := c.TermAs[Real]("&2 * π * Σ_{j<m} x(j) * real_of_int(d(j))")
						outer := c.TermAs[Real]("&2 * π * (x(m) * real_of_int(d(m)))")
						expSplit := c.Have(
							"the phase of a sum is the product of the phases",
							"exp(complex_i * "+
								"    complex_of_real(&2 * π * (Σ_{j<m} x(j) * real_of_int(d(j)) + x(m) * real_of_int(d(m))))) = "+
								"exp(complex_i * complex_of_real(&2 * π * Σ_{j<m} x(j) * real_of_int(d(j)))) * "+
								"exp(complex_i * complex_of_real(&2 * π * (x(m) * real_of_int(d(m)))))",
							ByArith(
								complex_power_series.ExpAdd.At(
									c.TermAs[Complex]("complex_i * complex_of_real(&2 * π * Σ_{j<m} x(j) * real_of_int(d(j)))"),
									c.TermAs[Complex]("complex_i * complex_of_real(&2 * π * (x(m) * real_of_int(d(m))))")),
								Scaled(c.TermAs[Complex]("complex_i"), complex_field.OfRealAdd.At(inner, outer))))
						step := c.Have(
							"the character below m + 1 is the one below m times the factor at m",
							"«character»(m + 1, x) = «character»(m, x) * «factor»(m, x(m))",
							lastSplit.At(m, c.TermAs[Fun[Nat, Bool]]("λj:num. &0 ≤ x(j) ∧ x(j) ≤ &1")).Rw(),
							sumLast.Rw(),
							CondRewrite(),
							ByArith(expSplit))
						c.Show(
							"and the product below m + 1 gains the same factor",
							ByArith(
								step,
								ih.At(x),
								complex_field.ComplexProductBelowClauses.At(
									c.TermAs[Fun[Nat, Complex]]("λj:num. «factor»(j, x(j))")),
								nat_arith.Add1.At(m)))
					})
			}))
		indicators := a.Have(
			"a product of indicators of d(j) = 0 is the indicator that d vanishes below m",
			"∀m:num. "+
				"    complex_product({j:num | j < m}, λj:num. COND(d(j) = &0, complex_of_real(&1), &0)) = "+
				"    COND(∀j:num. j < m ⇒ d(j) = &0, complex_of_real(&1), &0)",
			Derive(func(b *Argument) {
				m := b.FixAs[Nat]("m")
				indicator := b.TermAs[Fun[Nat, Complex]]("λj:num. COND(d(j) = &0, complex_of_real(&1), &0)")
				b.Induct(m)
				b.Base(
					"no index lies below 0, and the empty product is 1",
					func(c *Argument) {
						c.Show(
							"d vanishes below 0",
							ByArith(complex_field.ComplexProductBelowClauses.At(indicator)))
					})
				b.Step(
					"one more index",
					func(c *Argument, ih Fact) {
						split := c.Have(
							"the indicator below m + 1 is the one below m times the one at m",
							"COND(∀j:num. j < m + 1 ⇒ d(j) = &0, complex_of_real(&1), &0) = "+
								"COND(∀j:num. j < m ⇒ d(j) = &0, complex_of_real(&1), &0) * "+
								"COND(d(m) = &0, complex_of_real(&1), &0)",
							lastSplit.At(m, c.TermAs[Fun[Nat, Bool]]("λj:num. d(j) = &0")).Rw(),
							CondRewrite(),
							ByArith())
						c.Show(
							"and the product gains the indicator at m",
							ByArith(split, ih, complex_field.ComplexProductBelowClauses.At(indicator), nat_arith.Add1.At(m)))
					})
			}))
		integrals := a.Have(
			"each cut one-dimensional character is integrable "+
				"and Borel measurable, with integral 1 or 0 by d(j)",
			"∀j:num. "+
				"    complex_integrable(𝕌, «lebesgueSets», lebesgue_outer_measure, «factor»(j)) ∧ "+
				"    complex_measurable(𝕌, borel_sets(real_topology), «factor»(j)) ∧ "+
				"    complex_measure_integral(𝕌, «lebesgueSets», lebesgue_outer_measure, «factor»(j)) = "+
				"    COND(d(j) = &0, complex_of_real(&1), &0)",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("j")
				b.Show(
					"the character on the line",
					By(UnitIntervalCharacter.At(b.TermAs[Int]("d(j)"))))
			}))
		a.Show(
			"the cut character is the product of the cut characters, "+
				"and the product of their integrals is the indicator",
			By(
				GroupPremises(
					integrals,
					product_coordinates.CoordinateProductIntegral.At(
						n, a.TermAs[Fun[Nat, Fun[Real, Complex]]]("«factor»"))),
				indicators.At(n),
				a.Have(
					"the cut character on ℝⁿ is the product of the cut characters",
					"«character»(n) = (λx:num → real. complex_product({j:num | j < n}, λj:num. «factor»(j, x(j))))",
					Funext(),
					By(characters)),
				a.Have(
					"the product of the integrals is the product of the indicators",
					"complex_product({j:num | j < n}, "+
						"    λj:num. complex_measure_integral(𝕌, «lebesgueSets», lebesgue_outer_measure, «factor»(j))) = "+
						"complex_product({j:num | j < n}, λj:num. COND(d(j) = &0, complex_of_real(&1), &0))",
					By(integrals, complex_field.ProductCongruence))))
	}),
})}

// PhaseCoefficient — the Fourier coefficients of the phase e^{2πi⟨z, m⟩} of an
// index m are 1 at k = m and 0 at every other index k: the coefficient's
// integrand is the cut character of m − k (ExpAdd), whose integral is 1 when
// m − k vanishes below n and 0 otherwise (CubeCharacterIntegral), and two
// indices agreeing below n agree everywhere.
var PhaseCoefficient = phaseCoefficientThm{family.Add(registry.ProofEntry{
	Name: "PhaseCoefficient",
	Key:  "prop_d103ac4974dbcbbf",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. ∀m k:(num → int).",
		Hypotheses: []string{
			"m ∈ poisson_indices(n)",
			"k ∈ poisson_indices(n)",
		},
		Conclusion: "poisson_coef(n, " +
			"    λz:(num → real). poisson_phase(n, z, λj:num. real_of_int(m(j))), " +
			"    k) = " +
			"COND(m = k, complex_of_real(&1), &0)",
	}, func(a *Argument, n *Expr[Nat], m, k *Arrow[Nat, Int], mIndex, kIndex Fact) {
		below := a.TermAs[Set[Nat]]("{j:num | j < n}")
		dot := a.Have(
			"⟨z, m⟩ − ⟨z, k⟩ = ⟨z, m − k⟩",
			"∀z:(num → real). "+
				"    poisson_dot(n, z, λj:num. real_of_int(m(j))) - "+
				"    poisson_dot(n, z, λj:num. real_of_int(k(j))) = "+
				"    Σ_{j<n} z(j) * real_of_int(m(j) - k(j))",
			Derive(func(b *Argument) {
				b.FixAs[Fun[Nat, Real]]("z")
				termwise := b.Have(
					"term by term",
					"∀j:num. z(j) * real_of_int(m(j) - k(j)) = z(j) * real_of_int(m(j)) - z(j) * real_of_int(k(j))",
					Derive(func(c *Argument) {
						c.FixAs[Nat]("j")
						c.Show(
							"the cast of a difference",
							ByArith(Scaled(
								c.TermAs[Real]("z(j)"), real_int.SubBridge.At(c.TermAs[Int]("m(j)"), c.TermAs[Int]("k(j)")))))
					}))
				b.Show(
					"the sum of the differences",
					Simp(Fwd(PoissonDotDef)),
					By(
						termwise,
						num_segment.FiniteBelowStrict.At(n),
						real_sum.Sub.At(
							below,
							b.TermAs[Fun[Nat, Real]]("λj:num. z(j) * real_of_int(m(j))"),
							b.TermAs[Fun[Nat, Real]]("λj:num. z(j) * real_of_int(k(j))")),
						real_sum.CongruenceEverywhere.At(
							below,
							b.TermAs[Fun[Nat, Real]]("λj:num. z(j) * real_of_int(m(j) - k(j))"),
							b.TermAs[Fun[Nat, Real]]("λj:num. z(j) * real_of_int(m(j)) - z(j) * real_of_int(k(j))"))))
			}))
		integrand := a.Have(
			"the coefficient's integrand is the cut character of m − k",
			"(λx:(num → real). "+
				"    COND(∀j:num. j < n ⇒ &0 ≤ x(j) ∧ x(j) ≤ &1, "+
				"        poisson_phase(n, x, λj:num. real_of_int(m(j))) * "+
				"        exp(-complex_i * "+
				"            complex_of_real(&2 * π * poisson_dot(n, x, λj:num. real_of_int(k(j))))), "+
				"        &0)) = "+
				"(λx:(num → real). "+
				"    COND(∀j:num. j < n ⇒ &0 ≤ x(j) ∧ x(j) ≤ &1, "+
				"        exp(complex_i * complex_of_real(&2 * π * Σ_{j<n} x(j) * real_of_int(m(j) - k(j)))), "+
				"        &0))",
			Funext(),
			Derive(func(b *Argument) {
				x := b.FixAs[Fun[Nat, Real]]("x")
				exponent := b.Have(
					"the exponent of the character is the sum of the two exponents",
					"complex_i * complex_of_real(&2 * π * Σ_{j<n} x(j) * real_of_int(m(j) - k(j))) = "+
						"complex_i * complex_of_real(&2 * π * poisson_dot(n, x, λj:num. real_of_int(m(j)))) + "+
						"-complex_i * complex_of_real(&2 * π * poisson_dot(n, x, λj:num. real_of_int(k(j))))",
					dot.At(x).RwRev(),
					ByArith(Scaled(
						b.TermAs[Complex]("complex_i"),
						complex_field.OfRealSub.At(
							b.TermAs[Real]("&2 * π * poisson_dot(n, x, λj:num. real_of_int(m(j)))"),
							b.TermAs[Real]("&2 * π * poisson_dot(n, x, λj:num. real_of_int(k(j)))")))))
				b.Show(
					"e^{a + b} = e^a e^b",
					Simp(Fwd(PoissonPhaseDef)),
					exponent.Rw(),
					Simp(Fwd(complex_power_series.ExpAdd)),
					CondRewrite(),
					Basic())
			}))
		difference := a.TermAs[Fun[Nat, Int]]("λj:num. m(j) - k(j)")
		value := a.Conjuncts(
			CubeCharacterIntegral.At(difference, n),
			"the cut character of m − k is integrable",
			"with integral 1 when m − k vanishes below n and 0 otherwise")
		mZero := a.Have(
			"m vanishes from n on",
			"∀j:num. n ≤ j ⇒ m(j) = &0",
			BySets(mIndex, PoissonIndicesZeroTail.At(n)))
		kZero := a.Have(
			"k vanishes from n on",
			"∀j:num. n ≤ j ⇒ k(j) = &0",
			BySets(kIndex, PoissonIndicesZeroTail.At(n)))
		same := a.Have(
			"m − k vanishes below n exactly when m = k",
			"(∀j:num. j < n ⇒ m(j) - k(j) = &0) ⇔ m = k",
			Derive(func(b *Argument) {
				b.Iff()
				b.Forward(
					"agreeing below n and vanishing from n on, m and k agree",
					func(c *Argument, zero Fact) {
						c.Do(Funext())
						j := c.FixAs[Nat]("j")
						c.Cases(c.TermAs[Bool]("j < n"))
						c.When(
							"below n",
							func(e *Argument, inRange Fact) {
								e.Show(
									"m(j) − k(j) = 0",
									ByArith(inRange, zero.At(j)))
							})
						c.Otherwise(
							"from n on both vanish",
							func(e *Argument, past Fact) {
								e.Show(
									"m(j) = 0 = k(j)",
									ByArith(past, mZero.At(j), kZero.At(j)))
							})
					})
				b.Backward(
					"equal indices have difference 0",
					func(c *Argument, equal Fact) {
						c.FixAs[Nat]("j")
						c.Assume()
						c.Show(
							"k(j) − k(j) = 0",
							equal.Rw(),
							ByArith())
					})
			}))
		a.Show(
			"the integral of the cut character of m − k",
			By(
				PoissonCoefDef.At(
					n,
					a.TermAs[Fun[Fun[Nat, Real], Complex]](
						"λz:(num → real). poisson_phase(n, z, λj:num. real_of_int(m(j)))"),
					k),
				integrand,
				a.Simplified(value[1], Fwd(same))))
	}),
})}
