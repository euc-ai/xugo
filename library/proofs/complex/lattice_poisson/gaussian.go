package lattice_poisson

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/complex/cauchy_integral"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_abs"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_derivative"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_exp"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_field"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_power_series"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_topology"
	"github.com/euc-ai/xugo/library/proofs/complex/holomorphic_integral"
	"github.com/euc-ai/xugo/library/proofs/complex/path_integral"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_product"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/measure/complex_measure_integral"
	"github.com/euc-ai/xugo/library/proofs/measure/measure_integral"
	"github.com/euc-ai/xugo/library/proofs/measure/nonneg_integral"
	"github.com/euc-ai/xugo/library/proofs/measure/product_coordinates/product_coordinates"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/real/extended_nonneg_real"
	"github.com/euc-ai/xugo/library/proofs/real/lebesgue_integral"
	"github.com/euc-ai/xugo/library/proofs/real/lebesgue_measure"
	"github.com/euc-ai/xugo/library/proofs/real/lebesgue_riemann"
	"github.com/euc-ai/xugo/library/proofs/real/real_continuous"
	"github.com/euc-ai/xugo/library/proofs/real/real_exp_log"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_sgn_abs"
	"github.com/euc-ai/xugo/library/proofs/real/real_sqrt"
	"github.com/euc-ai/xugo/library/proofs/real/real_trigonometry"
	"github.com/euc-ai/xugo/library/proofs/sets/sigma_algebra"
	"github.com/euc-ai/xugo/library/registry"
)

// GaussianExponentialIntegral — a Gaussian of width 1/t times a real
// exponential e^{2πcx} has integral e^{π(c/t)²}/t over the line. The
// substitution x = c/t² + y/t completes the square, turning the integrand
// into e^{π(c/t)²}/t times e^{−πy²}, whose integral is one: the substitution
// x = y/√π carries e^{−πx²} to e^{−y²}/√π, and the integral of e^{−y²} is √π.
var GaussianExponentialIntegral = gaussianExponentialIntegralThm{family.Add(registry.ProofEntry{
	Name: "GaussianExponentialIntegral",
	Key:  "prop_b6dbaf8a654e808",
	Build: family.Sections(Statement{
		Binders:    "∀t c:real.",
		Hypotheses: []string{"&0 < t"},
		Conclusion: "lebesgue_integrable(«integrand») ∧ " +
			"lebesgue_integral(«integrand») = exp(π * (c / t) ^ 2) / t",
		Abbrev: Abbrev{
			{Name: "integrand", Text: "λx:real. exp(-π * (t * x) ^ 2 + &2 * π * c * x)"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		fromMass := ctx.Lemma(Statement{
			Binders: "∀f:(real → real). ∀L:real.",
			Hypotheses: []string{
				"∀x:real. &0 ≤ f(x)",
				"real_continuous_on(𝕌, f)",
				"nonneg_integral(𝕌, «lebesgueSets», lebesgue_outer_measure, λx:real. extended_of_real(f(x))) = " +
					"extended_of_real(L)",
				"&0 ≤ L",
			},
			Conclusion: "lebesgue_integrable(f) ∧ lebesgue_integral(f) = L",
		}, func(
			a *Argument,
			f *Arrow[Real, Real],
			L *Expr[Real],
			nonneg, continuous, mass, valueNonneg Fact,
		) {
			carrier := a.TermAs[Set[Real]]("𝕌")
			lebesgue := a.TermAs[Set[Set[Real]]]("«lebesgueSets»")
			μ := a.TermAs[Fun[Set[Real], extended_nonneg_real.ExtendedNonnegReal]]("lebesgue_outer_measure")
			measurable := a.Have(
				"a continuous function is Lebesgue measurable",
				"real_measurable(𝕌, «lebesgueSets», f)",
				By(continuous, lebesgue_integral.ContinuousLebesgueMeasurable.At(f)))
			absolute := a.Have(
				"a nonnegative function is its own absolute value",
				"(λx:real. extended_of_real(|f(x)|)) = (λx:real. extended_of_real(f(x)))",
				Funext(),
				Derive(func(b *Argument) {
					x := b.FixAs[Real]("x")
					b.Show(
						"the value is nonnegative",
						By(Normalized, nonneg.At(x), real_sgn_abs.AbsFixedIffNonneg.At(f.Apply(x))))
				}))
			a.Show(
				"a finite nonnegative integral makes the function integrable, with that integral",
				By(
					measurable,
					absolute,
					mass,
					nonneg,
					valueNonneg,
					extended_nonneg_real.OfRealNotInfinity.At(L),
					extended_nonneg_real.ToRealOfReal.At(L),
					measure_integral.IntegralOfNonneg.At(carrier, lebesgue, μ, f),
					measure_integral.RealIntegrableDef.At(carrier, lebesgue, μ, f),
					lebesgue_integral.LebesgueHasIntegralIff.At(f, L)))
		})

		unitMass := ctx.Lemma(
			"nonneg_integral(𝕌, "+
				"    «lebesgueSets», "+
				"    lebesgue_outer_measure, "+
				"    λx:real. extended_of_real(exp(-π * x ^ 2))) = "+
				"extended_of_real(&1)",
			func(a *Argument) {
				carrier := a.TermAs[Set[Real]]("𝕌")
				lebesgue := a.TermAs[Set[Set[Real]]]("«lebesgueSets»")
				μ := a.TermAs[Fun[Set[Real], extended_nonneg_real.ExtendedNonnegReal]]("lebesgue_outer_measure")
				pi, root := a.TermAs[Real]("π"), a.TermAs[Real]("real_sqrt(π)")
				width := a.TermAs[Real]("&1 / real_sqrt(π)")
				zero := a.TermAs[Real]("&0")
				gaussian := a.TermAs[Fun[Real, Real]]("λx:real. exp(-π * x ^ 2)")
				standard := a.TermAs[Fun[Real, Real]]("λx:real. exp(-x ^ 2)")
				square := a.Have(
					"√π squares to π",
					"real_sqrt(π) ^ 2 = π",
					By(
						real_trigonometry.PiBounds,
						real_order_ring.LessEqOfLessThan.At(zero, pi),
						real_sqrt.SqrtPowTwo.At(pi)))
				rootPositive := a.Have(
					"√π is positive",
					"&0 < real_sqrt(π)",
					By(real_trigonometry.PiBounds, real_sqrt.SqrtPos.At(pi)))
				widthPositive := a.Have(
					"1/√π is positive",
					"&0 < &1 / real_sqrt(π)",
					ByArith(rootPositive))
				continuous := a.Have(
					"the Gaussian is continuous",
					"real_continuous_on(𝕌, λx:real. exp(-π * x ^ 2))",
					By(
						a.Have(
							"the Gaussian is the quadratic exponential centred at 0",
							"∀x:real. x ∈ 𝕌 ⇒ &1 * exp(-π * ((x - &0) * (x - &0))) = exp(-π * x ^ 2)",
							Derive(func(b *Argument) {
								b.FixAs[Real]("x")
								b.Assume()
								b.Show(
									"expand the square",
									ByArith())
							})),
						real_exp_log.ExponentialQuadraticContinuous.At(zero, a.TermAs[Real]("-π"), a.TermAs[Real]("&1")),
						real_continuous.ContinuousOnCongruence.At(
							carrier,
							a.TermAs[Fun[Real, Real]]("λx:real. &1 * exp(-π * ((x - &0) * (x - &0)))"),
							gaussian)))
				positive := a.Have(
					"the Gaussian is positive",
					"∀x:real. &0 ≤ exp(-π * x ^ 2)",
					Derive(func(b *Argument) {
						b.FixAs[Real]("x")
						b.Show(
							"the exponential is positive",
							ByArith(real_exp_log.ExpPositive.At(b.TermAs[Real]("-π * x ^ 2"))))
					}))
				change := a.Have(
					"substitute x = y/√π",
					"nonneg_integral(𝕌, "+
						"    «lebesgueSets», "+
						"    lebesgue_outer_measure, "+
						"    λy:real. "+
						"        extended_of_real(&1 / real_sqrt(π) * exp(-π * (&0 + &1 / real_sqrt(π) * y) ^ 2))) = "+
						"nonneg_integral(𝕌, "+
						"    «lebesgueSets», "+
						"    lebesgue_outer_measure, "+
						"    λx:real. extended_of_real(exp(-π * x ^ 2)))",
					By(
						positive,
						continuous,
						widthPositive,
						lebesgue_riemann.LebesgueNonnegIntegralAffineChange.At(gaussian, zero, width)))
				kernel := a.Have(
					"the substituted integrand is e^{−y²}/√π",
					"(λy:real. extended_of_real(&1 / real_sqrt(π) * exp(-π * (&0 + &1 / real_sqrt(π) * y) ^ 2))) = "+
						"(λy:real. extended_of_real(&1 / real_sqrt(π)) * extended_of_real(exp(-y ^ 2)))",
					Funext(),
					Derive(func(b *Argument) {
						b.FixAs[Real]("y")
						b.Show(
							"π times the square of y/√π is the square of y",
							ByArith(
								rootPositive,
								Scaled(b.TermAs[Real]("y ^ 2"), square),
								extended_nonneg_real.OfRealMul.At(width, b.TermAs[Real]("exp(-y ^ 2)"))))
					}))
				standardMass := a.Have(
					"the integral of e^{−y²} is √π",
					"nonneg_integral(𝕌, "+
						"    «lebesgueSets», "+
						"    lebesgue_outer_measure, "+
						"    λx:real. extended_of_real(exp(-x ^ 2))) = "+
						"extended_of_real(real_sqrt(π))",
					By(
						a.Have(
							"the standard Gaussian is nonnegative",
							"∀x:real. x ∈ 𝕌 ⇒ &0 ≤ exp(-x ^ 2)",
							Derive(func(b *Argument) {
								b.FixAs[Real]("x")
								b.Assume()
								b.Show(
									"the exponential is positive",
									ByArith(real_exp_log.ExpPositive.At(b.TermAs[Real]("-x ^ 2"))))
							})),
						lebesgue_riemann.GaussianIntegral,
						lebesgue_integral.LebesgueHasIntegralIff.At(standard, root),
						measure_integral.IntegralNonnegEmbedding.At(carrier, lebesgue, μ, standard)))
				widthNonneg := a.Have(
					"1/√π is nonnegative",
					"&0 ≤ &1 / real_sqrt(π)",
					ByArith(rootPositive))
				a.Show(
					"take 1/√π out of the integral and cancel it against √π",
					By(
						widthNonneg,
						change,
						kernel,
						standardMass,
						a.Have(
							"1/√π times √π is one",
							"extended_of_real(&1 / real_sqrt(π)) * extended_of_real(real_sqrt(π)) = extended_of_real(&1)",
							ByArith(rootPositive, extended_nonneg_real.OfRealMul.At(width, root))),
						lebesgue_measure.LebesgueMeasureOn,
						nonneg_integral.NonnegIntegralScale.At(
							carrier,
							lebesgue,
							μ,
							a.TermAs[Fun[Real, extended_nonneg_real.ExtendedNonnegReal]](
								"λx:real. extended_of_real(exp(-x ^ 2))"),
							width)))
			})

		return ctx.Theorem(headline, func(a *Argument, t, c *Expr[Real], positive Fact) {
			carrier := a.TermAs[Set[Real]]("𝕌")
			lebesgue := a.TermAs[Set[Set[Real]]]("«lebesgueSets»")
			μ := a.TermAs[Fun[Set[Real], extended_nonneg_real.ExtendedNonnegReal]]("lebesgue_outer_measure")
			integrand := a.TermAs[Fun[Real, Real]]("«integrand»")
			value := a.TermAs[Real]("exp(π * (c / t) ^ 2) / t")
			centre := a.TermAs[Real]("c / t ^ 2")
			width := a.TermAs[Real]("&1 / t")
			height := a.TermAs[Real]("π * (c / t) ^ 2")
			continuous := a.Have(
				"the integrand is continuous",
				"real_continuous_on(𝕌, «integrand»)",
				By(
					a.Have(
						"complete the square",
						Statement{
							Binders: "∀x:real.",
							Hypotheses: []string{
								"x ∈ 𝕌",
							},
							Conclusion: "exp(π * (c / t) ^ 2) * exp(-π * t ^ 2 * ((x - c / t ^ 2) * (x - c / t ^ 2))) = " +
								"exp(-π * (t * x) ^ 2 + &2 * π * c * x)",
						},
						Derive(func(b *Argument) {
							b.FixAs[Real]("x")
							b.Assume()
							b.Show(
								"the exponents agree",
								ByArith(
									positive,
									real_exp_log.ExpAdd.At(
										height,
										b.TermAs[Real]("-π * t ^ 2 * ((x - c / t ^ 2) * (x - c / t ^ 2))"))))
						})),
					real_exp_log.ExponentialQuadraticContinuous.At(
						centre, a.TermAs[Real]("-π * t ^ 2"), a.TermAs[Real]("exp(π * (c / t) ^ 2)")),
					real_continuous.ContinuousOnCongruence.At(
						carrier,
						a.TermAs[Fun[Real, Real]](
							"λx:real. exp(π * (c / t) ^ 2) * exp(-π * t ^ 2 * ((x - c / t ^ 2) * (x - c / t ^ 2)))"),
						integrand)))
			nonneg := a.Have(
				"the integrand is positive",
				"∀x:real. &0 ≤ exp(-π * (t * x) ^ 2 + &2 * π * c * x)",
				Derive(func(b *Argument) {
					b.FixAs[Real]("x")
					b.Show(
						"the exponential is positive",
						ByArith(real_exp_log.ExpPositive.At(b.TermAs[Real]("-π * (t * x) ^ 2 + &2 * π * c * x"))))
				}))
			change := a.Have(
				"substitute x = c/t² + y/t",
				"nonneg_integral(𝕌, "+
					"    «lebesgueSets», "+
					"    lebesgue_outer_measure, "+
					"    λy:real. "+
					"        extended_of_real(&1 / "+
					"            t * "+
					"            exp(-π * (t * (c / t ^ 2 + &1 / t * y)) ^ 2 + "+
					"                &2 * π * c * (c / t ^ 2 + &1 / t * y)))) = "+
					"nonneg_integral(𝕌, "+
					"    «lebesgueSets», "+
					"    lebesgue_outer_measure, "+
					"    λx:real. extended_of_real(«integrand»(x)))",
				By(
					nonneg,
					continuous,
					a.Have(
						"1/t is positive",
						"&0 < &1 / t",
						ByArith(positive)),
					lebesgue_riemann.LebesgueNonnegIntegralAffineChange.At(integrand, centre, width)))
			kernel := a.Have(
				"the substituted integrand is e^{π(c/t)²}/t times the unit Gaussian",
				"(λy:real. "+
					"    extended_of_real(&1 / "+
					"        t * "+
					"        exp(-π * (t * (c / t ^ 2 + &1 / t * y)) ^ 2 + "+
					"            &2 * π * c * (c / t ^ 2 + &1 / t * y)))) = "+
					"(λy:real. extended_of_real(exp(π * (c / t) ^ 2) / t) * extended_of_real(exp(-π * y ^ 2)))",
				Funext(),
				Derive(func(b *Argument) {
					b.FixAs[Real]("y")
					exponent := b.Have(
						"the exponent splits off π(c/t)²",
						"-π * (t * (c / t ^ 2 + &1 / t * y)) ^ 2 + &2 * π * c * (c / t ^ 2 + &1 / t * y) = "+
							"π * (c / t) ^ 2 + -π * y ^ 2",
						ByArith(positive))
					factored := b.Have(
						"so the exponential factors",
						"&1 / t * exp(-π * (t * (c / t ^ 2 + &1 / t * y)) ^ 2 + &2 * π * c * (c / t ^ 2 + &1 / t * y)) = "+
							"exp(π * (c / t) ^ 2) / t * exp(-π * y ^ 2)",
						ByArith(positive, exponent, real_exp_log.ExpAdd.At(height, b.TermAs[Real]("-π * y ^ 2"))))
					b.Show(
						"both factors are nonnegative",
						ByArith(
							positive,
							factored,
							real_exp_log.ExpPositive.At(height),
							extended_nonneg_real.OfRealMul.At(value, b.TermAs[Real]("exp(-π * y ^ 2)"))))
				}))
			valueNonneg := a.Have(
				"the value is nonnegative",
				"&0 ≤ exp(π * (c / t) ^ 2) / t",
				ByArith(positive, real_exp_log.ExpPositive.At(height)))
			mass := a.Have(
				"the nonnegative integral is e^{π(c/t)²}/t",
				"nonneg_integral(𝕌, "+
					"    «lebesgueSets», "+
					"    lebesgue_outer_measure, "+
					"    λx:real. extended_of_real(«integrand»(x))) = "+
					"extended_of_real(exp(π * (c / t) ^ 2) / t)",
				ByArith(
					valueNonneg,
					change,
					kernel,
					unitMass,
					lebesgue_measure.LebesgueMeasureOn,
					nonneg_integral.NonnegIntegralScale.At(
						carrier,
						lebesgue,
						μ,
						a.TermAs[Fun[Real, extended_nonneg_real.ExtendedNonnegReal]](
							"λx:real. extended_of_real(exp(-π * x ^ 2))"),
						value),
					extended_nonneg_real.OfRealMul.At(value, a.TermAs[Real]("&1"))))
			a.Show(
				"the integrand is integrable with that integral",
				By(nonneg, continuous, mass, valueNonneg, At(fromMass, integrand, value)))
		})
	}),
})}

// GaussianLaplaceTransform — for a complex parameter z the Gaussian of width
// 1/t against e^{2πxz} integrates to e^{πz²/t²}/t, and its moment, the
// integrand weighted by 2πx, to the derivative of that value in z, 2πz/t²
// times it. On the disc of radius |z| + 1 the integral is holomorphic in the
// parameter, with the moment's integral as its derivative
// (HolomorphicIntegral), the integrand and its moment being dominated near
// each parameter by two real-parameter Gaussians; it agrees with
// e^{πw²/t²}/t at real w (GaussianExponentialIntegral), so on the whole disc
// by the identity theorem, and near z the two have one derivative.
var GaussianLaplaceTransform = gaussianLaplaceTransformThm{family.Add(registry.ProofEntry{
	Name: "GaussianLaplaceTransform",
	Key:  "prop_6c033b4152130ec1",
	Build: family.Sections(Statement{
		Binders:    "∀t:real. ∀z:complex.",
		Hypotheses: []string{"&0 < t"},
		Conclusion: "complex_integrable(𝕌, «lebesgueSets», lebesgue_outer_measure, «kernel»(t, z)) ∧ " +
			"complex_measure_integral(𝕌, «lebesgueSets», lebesgue_outer_measure, «kernel»(t, z)) = " +
			"«closed»(t, z) ∧ " +
			"complex_integrable(𝕌, «lebesgueSets», lebesgue_outer_measure, «moment»(t, z)) ∧ " +
			"complex_measure_integral(𝕌, «lebesgueSets», lebesgue_outer_measure, «moment»(t, z)) = " +
			"complex_of_real(&2 * π / t ^ 2) * z * «closed»(t, z)",
		Abbrev: Abbrev{
			{Name: "kernel", Text: "λτ:real. λw:complex. λx:real. " +
				"    complex_of_real(exp(-π * (τ * x) ^ 2)) * exp(complex_of_real(&2 * π * x) * w)"},
			{Name: "moment", Text: "λτ:real. λw:complex. λx:real. " +
				"    complex_of_real(exp(-π * (τ * x) ^ 2)) * " +
				"    (complex_of_real(&2 * π * x) * exp(complex_of_real(&2 * π * x) * w))"},
			{Name: "closed", Text: "λτ:real. λw:complex. " +
				"    complex_of_real(&1 / τ) * exp(complex_of_real(π / τ ^ 2) * (w * w))"},
			{Name: "disc", Text: "{w:complex | |w - complex_of_real(&0)| < |z| + &1}"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		measurableWave := ctx.Lemma(
			"∀k:real. ∀w:complex. "+
				"    complex_measurable(𝕌, «lebesgueSets», λx:real. exp(complex_of_real(k * x) * w))",
			func(a *Argument, k *Expr[Real], w *Expr[Complex]) {
				line := a.TermAs[Fun[Real, Complex]]("λx:real. exp(complex_of_real(x) * (complex_of_real(k) * w))")
				parts := a.Conjuncts(
					ExpLineContinuous.At(a.TermAs[Complex]("complex_of_real(k) * w")),
					"the exponential along the line of direction k·w has a continuous real part",
					"and imaginary part")
				same := a.Have(
					"that line is the map x ↦ (k·x)·w",
					"(λx:real. exp(complex_of_real(x) * (complex_of_real(k) * w))) = "+
						"(λx:real. exp(complex_of_real(k * x) * w))",
					Funext(),
					Derive(func(b *Argument) {
						x := b.FixAs[Real]("x")
						b.Show(
							"the exponents agree",
							ByArith(Scaled(w, complex_field.OfRealMul.At(k, x))))
					}))
				a.Show(
					"continuous parts are measurable",
					By(same, parts[0], parts[1], complex_measure_integral.ComplexContinuousMeasurable.At(line)))
			})

		measurableReal := ctx.Lemma(Statement{
			Binders:    "∀f:(real → real).",
			Hypotheses: []string{"real_continuous_on(𝕌, f)"},
			Conclusion: "complex_measurable(𝕌, «lebesgueSets», λx:real. complex_of_real(f(x)))",
		}, func(a *Argument, f *Arrow[Real, Real], continuous Fact) {
			carrier := a.TermAs[Set[Real]]("𝕌")
			zero := a.TermAs[Real]("&0")
			realPart := a.Have(
				"its real part is f",
				"(λx:real. re(complex_of_real(f(x)))) = f",
				Funext(),
				Derive(func(b *Argument) {
					x := b.FixAs[Real]("x")
					b.Show(
						"the real part of a real number",
						By(complex_field.PartsOfReal.At(f.Apply(x))))
				}))
			imaginaryPart := a.Have(
				"its imaginary part is 0",
				"(λx:real. im(complex_of_real(f(x)))) = (λx:real. &0)",
				Funext(),
				Derive(func(b *Argument) {
					x := b.FixAs[Real]("x")
					b.Show(
						"the imaginary part of a real number",
						By(complex_field.PartsOfReal.At(f.Apply(x))))
				}))
			a.Show(
				"both parts are continuous, hence measurable",
				By(
					realPart,
					imaginaryPart,
					continuous,
					real_continuous.ContinuousOnConst.At(zero, carrier),
					complex_measure_integral.ComplexContinuousMeasurable.At(
						a.TermAs[Fun[Real, Complex]]("λx:real. complex_of_real(f(x))"))))
		})

		dominated := ctx.Lemma(Statement{
			Binders:    "∀τ x:real. ∀c s:complex.",
			Hypotheses: []string{"|s - c| ≤ &1"},
			Conclusion: "|«kernel»(τ, s, x)| + |«moment»(τ, s, x)| ≤ " +
				"exp(-π * (τ * x) ^ 2 + &2 * π * (|c| + &2) * x) + " +
				"exp(-π * (τ * x) ^ 2 + &2 * π * -(|c| + &2) * x)",
		}, func(a *Argument, τ, x *Expr[Real], c, s *Expr[Complex], near Fact) {
			gaussian := a.TermAs[Real]("exp(-π * (τ * x) ^ 2)")
			weight := a.TermAs[Real]("&2 * π * x")
			wave := a.TermAs[Complex]("exp(complex_of_real(&2 * π * x) * s)")
			gaussianPositive := a.Have(
				"the Gaussian factor is positive",
				"&0 < exp(-π * (τ * x) ^ 2)",
				ByArith(real_exp_log.ExpPositive.At(a.TermAs[Real]("-π * (τ * x) ^ 2"))))
			exponentPart := a.Have(
				"the real part of the exponent",
				"re(complex_of_real(&2 * π * x) * s) = &2 * π * x * re(s)",
				ByArith(
					complex_field.PartsMul.At(a.TermAs[Complex]("complex_of_real(&2 * π * x)"), s),
					complex_field.PartsOfReal.At(weight)))
			kernelSize := a.Have(
				"the modulus of the kernel",
				"|«kernel»(τ, s, x)| = exp(-π * (τ * x) ^ 2) * exp(&2 * π * x * re(s))",
				ByArith(
					gaussianPositive,
					exponentPart,
					complex_abs.AbsMul.At(a.TermAs[Complex]("complex_of_real(exp(-π * (τ * x) ^ 2))"), wave),
					complex_abs.AbsOfNonnegReal.At(gaussian),
					complex_power_series.AbsExp.At(a.TermAs[Complex]("complex_of_real(&2 * π * x) * s"))))
			momentSize := a.Have(
				"the modulus of the moment",
				"|«moment»(τ, s, x)| = |&2 * π * x| * (exp(-π * (τ * x) ^ 2) * exp(&2 * π * x * re(s)))",
				ByArith(
					gaussianPositive,
					exponentPart,
					complex_abs.AbsMul.At(
						a.TermAs[Complex]("complex_of_real(exp(-π * (τ * x) ^ 2))"),
						a.TermAs[Complex]("complex_of_real(&2 * π * x) * exp(complex_of_real(&2 * π * x) * s)")),
					complex_abs.AbsMul.At(a.TermAs[Complex]("complex_of_real(&2 * π * x)"), wave),
					complex_abs.AbsOfNonnegReal.At(gaussian),
					complex_abs.AbsOfReal.At(weight),
					complex_power_series.AbsExp.At(a.TermAs[Complex]("complex_of_real(&2 * π * x) * s"))))
			realBound := a.Have(
				"the real part of s stays within |c| + 1",
				"|re(s)| ≤ |c| + &1",
				ByArith(
					near,
					complex_abs.ReLessEqAbs.At(s),
					complex_abs.AbsTriangle.At(c, a.TermAs[Complex]("s - c"))))
			drift := a.Have(
				"so x·re(s) is at most |x|(|c| + 1)",
				"x * re(s) ≤ |x| * (|c| + &1)",
				ByArith(
					realBound,
					real_sgn_abs.AbsMul.At(x, a.TermAs[Real]("re(s)")),
					real_sgn_abs.AbsDominates.At(a.TermAs[Real]("x * re(s)")),
					real_sgn_abs.AbsNonneg.At(x)))
			linear := a.Have(
				"one plus the weight is below its exponential",
				"&1 + |&2 * π * x| ≤ exp(|&2 * π * x|)",
				ByArith(
					real_sgn_abs.AbsNonneg.At(weight),
					real_exp_log.ExpLowerBound.At(a.TermAs[Real]("|&2 * π * x|"))))
			weightSize := a.Have(
				"the weight's modulus",
				"|&2 * π * x| = &2 * π * |x|",
				ByArith(
					real_trigonometry.PiBounds,
					real_sgn_abs.AbsMul.At(a.TermAs[Real]("&2 * π"), x),
					real_sgn_abs.AbsFixedIffNonneg.At(a.TermAs[Real]("&2 * π"))))
			growth := a.Have(
				"the weighted exponential grows at most like e^{2π(|c| + 2)|x|}",
				"(&1 + |&2 * π * x|) * exp(&2 * π * x * re(s)) ≤ exp(&2 * π * (|c| + &2) * |x|)",
				ByArith(
					drift,
					linear,
					weightSize,
					real_trigonometry.PiBounds,
					real_exp_log.ExpPositive.At(a.TermAs[Real]("&2 * π * x * re(s)")),
					real_exp_log.ExpAdd.At(a.TermAs[Real]("|&2 * π * x|"), a.TermAs[Real]("&2 * π * x * re(s)")),
					real_exp_log.ExpLessIff.At(
						a.TermAs[Real]("&2 * π * (|c| + &2) * |x|"),
						a.TermAs[Real]("|&2 * π * x| + &2 * π * x * re(s)"))))
			rise := a.TermAs[Real]("&2 * π * (|c| + &2) * x")
			fall := a.TermAs[Real]("&2 * π * -(|c| + &2) * x")
			symmetric := a.Have(
				"e^{c|x|} is below e^{cx} + e^{−cx}",
				"exp(&2 * π * (|c| + &2) * |x|) ≤ exp(&2 * π * (|c| + &2) * x) + exp(&2 * π * -(|c| + &2) * x)",
				Derive(func(b *Argument) {
					b.Cases(b.Term("&0 ≤ x"))
					b.When(
						"for x ≥ 0 the first exponential is e^{c|x|}",
						func(d *Argument, nonnegative Fact) {
							d.Show(
								"and the second is positive",
								ByArith(nonnegative, real_sgn_abs.AbsFixedIffNonneg.At(x), real_exp_log.ExpPositive.At(fall)))
						})
					b.Otherwise(
						"for x < 0 the second one is",
						func(d *Argument, negative Fact) {
							d.Show(
								"and the first is positive",
								ByArith(negative, real_sgn_abs.AbsNegatedIffNonpos.At(x), real_exp_log.ExpPositive.At(rise)))
						})
				}))
			a.Show(
				"collect the Gaussian factor into each exponential",
				ByArith(
					kernelSize,
					momentSize,
					gaussianPositive,
					growth,
					symmetric,
					real_exp_log.ExpAdd.At(a.TermAs[Real]("-π * (τ * x) ^ 2"), rise),
					real_exp_log.ExpAdd.At(a.TermAs[Real]("-π * (τ * x) ^ 2"), fall)))
		})

		closedDerivative := ctx.Lemma(Statement{
			Binders:    "∀τ:real. ∀c:complex.",
			Hypotheses: []string{"&0 < τ"},
			Conclusion: "complex_derivative_at(«closed»(τ), " +
				"    c, " +
				"    complex_of_real(&2 * π / τ ^ 2) * c * «closed»(τ, c))",
		}, func(a *Argument, τ *Expr[Real], c *Expr[Complex], positive Fact) {
			identity := a.TermAs[Fun[Complex, Complex]]("λw:complex. w")
			square := a.TermAs[Fun[Complex, Complex]]("λw:complex. w * w")
			exponent := a.TermAs[Fun[Complex, Complex]]("λw:complex. complex_of_real(π / τ ^ 2) * (w * w)")
			wave := a.TermAs[Fun[Complex, Complex]]("λw:complex. exp(complex_of_real(π / τ ^ 2) * (w * w))")
			one := a.TermAs[Complex]("complex_of_real(&1)")
			squareSlope := a.TermAs[Complex]("complex_of_real(&1) * c + c * complex_of_real(&1)")
			exponentSlope := a.TermAs[Complex](
				"complex_of_real(π / τ ^ 2) * (complex_of_real(&1) * c + c * complex_of_real(&1))")
			waveSlope := a.TermAs[Complex](
				"exp(complex_of_real(π / τ ^ 2) * (c * c)) * " +
					"(complex_of_real(π / τ ^ 2) * (complex_of_real(&1) * c + c * complex_of_real(&1)))")
			raw := a.Have(
				"the chain rule",
				"complex_derivative_at(«closed»(τ), "+
					"    c, "+
					"    complex_of_real(&1 / τ) * "+
					"    (exp(complex_of_real(π / τ ^ 2) * (c * c)) * "+
					"        (complex_of_real(π / τ ^ 2) * (complex_of_real(&1) * c + c * complex_of_real(&1)))))",
				By(
					complex_derivative.DerivativeId.At(c),
					complex_derivative.DerivativeMul.At(identity, identity, c, one, one),
					complex_derivative.DerivativeScale.At(
						square, c, squareSlope, a.TermAs[Complex]("complex_of_real(π / τ ^ 2)")),
					complex_power_series.ExpChainDerivative.At(exponent, c, exponentSlope),
					complex_derivative.DerivativeScale.At(
						wave, c, waveSlope, a.TermAs[Complex]("complex_of_real(&1 / τ)"))))
			coefficient := a.Have(
				"the real coefficients multiply out",
				"complex_of_real(π / τ ^ 2) * complex_of_real(&2) = complex_of_real(&2 * π / τ ^ 2)",
				ByArith(positive, complex_field.OfRealMul.At(a.TermAs[Real]("π / τ ^ 2"), a.TermAs[Real]("&2"))))
			a.Show(
				"rearrange the slope",
				By(
					raw,
					a.Have(
						"the slope is 2πc/τ² times the closed form",
						"complex_of_real(&1 / τ) * "+
							"(exp(complex_of_real(π / τ ^ 2) * (c * c)) * "+
							"    (complex_of_real(π / τ ^ 2) * (complex_of_real(&1) * c + c * complex_of_real(&1)))) = "+
							"complex_of_real(&2 * π / τ ^ 2) * c * «closed»(τ, c)",
						ByArith(Scaled(a.TermAs[Complex]("c * «closed»(τ, c)"), coefficient)))))
		})

		return ctx.Theorem(headline, func(a *Argument, t *Expr[Real], z *Expr[Complex], positive Fact) {
			carrier := a.TermAs[Set[Real]]("𝕌")
			lebesgue := a.TermAs[Set[Set[Real]]]("«lebesgueSets»")
			μ := a.TermAs[Fun[Set[Real], extended_nonneg_real.ExtendedNonnegReal]]("lebesgue_outer_measure")
			empty := a.TermAs[Set[Real]]("∅")
			origin := a.TermAs[Complex]("complex_of_real(&0)")
			radius := a.TermAs[Real]("|z| + &1")
			disc := a.TermAs[Set[Complex]]("{w:complex | |w - complex_of_real(&0)| < |z| + &1}")
			kernels := a.TermAs[Fun2[Complex, Real, Complex]]("«kernel»(t)")
			moments := a.TermAs[Fun2[Complex, Real, Complex]]("«moment»(t)")
			transform := a.TermAs[Fun[Complex, Complex]](
				"λw:complex. complex_measure_integral(𝕌, «lebesgueSets», lebesgue_outer_measure, «kernel»(t, w))")
			closed := a.TermAs[Fun[Complex, Complex]]("«closed»(t)")
			difference := a.TermAs[Fun[Complex, Complex]](
				"λw:complex. " +
					"    complex_measure_integral(𝕌, «lebesgueSets», lebesgue_outer_measure, «kernel»(t, w)) - " +
					"    «closed»(t, w)")
			zero := a.TermAs[Real]("&0")
			gaussianFactor := a.TermAs[Fun[Real, Real]]("λx:real. exp(-π * (t * x) ^ 2)")
			weightFactor := a.TermAs[Fun[Real, Real]]("λx:real. &2 * π * x")

			gaussianContinuous := GaussianContinuous.At(t)
			weightContinuous := a.Have(
				"the weight 2πx is continuous",
				"real_continuous_on(𝕌, λx:real. &2 * π * x)",
				By(
					real_continuous.ContinuousOnConst.At(a.TermAs[Real]("&2 * π"), carrier),
					real_continuous.ContinuousOnId.At(carrier),
					real_continuous.ContinuousOnMul.At(
						a.TermAs[Fun[Real, Real]]("λx:real. &2 * π"),
						a.TermAs[Fun[Real, Real]]("λx:real. x"),
						carrier)))
			measurable := a.Have(
				"the kernel and its moment are measurable at every parameter",
				Statement{
					Binders: "∀w:complex.",
					Hypotheses: []string{
						"w ∈ «disc»",
					},
					Conclusion: "complex_measurable(𝕌, «lebesgueSets», «kernel»(t, w)) ∧ " +
						"complex_measurable(𝕌, «lebesgueSets», «moment»(t, w))",
				},
				Derive(func(b *Argument) {
					w := b.FixAs[Complex]("w")
					b.Assume()
					gaussianPart := b.TermAs[Fun[Real, Complex]]("λx:real. complex_of_real(exp(-π * (t * x) ^ 2))")
					weightPart := b.TermAs[Fun[Real, Complex]]("λx:real. complex_of_real(&2 * π * x)")
					wave := b.TermAs[Fun[Real, Complex]]("λx:real. exp(complex_of_real(&2 * π * x) * w)")
					weightedWave := b.TermAs[Fun[Real, Complex]](
						"λx:real. complex_of_real(&2 * π * x) * exp(complex_of_real(&2 * π * x) * w)")
					b.Show(
						"products of measurable factors",
						By(
							lebesgue_measure.LebesgueSigmaAlgebra,
							gaussianContinuous,
							weightContinuous,
							At(measurableReal, gaussianFactor),
							At(measurableReal, weightFactor),
							At(measurableWave, b.TermAs[Real]("&2 * π"), w),
							complex_measure_integral.ComplexMeasurableMul.At(carrier, lebesgue, gaussianPart, wave),
							complex_measure_integral.ComplexMeasurableMul.At(carrier, lebesgue, weightPart, wave),
							complex_measure_integral.ComplexMeasurableMul.At(carrier, lebesgue, gaussianPart, weightedWave)))
				}))
			differentiable := a.Have(
				"at each x the moment is the derivative of the kernel in the parameter",
				Statement{
					Binders: "∀x:real. ∀w:complex.",
					Hypotheses: []string{
						"x ∈ 𝕌 ∖ ∅",
						"w ∈ «disc»",
					},
					Conclusion: "complex_derivative_at(λs:complex. «kernel»(t, s, x), w, «moment»(t, w, x))",
				},
				Derive(func(b *Argument) {
					b.FixAs[Real]("x")
					w := b.FixAs[Complex]("w")
					b.Assume()
					weight := b.TermAs[Complex]("complex_of_real(&2 * π * x)")
					b.Show(
						"a constant times the exponential of a multiple",
						By(
							complex_power_series.ExpScaledDerivative.At(weight, w),
							complex_derivative.DerivativeScale.At(
								b.TermAs[Fun[Complex, Complex]]("λs:complex. exp(complex_of_real(&2 * π * x) * s)"),
								w,
								b.TermAs[Complex]("complex_of_real(&2 * π * x) * exp(complex_of_real(&2 * π * x) * w)"),
								b.TermAs[Complex]("complex_of_real(exp(-π * (t * x) ^ 2))"))))
				}))
			majorant := a.Have(
				"near each parameter both are dominated by an integrable function",
				Statement{
					Binders: "∀w:complex.",
					Hypotheses: []string{
						"w ∈ «disc»",
					},
					Conclusion: "∃r:real. ∃g:(real → real). " +
						"    &0 < r ∧ " +
						"    real_integrable(𝕌, «lebesgueSets», lebesgue_outer_measure, g) ∧ " +
						"    (∀s:complex. ∀x:real. " +
						"        |s - w| ≤ r ∧ x ∈ 𝕌 ∖ ∅ ⇒ |«kernel»(t, s, x)| + |«moment»(t, s, x)| ≤ g(x))",
				},
				Derive(func(b *Argument) {
					w := b.FixAs[Complex]("w")
					b.Assume()
					b.Take(b.TermAs[Real]("&1"))
					b.Take(b.TermAs[Fun[Real, Real]](
						"λx:real. " +
							"    exp(-π * (t * x) ^ 2 + &2 * π * (|w| + &2) * x) + " +
							"    exp(-π * (t * x) ^ 2 + &2 * π * -(|w| + &2) * x)"))
					rise := b.TermAs[Fun[Real, Real]]("λx:real. exp(-π * (t * x) ^ 2 + &2 * π * (|w| + &2) * x)")
					fall := b.TermAs[Fun[Real, Real]]("λx:real. exp(-π * (t * x) ^ 2 + &2 * π * -(|w| + &2) * x)")
					riseIntegrable := b.Have(
						"the rising Gaussian is integrable",
						"real_integrable(𝕌, "+
							"    «lebesgueSets», "+
							"    lebesgue_outer_measure, "+
							"    λx:real. exp(-π * (t * x) ^ 2 + &2 * π * (|w| + &2) * x))",
						By(
							positive,
							GaussianExponentialIntegral.At(t, b.TermAs[Real]("|w| + &2")),
							lebesgue_integral.LebesgueIntegrableIff.At(rise)))
					fallIntegrable := b.Have(
						"the falling Gaussian is integrable",
						"real_integrable(𝕌, "+
							"    «lebesgueSets», "+
							"    lebesgue_outer_measure, "+
							"    λx:real. exp(-π * (t * x) ^ 2 + &2 * π * -(|w| + &2) * x))",
						By(
							positive,
							GaussianExponentialIntegral.At(t, b.TermAs[Real]("-(|w| + &2)")),
							lebesgue_integral.LebesgueIntegrableIff.At(fall)))
					bounded := b.Have(
						"the bound holds within distance one",
						Statement{
							Binders: "∀s:complex. ∀x:real.",
							Hypotheses: []string{
								"|s - w| ≤ &1",
								"x ∈ 𝕌 ∖ ∅",
							},
							Conclusion: "|«kernel»(t, s, x)| + |«moment»(t, s, x)| ≤ " +
								"exp(-π * (t * x) ^ 2 + &2 * π * (|w| + &2) * x) + " +
								"exp(-π * (t * x) ^ 2 + &2 * π * -(|w| + &2) * x)",
						},
						Derive(func(c *Argument) {
							s := c.FixAs[Complex]("s")
							x := c.FixAs[Real]("x")
							within := c.Assume()
							c.Show(
								"the domination estimate",
								By(within, At(dominated, t, x, w, s)))
						}))
					b.Show(
						"radius one and the two Gaussians",
						By(
							riseIntegrable,
							fallIntegrable,
							bounded,
							lebesgue_measure.LebesgueMeasureOn,
							measure_integral.IntegrableAdd.At(carrier, lebesgue, μ, rise, fall)))
				}))
			nullSet := a.Have(
				"the empty set is a null set",
				"∅ ∈ «lebesgueSets» ∧ lebesgue_outer_measure(∅) = &0",
				By(
					lebesgue_measure.LebesgueSigmaAlgebra,
					lebesgue_measure.OuterMeasureEmpty,
					sigma_algebra.SigmaFiniteOperations.At(carrier, lebesgue)))
			differentiation := a.Have(
				"differentiate under the integral sign on the disc of radius |z| + 1",
				"holomorphic_on(«disc», "+
					"    λw:complex. "+
					"        complex_measure_integral(𝕌, «lebesgueSets», lebesgue_outer_measure, «kernel»(t, w))) ∧ "+
					"(∀s:complex. "+
					"    s ∈ «disc» ⇒ "+
					"    complex_integrable(𝕌, «lebesgueSets», lebesgue_outer_measure, «kernel»(t, s)) ∧ "+
					"    complex_integrable(𝕌, «lebesgueSets», lebesgue_outer_measure, «moment»(t, s)) ∧ "+
					"    complex_derivative_at(λw:complex. "+
					"            complex_measure_integral(𝕌, "+
					"                «lebesgueSets», "+
					"                lebesgue_outer_measure, "+
					"                «kernel»(t, w)), "+
					"        s, "+
					"        complex_measure_integral(𝕌, «lebesgueSets», lebesgue_outer_measure, «moment»(t, s))))",
				By(
					lebesgue_measure.LebesgueMeasureOn,
					complex_topology.DiscOpen.At(origin, radius),
					nullSet,
					measurable,
					differentiable,
					majorant,
					holomorphic_integral.HolomorphicIntegral.At(carrier, lebesgue, μ, disc, kernels, moments, empty)))
			onLine := a.Have(
				"at real parameters the transform is the real Gaussian integral",
				"∀c:real. "+
					"    complex_measure_integral(𝕌, "+
					"        «lebesgueSets», "+
					"        lebesgue_outer_measure, "+
					"        «kernel»(t, complex_of_real(c))) = "+
					"    «closed»(t, complex_of_real(c))",
				Derive(func(b *Argument) {
					c := b.FixAs[Real]("c")
					realKernel0 := b.TermAs[Fun[Real, Real]]("λx:real. exp(-π * (t * x) ^ 2 + &2 * π * c * x)")
					value := b.TermAs[Real]("exp(π * (c / t) ^ 2) / t")
					realKernel := b.Have(
						"the kernel at a real parameter is real",
						"«kernel»(t, complex_of_real(c)) = "+
							"(λx:real. complex_of_real(exp(-π * (t * x) ^ 2 + &2 * π * c * x)))",
						Funext(),
						Derive(func(d *Argument) {
							d.FixAs[Real]("x")
							d.Show(
								"the exponentials of real numbers multiply",
								ByArith(
									complex_field.OfRealMul.At(d.TermAs[Real]("&2 * π * x"), c),
									complex_exp.ExpOfReal.At(d.TermAs[Real]("&2 * π * x * c")),
									complex_field.OfRealMul.At(
										d.TermAs[Real]("exp(-π * (t * x) ^ 2)"),
										d.TermAs[Real]("exp(&2 * π * x * c)")),
									real_exp_log.ExpAdd.At(d.TermAs[Real]("-π * (t * x) ^ 2"), d.TermAs[Real]("&2 * π * x * c"))))
						}))
					realValue := b.Have(
						"the closed form at a real parameter is real",
						"«closed»(t, complex_of_real(c)) = complex_of_real(exp(π * (c / t) ^ 2) / t)",
						ByArith(
							positive,
							complex_field.OfRealMul.At(c, c),
							complex_field.OfRealMul.At(b.TermAs[Real]("π / t ^ 2"), b.TermAs[Real]("c * c")),
							complex_exp.ExpOfReal.At(b.TermAs[Real]("π / t ^ 2 * (c * c)")),
							complex_field.OfRealMul.At(b.TermAs[Real]("&1 / t"), b.TermAs[Real]("exp(π / t ^ 2 * (c * c))"))))
					b.Show(
						"embed the real integral",
						By(
							realKernel,
							realValue,
							positive,
							lebesgue_measure.LebesgueSigmaAlgebra,
							GaussianExponentialIntegral.At(t, c),
							lebesgue_integral.LebesgueHasIntegralIff.At(realKernel0, value),
							complex_measure_integral.ComplexRealEmbedding.At(carrier, lebesgue, μ, realKernel0)))
				}))
			agree := a.Have(
				"on the disc the transform is the closed form",
				Statement{
					Binders: "∀w:complex.",
					Hypotheses: []string{
						"w ∈ «disc»",
					},
					Conclusion: "complex_measure_integral(𝕌, " +
						"    «lebesgueSets», " +
						"    lebesgue_outer_measure, " +
						"    «kernel»(t, w)) = " +
						"«closed»(t, w)",
				},
				Derive(func(b *Argument) {
					w := b.FixAs[Complex]("w")
					inside := b.Assume()
					closedHolomorphic := b.Have(
						"the closed form is holomorphic on the disc",
						"holomorphic_on(«disc», «closed»(t))",
						By(At(closedDerivative, t), positive, complex_derivative.HolomorphicOnDef.At(disc, closed)))
					differenceHolomorphic := b.Have(
						"so is the difference",
						"holomorphic_on(«disc», "+
							"    λw:complex. "+
							"        complex_measure_integral(𝕌, «lebesgueSets», lebesgue_outer_measure, «kernel»(t, w)) - "+
							"        «closed»(t, w))",
						By(
							differentiation,
							closedHolomorphic,
							complex_derivative.HolomorphicOnSub.At(disc, transform, closed)))
					accumulate := b.Have(
						"the difference vanishes at real points arbitrarily close to 0",
						Statement{
							Binders: "∀δ:real.",
							Hypotheses: []string{
								"&0 < δ",
							},
							Conclusion: "∃v:complex. " +
								"    &0 < |v - complex_of_real(&0)| ∧ " +
								"    |v - complex_of_real(&0)| < δ ∧ " +
								"    complex_measure_integral(𝕌, «lebesgueSets», lebesgue_outer_measure, «kernel»(t, v)) - " +
								"    «closed»(t, v) = " +
								"    complex_of_real(&0)",
						},
						Derive(func(d *Argument) {
							d.FixAs[Real]("δ")
							small := d.Assume()
							d.Take(d.TermAs[Complex]("complex_of_real(δ / &2)"))
							d.Show(
								"the point δ/2",
								ByArith(
									small,
									onLine.At(d.TermAs[Real]("δ / &2")),
									complex_abs.AbsOfRealSub.At(d.TermAs[Real]("δ / &2"), zero)))
						}))
					centred := b.Have(
						"the disc is centred at the accumulation point 0",
						"|complex_of_real(&0) - complex_of_real(&0)| < |z| + &1",
						ByArith(complex_abs.AbsNonneg.At(z)))
					vanishes := b.Have(
						"by the identity theorem the difference vanishes at w",
						"complex_measure_integral(𝕌, «lebesgueSets», lebesgue_outer_measure, «kernel»(t, w)) - "+
							"«closed»(t, w) = "+
							"complex_of_real(&0)",
						By(
							differenceHolomorphic,
							centred,
							accumulate,
							inside,
							cauchy_integral.IdentityTheorem.At(difference, origin, origin, radius, w)))
					b.Show(
						"so the two agree at w",
						ByArith(vanishes))
				}))
			centre := a.Have(
				"z lies in the disc",
				"z ∈ «disc»",
				ByArith())
			atZ := a.Have(
				"integrability and the derivative at z",
				"complex_integrable(𝕌, «lebesgueSets», lebesgue_outer_measure, «kernel»(t, z)) ∧ "+
					"complex_integrable(𝕌, «lebesgueSets», lebesgue_outer_measure, «moment»(t, z)) ∧ "+
					"complex_derivative_at(λw:complex. "+
					"        complex_measure_integral(𝕌, «lebesgueSets», lebesgue_outer_measure, «kernel»(t, w)), "+
					"    z, "+
					"    complex_measure_integral(𝕌, «lebesgueSets», lebesgue_outer_measure, «moment»(t, z)))",
				By(centre, differentiation))
			nearby := a.Have(
				"within distance one of z the transform is the closed form",
				Statement{
					Binders: "∀w:complex.",
					Hypotheses: []string{
						"|w - z| < &1",
					},
					Conclusion: "complex_measure_integral(𝕌, " +
						"    «lebesgueSets», " +
						"    lebesgue_outer_measure, " +
						"    «kernel»(t, w)) = " +
						"«closed»(t, w)",
				},
				Derive(func(b *Argument) {
					w := b.FixAs[Complex]("w")
					close := b.Assume()
					inside := b.Have(
						"such w lie in the disc",
						"w ∈ «disc»",
						ByArith(close, complex_abs.AbsSubTriangle.At(w, z, origin)))
					b.Show(
						"where the two agree",
						By(inside, agree.At(w)))
				}))
			slope := a.TermAs[Complex]("complex_of_real(&2 * π / t ^ 2) * z * «closed»(t, z)")
			matched := a.Have(
				"so the transform has the closed form's derivative at z",
				"complex_derivative_at(λw:complex. "+
					"        complex_measure_integral(𝕌, «lebesgueSets», lebesgue_outer_measure, «kernel»(t, w)), "+
					"    z, "+
					"    complex_of_real(&2 * π / t ^ 2) * z * «closed»(t, z))",
				By(
					nearby,
					positive,
					At(closedDerivative, t, z),
					complex_derivative.DerivativeLocal.At(transform, closed, z, slope, a.TermAs[Real]("&1"))))
			momentValue := a.Have(
				"the moment integrates to that derivative",
				"complex_measure_integral(𝕌, «lebesgueSets», lebesgue_outer_measure, «moment»(t, z)) = "+
					"complex_of_real(&2 * π / t ^ 2) * z * «closed»(t, z)",
				By(
					atZ,
					matched,
					complex_derivative.DerivativeUnique.At(
						transform,
						z,
						a.TermAs[Complex](
							"complex_measure_integral(𝕌, «lebesgueSets», lebesgue_outer_measure, «moment»(t, z))"),
						slope)))
			a.Show(
				"the transform and the moment's integral at z",
				By(atZ, momentValue, centre, agree.At(z)))
		})
	}),
})}

// GaussianFourierLine — the Fourier transform, in the 2π convention, of the
// Gaussian of width 1/t and of its multiple by tx: at frequency y the first
// is e^{−π(y/t)²}/t and the second −i(y/t) times it. Both are the transform
// of GaussianLaplaceTransform at the imaginary parameter −iy, the second
// through the moment, which is the derivative in the parameter.
var GaussianFourierLine = gaussianFourierLineThm{family.Add(registry.ProofEntry{
	Name: "GaussianFourierLine",
	Key:  "prop_de4902d688cdc9e2",
	Build: family.Theorem(Statement{
		Binders:    "∀t y:real. ∀b:bool.",
		Hypotheses: []string{"&0 < t"},
		Conclusion: "complex_integrable(𝕌, «lebesgueSets», lebesgue_outer_measure, «integrand») ∧ " +
			"complex_measure_integral(𝕌, «lebesgueSets», lebesgue_outer_measure, «integrand») = " +
			"COND(b, -complex_i * complex_of_real(y / t), &1) * complex_of_real(exp(-π * (y / t) ^ 2) / t)",
		Abbrev: Abbrev{
			{Name: "integrand", Text: "λx:real. " +
				"    complex_of_real(COND(b, t * x, &1) * exp(-π * (t * x) ^ 2)) * " +
				"    exp(-complex_i * complex_of_real(&2 * π * y * x))"},
		},
	}, func(a *Argument, t, y *Expr[Real], b *Expr[Bool], positive Fact) {
		carrier := a.TermAs[Set[Real]]("𝕌")
		lebesgue := a.TermAs[Set[Set[Real]]]("«lebesgueSets»")
		μ := a.TermAs[Fun[Set[Real], extended_nonneg_real.ExtendedNonnegReal]]("lebesgue_outer_measure")
		frequency := a.TermAs[Complex]("-complex_i * complex_of_real(y)")
		transform := a.Conjuncts(
			GroupPremises(positive, GaussianLaplaceTransform.At(t, frequency)),
			"at the parameter −iy the kernel is integrable",
			"with the closed form as its integral",
			"its moment is integrable",
			"with the derivative of the closed form as its integral")
		square := a.Have(
			"the parameter −iy squares to −y²",
			"(-complex_i * complex_of_real(y)) * (-complex_i * complex_of_real(y)) = -complex_of_real(y * y)",
			ByArith(complex_field.ISquared, complex_field.OfRealMul.At(y, y)))
		decay := a.Have(
			"so the closed form is the real Gaussian e^{−π(y/t)²}/t",
			"complex_of_real(&1 / t) * "+
				"exp(complex_of_real(π / t ^ 2) * "+
				"    ((-complex_i * complex_of_real(y)) * (-complex_i * complex_of_real(y)))) = "+
				"complex_of_real(exp(-π * (y / t) ^ 2) / t)",
			ByArith(
				positive,
				square,
				complex_field.OfRealMul.At(a.TermAs[Real]("π / t ^ 2"), a.TermAs[Real]("y * y")),
				complex_field.OfRealNeg.At(a.TermAs[Real]("π / t ^ 2 * (y * y)")),
				complex_exp.ExpOfReal.At(a.TermAs[Real]("-(π / t ^ 2 * (y * y))")),
				complex_field.OfRealMul.At(
					a.TermAs[Real]("&1 / t"), a.TermAs[Real]("exp(-(π / t ^ 2 * (y * y)))"))))
		wave := a.Have(
			"the wave at −iy is the Fourier character",
			"∀x:real. "+
				"    exp(complex_of_real(&2 * π * x) * (-complex_i * complex_of_real(y))) = "+
				"    exp(-complex_i * complex_of_real(&2 * π * y * x))",
			Derive(func(d *Argument) {
				d.FixAs[Real]("x")
				d.Show(
					"the exponents agree",
					ByArith(Scaled(
						d.TermAs[Complex]("-complex_i"), complex_field.OfRealMul.At(d.TermAs[Real]("&2 * π * x"), y))))
			}))
		plain := a.Have(
			"the transform of the Gaussian",
			"complex_integrable(𝕌, "+
				"    «lebesgueSets», "+
				"    lebesgue_outer_measure, "+
				"    λx:real. "+
				"        complex_of_real(&1 * exp(-π * (t * x) ^ 2)) * "+
				"        exp(-complex_i * complex_of_real(&2 * π * y * x))) ∧ "+
				"complex_measure_integral(𝕌, "+
				"    «lebesgueSets», "+
				"    lebesgue_outer_measure, "+
				"    λx:real. "+
				"        complex_of_real(&1 * exp(-π * (t * x) ^ 2)) * "+
				"        exp(-complex_i * complex_of_real(&2 * π * y * x))) = "+
				"&1 * complex_of_real(exp(-π * (y / t) ^ 2) / t)",
			By(
				a.Have(
					"one is the unit",
					"&1 * complex_of_real(exp(-π * (y / t) ^ 2) / t) = complex_of_real(exp(-π * (y / t) ^ 2) / t)",
					ByArith()),
				transform[0],
				transform[1],
				decay,
				a.Have(
					"the integrand is the kernel at −iy",
					"(λx:real. "+
						"    complex_of_real(&1 * exp(-π * (t * x) ^ 2)) * "+
						"    exp(-complex_i * complex_of_real(&2 * π * y * x))) = "+
						"(λx:real. "+
						"    complex_of_real(exp(-π * (t * x) ^ 2)) * "+
						"    exp(complex_of_real(&2 * π * x) * (-complex_i * complex_of_real(y))))",
					Funext(),
					Derive(func(d *Argument) {
						x := d.FixAs[Real]("x")
						d.Show(
							"the Gaussian factor and the wave",
							ByArith(wave.At(x)))
					}))))
		linear := a.Have(
			"the transform of tx times the Gaussian",
			"complex_integrable(𝕌, "+
				"    «lebesgueSets», "+
				"    lebesgue_outer_measure, "+
				"    λx:real. "+
				"        complex_of_real(t * x * exp(-π * (t * x) ^ 2)) * "+
				"        exp(-complex_i * complex_of_real(&2 * π * y * x))) ∧ "+
				"complex_measure_integral(𝕌, "+
				"    «lebesgueSets», "+
				"    lebesgue_outer_measure, "+
				"    λx:real. "+
				"        complex_of_real(t * x * exp(-π * (t * x) ^ 2)) * "+
				"        exp(-complex_i * complex_of_real(&2 * π * y * x))) = "+
				"-complex_i * complex_of_real(y / t) * complex_of_real(exp(-π * (y / t) ^ 2) / t)",
			Derive(func(d *Argument) {
				moment := d.TermAs[Fun[Real, Complex]](
					"λx:real. " +
						"    complex_of_real(exp(-π * (t * x) ^ 2)) * " +
						"    (complex_of_real(&2 * π * x) * " +
						"        exp(complex_of_real(&2 * π * x) * (-complex_i * complex_of_real(y))))")
				scale := d.TermAs[Complex]("complex_of_real(t / (&2 * π))")
				rescaled := d.Have(
					"the integrand is t/(2π) times the moment at −iy",
					"(λx:real. "+
						"    complex_of_real(t * x * exp(-π * (t * x) ^ 2)) * "+
						"    exp(-complex_i * complex_of_real(&2 * π * y * x))) = "+
						"(λx:real. "+
						"    complex_of_real(t / (&2 * π)) * "+
						"    (complex_of_real(exp(-π * (t * x) ^ 2)) * "+
						"        (complex_of_real(&2 * π * x) * "+
						"            exp(complex_of_real(&2 * π * x) * (-complex_i * complex_of_real(y))))))",
					Funext(),
					Derive(func(e *Argument) {
						x := e.FixAs[Real]("x")
						factors := e.Have(
							"tx is t/(2π) times 2πx",
							"complex_of_real(t * x * exp(-π * (t * x) ^ 2)) = "+
								"complex_of_real(t / (&2 * π)) * "+
								"complex_of_real(exp(-π * (t * x) ^ 2)) * "+
								"complex_of_real(&2 * π * x)",
							ByArith(
								real_trigonometry.PiBounds,
								complex_field.OfRealMul.At(e.TermAs[Real]("t / (&2 * π)"), e.TermAs[Real]("exp(-π * (t * x) ^ 2)")),
								complex_field.OfRealMul.At(
									e.TermAs[Real]("t / (&2 * π) * exp(-π * (t * x) ^ 2)"),
									e.TermAs[Real]("&2 * π * x"))))
						e.Show(
							"the factors regroup",
							ByArith(
								wave.At(x),
								Scaled(e.TermAs[Complex]("exp(-complex_i * complex_of_real(&2 * π * y * x))"), factors)))
					}))
				d.Show(
					"scale the moment's integral",
					By(
						rescaled,
						transform[2],
						transform[3],
						decay,
						lebesgue_measure.LebesgueMeasureOn,
						complex_measure_integral.ComplexIntegralScale.At(carrier, lebesgue, μ, moment, scale),
						d.Have(
							"t/(2π) times 2π/t² times −iy is −i(y/t)",
							"complex_of_real(t / (&2 * π)) * "+
								"(complex_of_real(&2 * π / t ^ 2) * "+
								"    (-complex_i * complex_of_real(y)) * "+
								"    complex_of_real(exp(-π * (y / t) ^ 2) / t)) = "+
								"-complex_i * complex_of_real(y / t) * complex_of_real(exp(-π * (y / t) ^ 2) / t)",
							ByArith(
								Scaled(
									d.TermAs[Complex]("-complex_i * complex_of_real(exp(-π * (y / t) ^ 2) / t)"),
									d.Have(
										"the real coefficients multiply to y/t",
										"complex_of_real(t / (&2 * π)) * complex_of_real(&2 * π / t ^ 2) * complex_of_real(y) = "+
											"complex_of_real(y / t)",
										ByArith(
											positive,
											real_trigonometry.PiBounds,
											complex_field.OfRealMul.At(d.TermAs[Real]("t / (&2 * π)"), d.TermAs[Real]("&2 * π / t ^ 2")),
											complex_field.OfRealMul.At(d.TermAs[Real]("t / (&2 * π) * (&2 * π / t ^ 2)"), y))))))))
			}))
		a.Cases(b)
		a.When(
			"with the linear factor",
			func(d *Argument, linearCase Fact) {
				d.Show(
					"the moment's transform",
					By(linearCase, linear))
			})
		a.Otherwise(
			"without it",
			func(d *Argument, plainCase Fact) {
				d.Show(
					"the kernel's transform",
					By(plainCase, plain))
			})
	}),
})}

// GaussianFourierWindows — the window integrals over [−n, n] of the Gaussian
// of width 1/t and of its multiple by tx, against the character e^{−2πiyx},
// converge to their Fourier transforms (GaussianFourierLine): the integrand
// is integrable and its real and imaginary parts are continuous
// (GaussianWaveContinuous), so its window integrals converge to its integral
// (WindowIntegralLimit).
var GaussianFourierWindows = gaussianFourierWindowsThm{family.Add(registry.ProofEntry{
	Name: "GaussianFourierWindows",
	Key:  "prop_ead7313036eea799",
	Build: family.Theorem(Statement{
		Binders:    "∀t y:real. ∀b:bool.",
		Hypotheses: []string{"&0 < t"},
		Conclusion: "(λn:num. complex_integral(«integrand», -real_of_num(n), &n)) ⟶ " +
			"COND(b, -complex_i * complex_of_real(y / t), &1) * complex_of_real(exp(-π * (y / t) ^ 2) / t)",
		Abbrev: Abbrev{
			{Name: "integrand", Text: "λx:real. " +
				"    complex_of_real(COND(b, t * x, &1) * exp(-π * (t * x) ^ 2)) * " +
				"    exp(-complex_i * complex_of_real(&2 * π * y * x))"},
		},
	}, func(a *Argument, t, y *Expr[Real], b *Expr[Bool], positive Fact) {
		a.Show(
			"the window integrals converge to the transform",
			By(
				GaussianWaveContinuous.At(t, y, b),
				GaussianFourierLine.At(t, y, b),
				positive,
				path_integral.WindowIntegralLimit.At(a.TermAs[Fun[Real, Complex]]("«integrand»"))))
	}),
})}

// PoissonDualStep — the dual Gaussian on n + 1 coordinates is the one on n
// coordinates times the factor of coordinate n: the product over j < n + 1
// sheds its last factor.
var PoissonDualStep = poissonDualStepThm{family.Add(registry.ProofEntry{
	Name: "PoissonDualStep",
	Key:  "prop_5633950ba7112f01",
	Build: family.Theorem(
		"∀n:num. ∀a u:(num → real). ∀J:set(num). "+
			"    poisson_dual(n + 1, a, J, u) = "+
			"    poisson_dual(n, a, J, u) * "+
			"    (COND(n ∈ J, -complex_i * complex_of_real(u(n) / a(n)), &1) * "+
			"        complex_of_real(exp(-π * (u(n) / a(n)) ^ 2) / a(n)))",
		func(arg *Argument, n *Expr[Nat], a, u *Expr[Fun[Nat, Real]], J *Expr[Set[Nat]]) {
			arg.Show(
				"the last factor of the product",
				Simp(Fwd(PoissonDualDef)),
				By(
					nat_arith.Add1,
					complex_field.ComplexProductBelowClauses.At(
						arg.TermAs[Fun[Nat, Complex]](
							"λj:num. "+
								"    COND(j ∈ J, -complex_i * complex_of_real(u(j) / a(j)), &1) * "+
								"    complex_of_real(exp(-π * (u(j) / a(j)) ^ 2) / a(j))"))))
		}),
})}

// PoissonIntegrandStep — the Gaussian times the phase on n + 1 coordinates
// is the same on the first n coordinates times the one-dimensional factor
// at coordinate n: the product and the sum over j < n + 1 shed their last
// term, the remaining ones read only the coordinates below n, and the
// exponential of the sum splits (ExpAdd).
var PoissonIntegrandStep = poissonIntegrandStepThm{family.Add(registry.ProofEntry{
	Name: "PoissonIntegrandStep",
	Key:  "prop_f1053e44897dda26",
	Build: family.Theorem(Statement{
		Binders:    "∀n:num. ∀a u:(num → real). ∀J:set(num). ∀x:(num → real).",
		Conclusion: "«wave»(n + 1, x) = «wave»(n, λi:num. COND(i < n, x(i), &0)) * «factor»(x(n))",
		Abbrev: Abbrev{
			{Name: "wave", Text: "λm:num. λy:(num → real). " +
				"    poisson_gaussian(m, a, J, y) * poisson_phase(m, y, λj:num. -u(j))"},
			{Name: "factor", Text: "λt:real. " +
				"    complex_of_real(COND(n ∈ J, a(n) * t, &1) * exp(-π * (a(n) * t) ^ 2)) * " +
				"    exp(-complex_i * complex_of_real(&2 * π * u(n) * t))"},
		},
	}, func(
		arg *Argument,
		n *Expr[Nat],
		a, u *Expr[Fun[Nat, Real]],
		J *Expr[Set[Nat]],
		x *Expr[Fun[Nat, Real]],
	) {
		height := arg.TermAs[Fun[Nat, Real]](
			"λj:num. COND(j ∈ J, a(j) * x(j), &1) * exp(-π * (a(j) * x(j)) ^ 2)")
		restricted := arg.TermAs[Fun[Nat, Real]](
			"λj:num. " +
				"    COND(j ∈ J, a(j) * COND(j < n, x(j), &0), &1) * exp(-π * (a(j) * COND(j < n, x(j), &0)) ^ 2)")
		phase := arg.TermAs[Fun[Nat, Real]]("λj:num. x(j) * -u(j)")
		restrictedPhase := arg.TermAs[Fun[Nat, Real]]("λj:num. COND(j < n, x(j), &0) * -u(j)")
		below := arg.TermAs[Set[Nat]]("{j:num | j < n}")
		peel := arg.Have(
			"the product over j < n + 1 sheds the factor at n",
			"real_product({j:num | j < n + 1}, "+
				"    λj:num. COND(j ∈ J, a(j) * x(j), &1) * exp(-π * (a(j) * x(j)) ^ 2)) = "+
				"real_product({j:num | j < n}, "+
				"    λj:num. COND(j ∈ J, a(j) * x(j), &1) * exp(-π * (a(j) * x(j)) ^ 2)) * "+
				"(COND(n ∈ J, a(n) * x(n), &1) * exp(-π * (a(n) * x(n)) ^ 2))",
			By(real_product.BelowClauses.At(height), nat_arith.Add1))
		peelSum := arg.Have(
			"the sum over j < n + 1 sheds the term at n",
			"real_sum({j:num | j < n + 1}, λj:num. x(j) * -u(j)) = "+
				"real_sum({j:num | j < n}, λj:num. x(j) * -u(j)) + x(n) * -u(n)",
			By(real_sum.BelowClauses.At(phase), nat_arith.Add1))
		pointwise := arg.Have(
			"below n the coordinates kept are those of x",
			Statement{
				Binders:    "∀j:num.",
				Hypotheses: []string{"j ∈ {j:num | j < n}"},
				Conclusion: "COND(j ∈ J, a(j) * COND(j < n, x(j), &0), &1) * " +
					"exp(-π * (a(j) * COND(j < n, x(j), &0)) ^ 2) = " +
					"COND(j ∈ J, a(j) * x(j), &1) * exp(-π * (a(j) * x(j)) ^ 2) ∧ " +
					"COND(j < n, x(j), &0) * -u(j) = x(j) * -u(j)",
			},
			Derive(func(b *Argument) {
				b.FixAs[Nat]("j")
				inRange := b.Assume()
				b.Show(
					"j lies below n",
					ByArith(b.Have(
						"j < n",
						"j < n",
						By(inRange))))
			}))
		kept := arg.Have(
			"so the product and the sum below n read x alone",
			"real_product({j:num | j < n}, "+
				"    λj:num. "+
				"        COND(j ∈ J, a(j) * COND(j < n, x(j), &0), &1) * "+
				"        exp(-π * (a(j) * COND(j < n, x(j), &0)) ^ 2)) = "+
				"real_product({j:num | j < n}, "+
				"    λj:num. COND(j ∈ J, a(j) * x(j), &1) * exp(-π * (a(j) * x(j)) ^ 2)) ∧ "+
				"real_sum({j:num | j < n}, λj:num. COND(j < n, x(j), &0) * -u(j)) = "+
				"real_sum({j:num | j < n}, λj:num. x(j) * -u(j))",
			By(
				pointwise,
				real_product.Congruence.At(below, restricted, height),
				real_sum.Congruence.At(below, restrictedPhase, phase)))
		keptParts := arg.Conjuncts(
			kept,
			"the product below n reads x alone",
			"so does the sum")

		exponent := arg.Have(
			"the phase exponent splits into the part below n and the part at n",
			"complex_i * "+
				"complex_of_real(&2 * π * (real_sum({j:num | j < n}, λj:num. x(j) * -u(j)) + x(n) * -u(n))) = "+
				"complex_i * complex_of_real(&2 * π * real_sum({j:num | j < n}, λj:num. x(j) * -u(j))) + "+
				"-complex_i * complex_of_real(&2 * π * u(n) * x(n))",
			ByArith(Scaled(
				arg.TermAs[Complex]("complex_i"),
				arg.Have(
					"as reals",
					"complex_of_real(&2 * π * (real_sum({j:num | j < n}, λj:num. x(j) * -u(j)) + x(n) * -u(n))) = "+
						"complex_of_real(&2 * π * real_sum({j:num | j < n}, λj:num. x(j) * -u(j))) - "+
						"complex_of_real(&2 * π * u(n) * x(n))",
					ByArith(complex_field.OfRealSub.At(
						arg.TermAs[Real]("&2 * π * real_sum({j:num | j < n}, λj:num. x(j) * -u(j))"),
						arg.TermAs[Real]("&2 * π * u(n) * x(n)")))))))
		arg.Show(
			"the exponential of the sum is the product of the exponentials",
			Simp(Fwd(PoissonGaussianDef), Fwd(PoissonPhaseDef), Fwd(PoissonDotDef)),
			peel.Rw(),
			peelSum.Rw(),
			keptParts[0].Rw(),
			keptParts[1].Rw(),
			exponent.Rw(),
			Simp(Fwd(complex_power_series.ExpAdd), Fwd(complex_field.OfRealMul)),
			ByArith())
	}),
})}

// GaussianContinuous — the Gaussian x ↦ e^{−π(tx)²} is continuous on the
// line, the quadratic exponential centred at 0 with coefficient −πt².
var GaussianContinuous = gaussianContinuousThm{family.Add(registry.ProofEntry{
	Name: "GaussianContinuous",
	Key:  "prop_59ceb52949fad358",
	Build: family.Theorem("∀t:real. real_continuous_on(𝕌, λx:real. exp(-π * (t * x) ^ 2))",
		func(a *Argument, t *Expr[Real]) {
			a.Show(
				"it is the quadratic exponential centred at 0",
				By(
					a.Have(
						"which agrees with it everywhere",
						"∀x:real. x ∈ 𝕌 ⇒ &1 * exp(-π * t ^ 2 * ((x - &0) * (x - &0))) = exp(-π * (t * x) ^ 2)",
						Derive(func(b *Argument) {
							b.FixAs[Real]("x")
							b.Assume()
							b.Show(
								"expand the square",
								ByArith())
						})),
					real_exp_log.ExponentialQuadraticContinuous.At(
						a.TermAs[Real]("&0"), a.TermAs[Real]("-π * t ^ 2"), a.TermAs[Real]("&1")),
					real_continuous.ContinuousOnCongruence.At(
						a.TermAs[Set[Real]]("𝕌"),
						a.TermAs[Fun[Real, Real]]("λx:real. &1 * exp(-π * t ^ 2 * ((x - &0) * (x - &0)))"),
						a.TermAs[Fun[Real, Real]]("λx:real. exp(-π * (t * x) ^ 2)"))))
		}),
})}

// ExpLineContinuous — along the line through 0 in a direction w the complex
// exponential has continuous real and imaginary parts: it is differentiable,
// hence continuous, at every point, and so along every line
// (ContinuousAlongLine).
var ExpLineContinuous = expLineContinuousThm{family.Add(registry.ProofEntry{
	Name: "ExpLineContinuous",
	Key:  "prop_d65bd4dec290277c",
	Build: family.Theorem(
		"∀w:complex. "+
			"    real_continuous_on(𝕌, λx:real. re(exp(complex_of_real(x) * w))) ∧ "+
			"    real_continuous_on(𝕌, λx:real. im(exp(complex_of_real(x) * w)))",
		func(a *Argument, w *Expr[Complex]) {
			carrier := a.TermAs[Set[Real]]("𝕌")
			expo := a.TermAs[Fun[Complex, Complex]]("complex_exp")
			origin := a.TermAs[Complex]("complex_of_real(&0)")
			along := a.Have(
				"the exponential is continuous along the line through 0 in the direction w",
				"∀u:real. "+
					"    real_continuous_at(λx:real. re(exp(complex_of_real(&0) + complex_of_real(x) * w)), u) ∧ "+
					"    real_continuous_at(λx:real. im(exp(complex_of_real(&0) + complex_of_real(x) * w)), u)",
				Derive(func(b *Argument) {
					u := b.FixAs[Real]("u")
					point := b.TermAs[Complex]("complex_of_real(&0) + complex_of_real(u) * w")
					b.Show(
						"the exponential is differentiable, hence continuous, at every point",
						By(
							complex_power_series.ExpDerivative.At(point),
							complex_derivative.DerivativeContinuous.At(
								expo, point, b.TermAs[Complex]("exp(complex_of_real(&0) + complex_of_real(u) * w)")),
							complex_derivative.ContinuousAlongLine.At(expo, origin, w, u)))
				}))
			realWave := a.TermAs[Fun[Real, Real]](
				"λx:real. re(exp(complex_of_real(&0) + complex_of_real(x) * w))")
			imaginaryWave := a.TermAs[Fun[Real, Real]](
				"λx:real. im(exp(complex_of_real(&0) + complex_of_real(x) * w))")
			starts := a.Have(
				"the line starts at 0",
				Statement{
					Binders:    "∀x:real.",
					Hypotheses: []string{"x ∈ 𝕌"},
					Conclusion: "re(exp(complex_of_real(&0) + complex_of_real(x) * w)) = " +
						"re(exp(complex_of_real(x) * w)) ∧ " +
						"im(exp(complex_of_real(&0) + complex_of_real(x) * w)) = im(exp(complex_of_real(x) * w))",
				},
				Derive(func(b *Argument) {
					b.FixAs[Real]("x")
					b.Assume()
					b.Show(
						"adding 0 changes nothing",
						ByArith())
				}))
			a.Show(
				"so are its parts",
				By(
					along,
					starts,
					real_continuous.ContinuousAtOn.At(realWave, carrier),
					real_continuous.ContinuousAtOn.At(imaginaryWave, carrier),
					real_continuous.ContinuousOnCongruence.At(
						carrier, realWave, a.TermAs[Fun[Real, Real]]("λx:real. re(exp(complex_of_real(x) * w))")),
					real_continuous.ContinuousOnCongruence.At(
						carrier, imaginaryWave, a.TermAs[Fun[Real, Real]]("λx:real. im(exp(complex_of_real(x) * w))"))))
		}),
})}

// GaussianWaveContinuous — the Gaussian of width 1/t, or its multiple by tx,
// times the character e^{−2πiyx} has continuous real and imaginary parts: the
// amplitude is continuous (GaussianContinuous), the character is the
// exponential along the line of direction −2πiy (ExpLineContinuous), and a
// real factor scales both parts of a complex number.
var GaussianWaveContinuous = gaussianWaveContinuousThm{family.Add(registry.ProofEntry{
	Name: "GaussianWaveContinuous",
	Key:  "prop_510bc5e2927202b0",
	Build: family.Theorem(Statement{
		Binders: "∀t y:real. ∀b:bool.",
		Conclusion: "real_continuous_on(𝕌, λx:real. re(«integrand»(x))) ∧ " +
			"real_continuous_on(𝕌, λx:real. im(«integrand»(x)))",
		Abbrev: Abbrev{
			{Name: "integrand", Text: "λx:real. " +
				"    complex_of_real(COND(b, t * x, &1) * exp(-π * (t * x) ^ 2)) * " +
				"    exp(-complex_i * complex_of_real(&2 * π * y * x))"},
		},
	}, func(a *Argument, t, y *Expr[Real], b *Expr[Bool]) {
		carrier := a.TermAs[Set[Real]]("𝕌")
		direction := a.TermAs[Complex]("-complex_i * complex_of_real(&2 * π * y)")
		amplitude := a.TermAs[Fun[Real, Real]]("λx:real. COND(b, t * x, &1) * exp(-π * (t * x) ^ 2)")
		factor := a.Have(
			"the linear factor is continuous",
			"real_continuous_on(𝕌, λx:real. COND(b, t * x, &1))",
			Derive(func(d *Argument) {
				d.Cases(b)
				d.When(
					"it is tx",
					func(e *Argument, linearCase Fact) {
						e.Show(
							"a constant times the identity",
							By(
								linearCase,
								real_continuous.ContinuousOnConst.At(t, carrier),
								real_continuous.ContinuousOnId.At(carrier),
								real_continuous.ContinuousOnMul.At(
									e.TermAs[Fun[Real, Real]]("λx:real. t"), e.TermAs[Fun[Real, Real]]("λx:real. x"), carrier)))
					})
				d.Otherwise(
					"it is 1",
					func(e *Argument, plainCase Fact) {
						e.Show(
							"a constant",
							By(plainCase, real_continuous.ContinuousOnConst.At(e.TermAs[Real]("&1"), carrier)))
					})
			}))
		amplitudeContinuous := a.Have(
			"so is the amplitude",
			"real_continuous_on(𝕌, λx:real. COND(b, t * x, &1) * exp(-π * (t * x) ^ 2))",
			By(
				factor,
				GaussianContinuous.At(t),
				real_continuous.ContinuousOnMul.At(
					a.TermAs[Fun[Real, Real]]("λx:real. COND(b, t * x, &1)"),
					a.TermAs[Fun[Real, Real]]("λx:real. exp(-π * (t * x) ^ 2)"),
					carrier)))
		waves := a.Conjuncts(
			ExpLineContinuous.At(direction),
			"the character has a continuous real part",
			"and imaginary part")
		realWave := a.TermAs[Fun[Real, Real]](
			"λx:real. re(exp(complex_of_real(x) * (-complex_i * complex_of_real(&2 * π * y))))")
		imaginaryWave := a.TermAs[Fun[Real, Real]](
			"λx:real. im(exp(complex_of_real(x) * (-complex_i * complex_of_real(&2 * π * y))))")
		realProduct := a.TermAs[Fun[Real, Real]](
			"λx:real. " +
				"    (COND(b, t * x, &1) * exp(-π * (t * x) ^ 2)) * " +
				"    re(exp(complex_of_real(x) * (-complex_i * complex_of_real(&2 * π * y))))")
		imaginaryProduct := a.TermAs[Fun[Real, Real]](
			"λx:real. " +
				"    (COND(b, t * x, &1) * exp(-π * (t * x) ^ 2)) * " +
				"    im(exp(complex_of_real(x) * (-complex_i * complex_of_real(&2 * π * y))))")
		parts := a.Have(
			"the amplitude scales the parts of the character",
			Statement{
				Binders:    "∀x:real.",
				Hypotheses: []string{"x ∈ 𝕌"},
				Conclusion: "(COND(b, t * x, &1) * exp(-π * (t * x) ^ 2)) * " +
					"re(exp(complex_of_real(x) * (-complex_i * complex_of_real(&2 * π * y)))) = " +
					"re(«integrand»(x)) ∧ " +
					"(COND(b, t * x, &1) * exp(-π * (t * x) ^ 2)) * " +
					"im(exp(complex_of_real(x) * (-complex_i * complex_of_real(&2 * π * y)))) = " +
					"im(«integrand»(x))",
			},
			Derive(func(d *Argument) {
				x := d.FixAs[Real]("x")
				d.Assume()
				wave := d.TermAs[Complex]("exp(complex_of_real(x) * (-complex_i * complex_of_real(&2 * π * y)))")
				d.Show(
					"the character is the exponential along the line, and a real factor scales both parts",
					ByArith(
						d.Have(
							"the exponents agree",
							"exp(-complex_i * complex_of_real(&2 * π * y * x)) = "+
								"exp(complex_of_real(x) * (-complex_i * complex_of_real(&2 * π * y)))",
							ByArith(Scaled(
								d.TermAs[Complex]("-complex_i"), complex_field.OfRealMul.At(x, d.TermAs[Real]("&2 * π * y"))))),
						complex_field.PartsMul.At(
							d.TermAs[Complex]("complex_of_real(COND(b, t * x, &1) * exp(-π * (t * x) ^ 2))"), wave),
						complex_field.PartsOfReal.At(d.TermAs[Real]("COND(b, t * x, &1) * exp(-π * (t * x) ^ 2)"))))
			}))
		a.Show(
			"products of continuous functions, by congruence",
			By(
				amplitudeContinuous,
				waves[0],
				waves[1],
				parts,
				real_continuous.ContinuousOnMul.At(amplitude, realWave, carrier),
				real_continuous.ContinuousOnMul.At(amplitude, imaginaryWave, carrier),
				real_continuous.ContinuousOnCongruence.At(
					carrier, realProduct, a.TermAs[Fun[Real, Real]]("λx:real. re(«integrand»(x))")),
				real_continuous.ContinuousOnCongruence.At(
					carrier, imaginaryProduct, a.TermAs[Fun[Real, Real]]("λx:real. im(«integrand»(x))"))))
	}),
})}

// GaussianProductTransform — for positive widths a(0), …, a(n − 1) the
// n-dimensional Gaussian times the phase e^{−2πi⟨x, u⟩} is integrable on ℝⁿ
// with integral the dual Gaussian at u. The integrand is the product of the
// one-dimensional factors at the coordinates (PoissonIntegrandStep, by
// induction on the dimension); each factor is integrable and Borel measurable
// on the line with the matching factor of the dual Gaussian as its integral
// (GaussianFourierLine, GaussianWaveContinuous), and the integral of such a
// product is the product of the integrals (CoordinateProductIntegral).
var GaussianProductTransform = gaussianProductTransformThm{family.Add(registry.ProofEntry{
	Name: "GaussianProductTransform",
	Key:  "prop_269ff0d37ad4c5f8",
	Build: family.Theorem(Statement{
		Binders: "∀a u:(num → real). ∀J:set(num). ∀n:num.",
		Hypotheses: []string{
			"∀j:num. j < n ⇒ &0 < a(j)",
		},
		Conclusion: "complex_integrable(«space»(n), " +
			"    borel_sets(euclidean_topology(n)), " +
			"    product_lebesgue(n), " +
			"    «wave»(n)) ∧ " +
			"complex_measure_integral(«space»(n), " +
			"    borel_sets(euclidean_topology(n)), " +
			"    product_lebesgue(n), " +
			"    «wave»(n)) = " +
			"poisson_dual(n, a, J, u)",
		Abbrev: Abbrev{
			{Name: "space", Text: "λn:num. {x:num → real | vec⟨n⟩(real_of_num(0), x)}"},
			{Name: "wave", Text: "λm:num. λx:(num → real). " +
				"    poisson_gaussian(m, a, J, x) * poisson_phase(m, x, λj:num. -u(j))"},
			{Name: "factor", Text: "λm:num. λt:real. " +
				"    complex_of_real(COND(m ∈ J, a(m) * t, &1) * exp(-π * (a(m) * t) ^ 2)) * " +
				"    exp(-complex_i * complex_of_real(&2 * π * u(m) * t))"},
			{Name: "dual", Text: "λm:num. " +
				"    COND(m ∈ J, -complex_i * complex_of_real(u(m) / a(m)), &1) * " +
				"    complex_of_real(exp(-π * (u(m) / a(m)) ^ 2) / a(m))"},
		},
	}, func(arg *Argument, a, u *Expr[Fun[Nat, Real]], J *Expr[Set[Nat]]) {
		n := arg.FixAs[Nat]("n")
		positive := arg.Assume()
		products := arg.Have(
			"the integrand is the product of the one-dimensional factors at the coordinates",
			"∀m:num. ∀x:num → real. «wave»(m, x) = complex_product({j:num | j < m}, λj:num. «factor»(j, x(j)))",
			Derive(func(b *Argument) {
				m := b.FixAs[Nat]("m")
				b.Induct(m)
				b.Base(
					"on ℝ⁰ the Gaussian, the phase and the product are empty, 1",
					func(c *Argument) {
						c.FixAs[Fun[Nat, Real]]("x")
						c.Show(
							"an empty product and an empty sum",
							Simp(Fwd(PoissonGaussianDef), Fwd(PoissonPhaseDef), Fwd(PoissonDotDef)),
							ByArith(
								c.Have(
									"all three are empty",
									"real_product({j:num | j < 0}, "+
										"    λj:num. COND(j ∈ J, a(j) * x(j), &1) * exp(-π * (a(j) * x(j)) ^ 2)) = "+
										"&1 ∧ "+
										"real_sum({j:num | j < 0}, λj:num. x(j) * -u(j)) = &0 ∧ "+
										"complex_product({j:num | j < 0}, λj:num. «factor»(j, x(j))) = &1",
									By(
										real_product.BelowClauses.At(c.TermAs[Fun[Nat, Real]](
											"λj:num. COND(j ∈ J, a(j) * x(j), &1) * exp(-π * (a(j) * x(j)) ^ 2)")),
										real_sum.BelowClauses.At(c.TermAs[Fun[Nat, Real]]("λj:num. x(j) * -u(j)")),
										complex_field.ComplexProductBelowClauses.At(
											c.TermAs[Fun[Nat, Complex]]("λj:num. «factor»(j, x(j))")))),
								complex_exp.ExpZero))
					})
				b.Step(
					"one more coordinate splits off its factor",
					func(c *Argument, ih Fact) {
						x := c.FixAs[Fun[Nat, Real]]("x")
						termwise := c.Have(
							"below m the cut leaves x(j) alone",
							"∀j:num. j ∈ {j:num | j < m} ⇒ «factor»(j, COND(j < m, x(j), &0)) = «factor»(j, x(j))",
							Derive(func(d *Argument) {
								d.FixAs[Nat]("j")
								inRange := d.Assume()
								d.Show(
									"j < m",
									By(inRange))
							}))
						cut := c.Have(
							"so the products below m agree",
							"complex_product({j:num | j < m}, λj:num. «factor»(j, COND(j < m, x(j), &0))) = "+
								"complex_product({j:num | j < m}, λj:num. «factor»(j, x(j)))",
							By(termwise, complex_field.ProductCongruence))
						c.Show(
							"the integrand sheds its factor at m, and so does the product",
							ByArith(
								PoissonIntegrandStep.At(m, a, u, J, x),
								ih.At(c.TermAs[Fun[Nat, Real]]("λi:num. COND(i < m, x(i), &0)")),
								cut,
								complex_field.ComplexProductBelowClauses.At(
									c.TermAs[Fun[Nat, Complex]]("λj:num. «factor»(j, x(j))")),
								nat_arith.Add1.At(m)))
					})
			}))
		lines := arg.Have(
			"each factor is integrable and Borel measurable on the line, "+
				"with the matching factor of the dual Gaussian as its integral",
			Statement{
				Binders:    "∀j:num.",
				Hypotheses: []string{"j < n"},
				Conclusion: "complex_integrable(𝕌, «lebesgueSets», lebesgue_outer_measure, «factor»(j)) ∧ " +
					"complex_measurable(𝕌, borel_sets(real_topology), «factor»(j)) ∧ " +
					"complex_measure_integral(𝕌, «lebesgueSets», lebesgue_outer_measure, «factor»(j)) = «dual»(j)",
			},
			Derive(func(c *Argument) {
				c.FixAs[Nat]("j")
				below := c.Assume()
				width, frequency := c.TermAs[Real]("a(j)"), c.TermAs[Real]("u(j)")
				linear := c.TermAs[Bool]("j ∈ J")
				transform := c.Conjuncts(
					GroupPremises(
						c.Have(
							"the width at j is positive",
							"&0 < a(j)",
							By(below, positive)),
						GaussianFourierLine.At(width, frequency, linear)),
					"the factor at j is integrable on the line",
					"with the factor of the dual Gaussian as its integral")
				continuous := c.Conjuncts(
					GaussianWaveContinuous.At(width, frequency, linear),
					"its real part is continuous",
					"so is its imaginary part")
				c.Show(
					"a factor with continuous parts is Borel measurable",
					By(
						transform[0],
						transform[1],
						continuous[0],
						continuous[1],
						complex_measure_integral.ComplexContinuousMeasurable.At(
							c.TermAs[Fun[Real, Complex]]("«factor»(j)"))))
			}))
		duals := arg.Have(
			"the product of the integrals is the dual Gaussian",
			"complex_product({j:num | j < n}, "+
				"    λj:num. complex_measure_integral(𝕌, «lebesgueSets», lebesgue_outer_measure, «factor»(j))) = "+
				"poisson_dual(n, a, J, u)",
			Simp(Fwd(PoissonDualDef)),
			By(lines, complex_field.ProductCongruence))
		arg.Show(
			"the integral of the product of the factors is the product of their integrals",
			By(
				duals,
				arg.Have(
					"the integrand is that product",
					"«wave»(n) = (λx:num → real. complex_product({j:num | j < n}, λj:num. «factor»(j, x(j))))",
					Funext(),
					By(products)),
				GroupPremises(
					lines,
					product_coordinates.CoordinateProductIntegral.At(
						n, arg.TermAs[Fun[Nat, Fun[Real, Complex]]]("«factor»")))))
	}),
})}

// GaussianTransform — the window integrals of the one-dimensional Gaussian,
// and of its multiple by tx, against e^{−2πiyx} converge to the scaled
// Gaussian (GaussianFourierWindows); and in every dimension n, for positive
// widths, the product of such Gaussians against the phase e^{−2πi⟨x, u⟩} is
// integrable on ℝⁿ with the dual Gaussian as its integral
// (GaussianProductTransform).
var GaussianTransform = gaussianTransformThm{family.Add(registry.ProofEntry{
	Name: "GaussianTransform",
	Key:  "prop_c8213c7d274810f7",
	Reading: "The one-dimensional Fourier transform of the Gaussian and of its linear-coordinate " +
		"multiple has the explicit scaled Gaussian form in the 2π convention, and in every dimension the " +
		"product of such Gaussians against a phase is integrable with the dual Gaussian as its integral.",
	Build: family.Theorem(Statement{
		Binders: "∀t y:real. ∀b:bool.",
		Hypotheses: []string{
			"&0 < t",
		},
		Conclusion: "(λn:num. " +
			"    complex_integral(λx:real. " +
			"            complex_of_real(COND(b, t * x, &1) * exp(-π * (t * x) ^ 2)) * " +
			"            exp(-complex_i * complex_of_real(&2 * π * y * x)), " +
			"        -real_of_num(n), " +
			"        &n)) ⟶ " +
			"COND(b, -complex_i * complex_of_real(y / t), &1) * complex_of_real(exp(-π * (y / t) ^ 2) / t) ∧ " +
			"(∀n:num. ∀a u:(num → real). ∀J:set(num). " +
			"    (∀j:num. j < n ⇒ &0 < a(j)) ⇒ " +
			"    complex_integrable(«space»(n), " +
			"        borel_sets(euclidean_topology(n)), " +
			"        product_lebesgue(n), " +
			"        «integrand»(n, a, u, J)) ∧ " +
			"    complex_measure_integral(«space»(n), " +
			"        borel_sets(euclidean_topology(n)), " +
			"        product_lebesgue(n), " +
			"        «integrand»(n, a, u, J)) = " +
			"    poisson_dual(n, a, J, u))",
		Abbrev: Abbrev{
			{Name: "space", Text: "λn:num. {x:num → real | vec⟨n⟩(real_of_num(0), x)}"},
			{Name: "integrand", Text: "λn:num. " +
				"λa:(num → real). " +
				"λu:(num → real). " +
				"λJ:set(num). " +
				"λx:(num → real). " +
				"    poisson_gaussian(n, a, J, x) * poisson_phase(n, x, λj:num. -u(j))"},
		},
	}, func(arg *Argument, t, y *Expr[Real], b *Expr[Bool], positive Fact) {
		arg.Show(
			"the transform on the line and the product formula in every dimension",
			SplitConj(
				Case(
					"the window integrals converge to the one-dimensional transform",
					By(positive, GaussianFourierWindows.At(t, y, b))),
				Case(
					"in dimension n the integral is the dual Gaussian",
					Derive(func(c *Argument) {
						n := c.FixAs[Nat]("n")
						a := c.FixAs[Fun[Nat, Real]]("a")
						u := c.FixAs[Fun[Nat, Real]]("u")
						J := c.FixAs[Set[Nat]]("J")
						widths := c.Assume()
						c.Show(
							"by the product formula",
							By(widths, GaussianProductTransform.At(a, u, J, n)))
					}))))
	}),
})}
