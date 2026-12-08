// exponential_tilt.go — the exponential tilt: e^x times the density of mean m
// and variance v is e^{m + v/2} times the density of mean m + v, so e^x·h(x)
// integrates under N(m, v) as e^{m + v/2}·h does under N(m + v, v).

package normal_distribution

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/measure/borel_function"
	"github.com/euc-ai/xugo/library/proofs/measure/measurable_function"
	"github.com/euc-ai/xugo/library/proofs/measure/measure_integral"
	"github.com/euc-ai/xugo/library/proofs/real/lebesgue_measure"
	"github.com/euc-ai/xugo/library/proofs/real/real_exp_log"
	"github.com/euc-ai/xugo/library/proofs/real/real_field"
	"github.com/euc-ai/xugo/library/proofs/real/real_pow"
	"github.com/euc-ai/xugo/library/proofs/real/real_sqrt"
	"github.com/euc-ai/xugo/library/proofs/real/tower/real_construction"
	"github.com/euc-ai/xugo/library/registry"
)

// NormalDensityExpTilt — the exponential tilt of the normal density: e^x times
// the density of mean m and variance v is e^{m + v/2} times the density of mean
// m + v and the same variance, at every variance. At v = 0 both densities are 0,
// their normalizer √(2π·0) being 0 and real division by 0 being 0. Otherwise,
// completing the square, x − (x − m)²/(2v) is m + v/2 − (x − m − v)²/(2v), and
// the two densities share the normalizer √(2πv).
var NormalDensityExpTilt = normalDensityExpTiltThm{family.Add(registry.ProofEntry{
	Name: "NormalDensityExpTilt",
	Key:  "prop_ac5b8dc532f4702c",
	Build: family.Theorem(Statement{
		Binders:    "∀m v x:real.",
		Conclusion: "exp(x) * normal_density(m, v, x) = exp(m + v / &2) * normal_density(m + v, v, x)",
		Abbrev: Abbrev{
			{Name: "quadratic", Text: "(x - m) * (x - m) / (&2 * v)"},
			{Name: "shiftedQuadratic", Text: "(x - (m + v)) * (x - (m + v)) / (&2 * v)"},
		},
	}, func(a *Argument, m, v, x *Expr[Real]) {
		vNonzero := a.Unless(
			a.TermAs[Bool]("v = &0"),
			"at variance 0 both densities are 0",
			Given(func(b *Argument, zero Fact) {
				b.Show(
					"the normalizer √(2π·0) is 0, and real division by 0 is 0",
					Simp(Fwd(NormalDensityDef), Fwd(real_field.RealDivDef)),
					ByArith(zero, real_sqrt.SqrtZero, real_construction.InvZero))
			}))
		exponent := a.Have(
			"complete the square: x − (x − m)²/(2v) = m + v/2 − (x − m − v)²/(2v)",
			"x + -«quadratic» = m + v / &2 + -«shiftedQuadratic»",
			ByArith(vNonzero))
		exponentials := a.Have(
			"so the exponentials agree, exp turning each sum into a product",
			"exp(x) * exp(-«quadratic») = exp(m + v / &2) * exp(-«shiftedQuadratic»)",
			By(
				exponent,
				real_exp_log.ExpAdd.At(x, a.TermAs[Real]("-«quadratic»")),
				real_exp_log.ExpAdd.At(a.TermAs[Real]("m + v / &2"), a.TermAs[Real]("-«shiftedQuadratic»"))))
		a.Show(
			"divide both sides by the normalizer √(2πv) the two densities share",
			Simp(Fwd(NormalDensityDef), Fwd(real_pow.PowTwo)),
			ByArith(Scaled(a.TermAs[Real]("&1 / real_sqrt(&2 * π * v)"), exponentials)))
	}),
})}

// NormalDistributionExpTilt — the exponential tilt of a normal law: e^x·h(x) is
// integrable under the normal law of mean m and variance v exactly when h is
// under the law of mean m + v and the same variance, and its expectation is
// e^{m + v/2} times that of h. Both are Lebesgue integrals against the
// densities, and the tilted density e^x·φ_{m,v}(x) is e^{m + v/2}·φ_{m+v,v}(x),
// so the first integrand is a positive constant times the second.
var NormalDistributionExpTilt = normalDistributionExpTiltThm{family.Add(registry.ProofEntry{
	Name: "NormalDistributionExpTilt",
	Key:  "prop_adfce1dac299cb08",
	Reading: "The equality of the expectations holds without integrability, the positive " +
		"and the negative part each scaling by exp(m + v / 2). At h = 1 it is the mean of " +
		"the lognormal law: the expectation of e^x under the normal law is exp(m + v / 2).",
	Build: family.Theorem(Statement{
		Binders: "∀m v:real. ∀h:(real → real).",
		Hypotheses: []string{
			"&0 < v",
			"real_measurable(𝕌, borel_sets(real_topology), h)",
		},
		Conclusion: "(real_integrable(𝕌, " +
			"        borel_sets(real_topology), " +
			"        normal_distribution(m, v), " +
			"        λx:real. exp(x) * h(x)) ⇔ " +
			"    real_integrable(𝕌, borel_sets(real_topology), normal_distribution(m + v, v), h)) ∧ " +
			"expectation(𝕌, borel_sets(real_topology), normal_distribution(m, v), λx:real. exp(x) * h(x)) = " +
			"exp(m + v / &2) * expectation(𝕌, borel_sets(real_topology), normal_distribution(m + v, v), h)",
		Abbrev: Abbrev{
			{Name: "lebesgueSets", Text: "{E:set(real) | lebesgue_measurable(E)}"},
			{Name: "tilt", Text: "exp(m + v / &2)"},
			{Name: "shifted", Text: "λx:real. normal_density(m + v, v, x) * h(x)"},
		},
	}, func(a *Argument, m, v *Expr[Real], h *Arrow[Real, Real], vPositive, hBorel Fact) {
		line := a.TermAs[Set[Real]]("𝕌")
		borel := a.TermAs[Set[Set[Real]]]("borel_sets(real_topology)")
		lebesgue := a.TermAs[Set[Set[Real]]]("«lebesgueSets»")
		μ := a.TermAs[Fun[Set[Real], ExtendedNonnegReal]]("lebesgue_outer_measure")
		exponential := a.TermAs[Fun[Real, Real]]("real_exp")
		tilt := a.TermAs[Real]("«tilt»")
		tilted := a.TermAs[Fun[Real, Real]]("λx:real. exp(x) * h(x)")
		shifted := a.TermAs[Fun[Real, Real]]("«shifted»")
		multiple := a.TermAs[Fun[Real, Real]]("λx:real. «tilt» * «shifted»(x)")
		tiltedBorel := a.Have(
			"e^x·h(x) is Borel, a product of the continuous exponential and h",
			"real_measurable(𝕌, borel_sets(real_topology), λx:real. exp(x) * h(x))",
			By(
				hBorel,
				borel_function.LineBorelSigmaAlgebra,
				real_exp_log.ExpContinuous,
				borel_function.ContinuousBorelMeasurable.At(exponential),
				measurable_function.RealMeasurableMul.At(line, borel, exponential, h)))
		integrand := a.Have(
			"the tilted integrand is e^{m + v/2} times the shifted one",
			"(λx:real. normal_density(m, v, x) * (exp(x) * h(x))) = (λx:real. «tilt» * «shifted»(x))",
			Funext(),
			Derive(func(b *Argument) {
				x := b.FixAs[Real]("x")
				b.Show(
					"the exponential tilt of the density, times h(x)",
					ByArith(Scaled(h.Apply(x), NormalDensityExpTilt.At(m, v, x))))
			}))
		scaling := a.Have(
			"a positive multiple is integrable exactly when the function is",
			"real_integrable(𝕌, «lebesgueSets», lebesgue_outer_measure, λx:real. «tilt» * «shifted»(x)) ⇔ "+
				"real_integrable(𝕌, «lebesgueSets», lebesgue_outer_measure, «shifted»)",
			Derive(func(b *Argument) {
				b.Iff()
				b.Forward(
					"dividing by e^{m + v/2} undoes the multiple",
					func(c *Argument, multipleIntegrable Fact) {
						cancel := c.Have(
							"e^{m + v/2} is positive, so its inverse cancels it",
							"∀x:real. x ∈ 𝕌 ⇒ real_inv(«tilt») * («tilt» * «shifted»(x)) = «shifted»(x)",
							ByArith(real_exp_log.ExpPositive.At(c.TermAs[Real]("m + v / &2"))))
						c.Show(
							"the inverse multiple of an integrable function is integrable",
							By(
								multipleIntegrable,
								cancel,
								lebesgue_measure.LebesgueMeasureOn,
								measure_integral.IntegrableScale.At(
									line,
									lebesgue,
									μ,
									multiple,
									c.TermAs[Real]("real_inv(«tilt»)")),
								measure_integral.RealIntegrableEqOn.At(
									line,
									lebesgue,
									μ,
									c.TermAs[Fun[Real, Real]]("λx:real. real_inv(«tilt») * («tilt» * «shifted»(x))"),
									shifted)))
					})
				b.Backward(
					"a multiple of an integrable function is integrable",
					func(c *Argument, integrable Fact) {
						c.Show(
							"scale by e^{m + v/2}",
							By(
								integrable,
								lebesgue_measure.LebesgueMeasureOn,
								measure_integral.IntegrableScale.At(line, lebesgue, μ, shifted, tilt)))
					})
			}))
		a.Show(
			"both laws integrate as Lebesgue integrals against their "+
				"densities, and the integrands differ by e^{m + v/2}",
			By(
				scaling,
				integrand,
				vPositive,
				hBorel,
				tiltedBorel,
				NormalDistributionLebesgueIntegral.At(m, v, tilted),
				NormalDistributionLebesgueIntegral.At(a.TermAs[Real]("m + v"), v, h),
				lebesgue_measure.LebesgueMeasureOn,
				measure_integral.IntegralScale.At(line, lebesgue, μ, shifted, tilt)))
	}),
})}
