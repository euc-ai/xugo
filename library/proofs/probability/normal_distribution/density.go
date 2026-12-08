// density.go — the normal density pointwise, and the law it gives the line
// read against the Lebesgue measure. The density is continuous on every set,
// nonnegative for positive variance and even about mean 0; the law gives a
// point no mass, a closed window the Riemann integral of the density over it,
// and a Borel function the Lebesgue integral of its product with the density.

package normal_distribution

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/measure/borel_function"
	"github.com/euc-ai/xugo/library/proofs/measure/density_measure"
	"github.com/euc-ai/xugo/library/proofs/measure/measurable_function"
	"github.com/euc-ai/xugo/library/proofs/measure/measure_integral"
	"github.com/euc-ai/xugo/library/proofs/measure/measure_space"
	"github.com/euc-ai/xugo/library/proofs/measure/nonneg_integral"
	"github.com/euc-ai/xugo/library/proofs/probability/probability_space"
	"github.com/euc-ai/xugo/library/proofs/real/extended_nonneg_real"
	"github.com/euc-ai/xugo/library/proofs/real/lebesgue_integral"
	"github.com/euc-ai/xugo/library/proofs/real/lebesgue_measure"
	"github.com/euc-ai/xugo/library/proofs/real/lebesgue_riemann"
	"github.com/euc-ai/xugo/library/proofs/real/real_continuous"
	"github.com/euc-ai/xugo/library/proofs/real/real_exp_log"
	"github.com/euc-ai/xugo/library/proofs/real/real_field"
	"github.com/euc-ai/xugo/library/proofs/real/real_pow"
	"github.com/euc-ai/xugo/library/proofs/real/real_sqrt"
	"github.com/euc-ai/xugo/library/proofs/real/real_topology"
	"github.com/euc-ai/xugo/library/proofs/real/real_trigonometry"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/registry"
)

// NormalDensityContinuous — the normal density is continuous on every set of
// reals, at every mean and every variance: it is a constant times the
// exponential of a quadratic, which is continuous on the line.
var NormalDensityContinuous = normalDensityContinuousThm{family.Add(registry.ProofEntry{
	Name: "NormalDensityContinuous",
	Key:  "prop_1b2f93ff21840672",
	Build: family.Theorem("∀m v:real. ∀J:set(real). real_continuous_on(J, normal_density(m, v))",
		func(a *Argument, m, v *Expr[Real], J *Expr[Set[Real]]) {
			form := a.Have(
				"the density is a constant times the exponential of a quadratic",
				"normal_density(m, v) = "+
					"λx:real. real_inv(real_sqrt(&2 * π * v)) * exp(-real_inv(&2 * v) * ((x - m) * (x - m)))",
				Funext(),
				Simp(Fwd(NormalDensityDef), Fwd(real_pow.PowTwo), Fwd(real_field.RealDivDef)),
				Derive(func(b *Argument) {
					b.FixAs[Real]("x")
					exponent := b.Have(
						"regroup the inverse and the square in the exponent",
						"-((x - m) * (x - m) * real_inv(&2 * v)) = -real_inv(&2 * v) * ((x - m) * (x - m))",
						ByArith())
					b.Show(
						"the same exponential stands on both sides",
						exponent.Rw(),
						ByArith())
				}))
			a.Show(
				"an exponential of a quadratic, times a constant, is continuous on the line, hence on J",
				By(
					form,
					real_exp_log.ExponentialQuadraticContinuous.At(
						m, a.TermAs[Real]("-real_inv(&2 * v)"), a.TermAs[Real]("real_inv(real_sqrt(&2 * π * v))")),
					set_order.SubsetUniv.At(J),
					real_continuous.ContinuousOnSubset.At(
						a.TermAs[Fun[Real, Real]]("normal_density(m, v)"), a.TermAs[Set[Real]]("𝕌"), J)))
		}),
})}

// NormalDensityNonneg — a normal density of positive variance is
// nonnegative: it is an exponential over a positive root.
var NormalDensityNonneg = normalDensityNonnegThm{family.Add(registry.ProofEntry{
	Name: "NormalDensityNonneg",
	Key:  "prop_ad34cc01365cb37f",
	Build: family.Theorem(Statement{
		Binders: "∀m v x:real.",
		Hypotheses: []string{
			"&0 < v",
		},
		Conclusion: "&0 ≤ normal_density(m, v, x)",
	}, func(a *Argument, m, v, x *Expr[Real], vPositive Fact) {
		a.Show(
			"an exponential over a positive root is nonnegative",
			ByArith(
				vPositive,
				real_trigonometry.PiBounds,
				real_sqrt.SqrtPos.At(a.TermAs[Real]("&2 * π * v")),
				real_exp_log.ExpPositive.At(a.TermAs[Real]("-((x - m) ^ 2 / (&2 * v))")),
				NormalDensityDef.At(m, v, x)))
	}),
})}

// NormalDensityEven — a normal density of mean 0 is even, whatever its
// variance: x enters the exponent only through its square, and (−x)² = x².
var NormalDensityEven = normalDensityEvenThm{family.Add(registry.ProofEntry{
	Name: "NormalDensityEven",
	Key:  "prop_69b862edc3cff3f5",
	Build: family.Theorem("∀v x:real. normal_density(&0, v, -x) = normal_density(&0, v, x)",
		func(a *Argument, v, x *Expr[Real]) {
			zero := a.TermAs[Real]("&0")
			square := a.Have(
				"reflection keeps the square in the exponent",
				"(-x - &0) ^ 2 = (x - &0) ^ 2",
				ByArith())
			a.Show(
				"so the density takes one value at x and at −x",
				By(square, NormalDensityDef.At(zero, v, a.TermAs[Real]("-x")), NormalDensityDef.At(zero, v, x)))
		}),
})}

// NormalDistributionNoAtom — a normal distribution gives no point mass: a
// point is Lebesgue null, so the density cut to it vanishes almost everywhere
// and integrates to 0.
var NormalDistributionNoAtom = normalDistributionNoAtomThm{family.Add(registry.ProofEntry{
	Name: "NormalDistributionNoAtom",
	Key:  "prop_c88dcda37a9c15b8",
	Build: family.Theorem(Statement{
		Binders:    "∀m v t:real.",
		Conclusion: "normal_distribution(m, v, {t}) = &0",
		Abbrev: Abbrev{
			{Name: "lebesgueSets", Text: "{E:set(real) | lebesgue_measurable(E)}"},
		},
	}, func(a *Argument, m, v, t *Expr[Real]) {
		line := a.TermAs[Set[Real]]("𝕌")
		lebesgue := a.TermAs[Set[Set[Real]]]("«lebesgueSets»")
		μ := a.TermAs[Fun[Set[Real], extended_nonneg_real.ExtendedNonnegReal]]("lebesgue_outer_measure")
		point := a.Have(
			"a point is the closed interval from it to itself",
			"{t} = ⟦t, t⟧",
			Simp(Fwd(set_basic.Extension)),
			a.ForEach(func(x *Expr[Real]) Action {
				return ByArith(real_topology.ClosedIntervalMembership.At(x, t, t), set_basic.InSing.At(x, t))
			}))
		null := a.Have(
			"so it is Lebesgue measurable, and Lebesgue null",
			"{t} ∈ «lebesgueSets» ∧ lebesgue_outer_measure({t}) = &0",
			By(
				Normalized,
				point,
				lebesgue_measure.MeasurableClosedInterval.At(t, t),
				lebesgue_measure.OuterMeasureSingleton.At(t)))
		cut := a.Have(
			"the density cut to {t} vanishes off that null set",
			"measure_ae_eq(𝕌, "+
				"    «lebesgueSets», "+
				"    lebesgue_outer_measure, "+
				"    λx:real. COND(x ∈ {t}, extended_of_real(normal_density(m, v, x)), &0), "+
				"    λx:real. &0)",
			Simp(
				Fwd(measure_space.AEEqualDef),
				Fwd(measure_space.AlmostEverywhereDef),
				Fwd(measure_space.NullSetDef)),
			BySets(null))
		a.Show(
			"so its integral, the mass of {t}, is 0",
			Simp(Fwd(NormalDistributionDef), Fwd(density_measure.DensityMeasureDef)),
			By(
				cut,
				lebesgue_measure.LebesgueMeasureOn,
				nonneg_integral.NonnegIntegralAE.At(
					line,
					lebesgue,
					μ,
					a.TermAs[Fun[Real, extended_nonneg_real.ExtendedNonnegReal]](
						"λx:real. COND(x ∈ {t}, extended_of_real(normal_density(m, v, x)), &0)"),
					a.TermAs[Fun[Real, extended_nonneg_real.ExtendedNonnegReal]]("λx:real. &0")),
				nonneg_integral.NonnegIntegralZero.At(line, lebesgue, μ)))
	}),
})}

// NormalDistributionIntervalMass — for positive variance the normal
// distribution gives a closed window the Riemann integral of the density over
// it. Its mass is the Lebesgue integral of the density cut to the window, and
// a continuous nonnegative function has the same integral over a window in
// both senses.
var NormalDistributionIntervalMass = normalDistributionIntervalMassThm{family.Add(registry.ProofEntry{
	Name: "NormalDistributionIntervalMass",
	Key:  "prop_35fe129cff2987ec",
	Build: family.Theorem(Statement{
		Binders: "∀m v l u:real.",
		Hypotheses: []string{
			"&0 < v",
			"l ≤ u",
		},
		Conclusion: "normal_distribution(m, v, ⟦l, u⟧) = " +
			"extended_of_real(real_integral(normal_density(m, v), l, u))",
	}, func(a *Argument, m, v, l, u *Expr[Real], vPositive, ordered Fact) {
		embeddedCut := a.Have(
			"the embedding commutes with the cut to the window",
			"(λx:real. extended_of_real(COND(x ∈ ⟦l, u⟧, normal_density(m, v, x), &0))) = "+
				"λx:real. COND(x ∈ ⟦l, u⟧, extended_of_real(normal_density(m, v, x)), &0)",
			Basic())
		a.Show(
			"the Lebesgue integral of a continuous nonnegative function over a window is its Riemann integral",
			Simp(Fwd(NormalDistributionDef), Fwd(density_measure.DensityMeasureDef)),
			By(
				embeddedCut,
				ordered,
				vPositive,
				At(NormalDensityNonneg, m, v),
				NormalDensityContinuous.At(m, v, a.TermAs[Set[Real]]("⟦l, u⟧")),
				lebesgue_riemann.LebesgueNonnegIntegralOnInterval.At(
					a.TermAs[Fun[Real, Real]]("normal_density(m, v)"), l, u)))
	}),
})}

// NormalDistributionLebesgueIntegral — under the normal law of mean m and
// variance v a Borel h has the integrability and the expectation of
// normal_density(m, v)·h against the Lebesgue measure. The law is the measure
// the density gives the Lebesgue sets, against which h integrates as its
// product with the density, and a Borel h integrates on the Borel sets as on
// the Lebesgue sets.
var NormalDistributionLebesgueIntegral = normalDistributionLebesgueIntegralThm{family.Add(registry.ProofEntry{
	Name: "NormalDistributionLebesgueIntegral",
	Key:  "prop_5c474fe826600cfb",
	Build: family.Theorem(Statement{
		Binders: "∀m v:real. ∀h:(real → real).",
		Hypotheses: []string{
			"&0 < v",
			"real_measurable(𝕌, borel_sets(real_topology), h)",
		},
		Conclusion: "(real_integrable(𝕌, borel_sets(real_topology), normal_distribution(m, v), h) ⇔ " +
			"    real_integrable(𝕌, " +
			"        «lebesgueSets», " +
			"        lebesgue_outer_measure, " +
			"        λx:real. normal_density(m, v, x) * h(x))) ∧ " +
			"expectation(𝕌, borel_sets(real_topology), normal_distribution(m, v), h) = " +
			"measure_integral(𝕌, " +
			"    «lebesgueSets», " +
			"    lebesgue_outer_measure, " +
			"    λx:real. normal_density(m, v, x) * h(x))",
		Abbrev: Abbrev{
			{Name: "lebesgueSets", Text: "{E:set(real) | lebesgue_measurable(E)}"},
			{Name: "densityMeasure", Text: "density_measure(𝕌, " +
				"    «lebesgueSets», " +
				"    lebesgue_outer_measure, " +
				"    λx:real. extended_of_real(normal_density(m, v, x)))"},
		},
	}, func(a *Argument, m, v *Expr[Real], h *Arrow[Real, Real], vPositive, hBorel Fact) {
		line := a.TermAs[Set[Real]]("𝕌")
		borel := a.TermAs[Set[Set[Real]]]("borel_sets(real_topology)")
		lebesgue := a.TermAs[Set[Set[Real]]]("«lebesgueSets»")
		μ := a.TermAs[Fun[Set[Real], ExtendedNonnegReal]]("lebesgue_outer_measure")
		ν := a.TermAs[Fun[Set[Real], ExtendedNonnegReal]]("«densityMeasure»")
		law := a.TermAs[Fun[Set[Real], ExtendedNonnegReal]]("normal_distribution(m, v)")
		density := a.TermAs[Fun[Real, Real]]("normal_density(m, v)")
		inclusion := a.Have(
			"Borel sets are Lebesgue measurable",
			"borel_sets(real_topology) ⊆ «lebesgueSets»",
			BySets(lebesgue_measure.MeasurableBorel))
		densityMeasurable := a.Have(
			"the density, continuous on the line, is Lebesgue measurable",
			"real_measurable(𝕌, «lebesgueSets», normal_density(m, v))",
			By(
				NormalDensityContinuous.At(m, v, line),
				lebesgue_integral.ContinuousLebesgueMeasurable.At(density)))
		hLebesgue := a.Have(
			"the Borel h is Lebesgue measurable",
			"real_measurable(𝕌, «lebesgueSets», h)",
			By(hBorel, inclusion, measurable_function.RealMeasurableSourceMono.At(line, borel, lebesgue, h)))
		asDensityMeasure := a.Have(
			"the distribution is the measure the density gives the Lebesgue sets",
			"normal_distribution(m, v) = «densityMeasure»",
			By(NormalDistributionDef))
		measure := a.Have(
			"a measurable density gives a measure on the Lebesgue sets",
			"measure_on(𝕌, «lebesgueSets», «densityMeasure»)",
			By(
				densityMeasurable,
				lebesgue_measure.LebesgueMeasureOn,
				lebesgue_measure.LebesgueSigmaAlgebra,
				measurable_function.ExtendedMeasurableOfReal.At(line, lebesgue, density),
				density_measure.DensityMeasure.At(
					line,
					lebesgue,
					μ,
					a.TermAs[Fun[Real, ExtendedNonnegReal]]("λx:real. extended_of_real(normal_density(m, v, x))"))))
		againstLebesgue := a.Have(
			"against the density measure h integrates as its product with the density against Lebesgue measure",
			"(real_integrable(𝕌, «lebesgueSets», «densityMeasure», h) ⇔ "+
				"    real_integrable(𝕌, "+
				"        «lebesgueSets», "+
				"        lebesgue_outer_measure, "+
				"        λx:real. normal_density(m, v, x) * h(x))) ∧ "+
				"measure_integral(𝕌, «lebesgueSets», «densityMeasure», h) = "+
				"measure_integral(𝕌, "+
				"    «lebesgueSets», "+
				"    lebesgue_outer_measure, "+
				"    λx:real. normal_density(m, v, x) * h(x))",
			By(
				hLebesgue,
				densityMeasurable,
				vPositive,
				NormalDensityNonneg,
				lebesgue_measure.LebesgueMeasureOn,
				density_measure.DensityMeasureIntegral.At(line, lebesgue, μ, density, h)))
		onBorel := a.Have(
			"and the Borel h integrates on the Borel sets as on the Lebesgue sets",
			"(real_integrable(𝕌, borel_sets(real_topology), «densityMeasure», h) ⇔ "+
				"    real_integrable(𝕌, «lebesgueSets», «densityMeasure», h)) ∧ "+
				"measure_integral(𝕌, borel_sets(real_topology), «densityMeasure», h) = "+
				"measure_integral(𝕌, «lebesgueSets», «densityMeasure», h)",
			By(
				measure,
				hBorel,
				inclusion,
				borel_function.LineBorelSigmaAlgebra,
				measure_integral.SubSigmaRealIntegral.At(line, lebesgue, ν, borel, h)))
		a.Show(
			"so the expectation is the Lebesgue integral of the density times h",
			By(
				asDensityMeasure,
				onBorel,
				againstLebesgue,
				probability_space.ExpectationDef.At(line, borel, law, h)))
	}),
})}
