package mellin_integral

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_abs"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_derivative"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_exp"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_field"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_power_series"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_topology"
	"github.com/euc-ai/xugo/library/proofs/complex/lattice_poisson"
	"github.com/euc-ai/xugo/library/proofs/complex/path_integral"
	"github.com/euc-ai/xugo/library/proofs/measure/complex_measure_integral"
	"github.com/euc-ai/xugo/library/proofs/measure/measure_integral"
	"github.com/euc-ai/xugo/library/proofs/measure/measure_space"
	"github.com/euc-ai/xugo/library/proofs/measure/product_coordinates/product_coordinates"
	"github.com/euc-ai/xugo/library/proofs/real/lebesgue_integral"
	"github.com/euc-ai/xugo/library/proofs/real/lebesgue_measure"
	"github.com/euc-ai/xugo/library/proofs/real/lebesgue_riemann"
	"github.com/euc-ai/xugo/library/proofs/real/real_archimedean"
	"github.com/euc-ai/xugo/library/proofs/real/real_continuous"
	"github.com/euc-ai/xugo/library/proofs/real/real_exp_log"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_sgn_abs"
	"github.com/euc-ai/xugo/library/proofs/real/real_sup_inf"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/registry"
)

// ComplexIntegralSub — the integral over [a, b] of the difference of two
// complex functions whose real and imaginary parts are continuous there is the
// difference of their integrals: both integrals exist, and the integral of the
// difference is the difference of the integrals.
var ComplexIntegralSub = complexIntegralSubThm{family.Add(registry.ProofEntry{
	Name: "ComplexIntegralSub",
	Key:  "prop_ca15f61cd9c4968c",
	Build: family.Theorem(Statement{
		Binders: "∀f g:(real → complex). ∀a b:real.",
		Hypotheses: []string{
			"a ≤ b",
			"real_continuous_on(⟦a, b⟧, λt:real. re(f(t)))",
			"real_continuous_on(⟦a, b⟧, λt:real. im(f(t)))",
			"real_continuous_on(⟦a, b⟧, λt:real. re(g(t)))",
			"real_continuous_on(⟦a, b⟧, λt:real. im(g(t)))",
		},
		Conclusion: "complex_integral(λt:real. f(t) - g(t), a, b) = " +
			"complex_integral(f, a, b) - complex_integral(g, a, b)",
	}, func(
		arg *Argument,
		f, g *Arrow[Real, Complex],
		a, b *Expr[Real],
		ordered, fRe, fIm, gRe, gIm Fact,
	) {
		I, fIntegral := arg.ObtainAs[Complex](
			"f has an integral I over [a, b]",
			"∃I:complex. complex_has_integral(f, a, b, I)",
			By(ordered, fRe, fIm, At(path_integral.ComplexContinuousIntegrable, f, a, b)),
			Named("I"))
		J, gIntegral := arg.ObtainAs[Complex](
			"and g an integral J",
			"∃J:complex. complex_has_integral(g, a, b, J)",
			By(ordered, gRe, gIm, At(path_integral.ComplexContinuousIntegrable, g, a, b)),
			Named("J"))
		difference := arg.Have(
			"so f − g has the integral I − J",
			"complex_has_integral(λt:real. f(t) - g(t), a, b, I - J)",
			By(fIntegral, gIntegral, At(path_integral.ComplexHasIntegralSub, f, g, a, b, I, J)))
		arg.Show(
			"each integral is the value it has",
			By(
				fIntegral,
				gIntegral,
				difference,
				At(path_integral.ComplexHasIntegralValue, f, a, b, I),
				At(path_integral.ComplexHasIntegralValue, g, a, b, J),
				At(
					path_integral.ComplexHasIntegralValue,
					arg.TermAs[Fun[Real, Complex]]("λt:real. f(t) - g(t)"),
					a,
					b,
					arg.TermAs[Complex]("I - J"))))
	}),
})}

// ComplexExpIntervalIntegral — for c ≠ 0 the integral of t ↦ exp(t·c) over
// [a, b] is (exp(b·c) − exp(a·c))/c: by the chain rule along the line t ↦ t·c,
// t ↦ exp(t·c)/c is a primitive, and the fundamental theorem of calculus
// applies to its continuous parts.
var ComplexExpIntervalIntegral = complexExpIntervalIntegralThm{family.Add(registry.ProofEntry{
	Name: "ComplexExpIntervalIntegral",
	Key:  "prop_4fd138847f5baee4",
	Build: family.Theorem(Statement{
		Binders:    "∀c:complex. ∀a b:real.",
		Hypotheses: []string{"c ≠ &0", "a ≤ b"},
		Conclusion: "complex_integral(«line», a, b) = complex_inv(c) * («line»(b) - «line»(a))",
		Abbrev: Abbrev{
			{Name: "line", Text: "λt:real. exp(complex_of_real(t) * c)"},
			{Name: "primitive", Text: "λt:real. complex_inv(c) * exp(complex_of_real(t) * c)"},
			{Name: "scaledExp", Text: "λz:complex. complex_inv(c) * exp(z)"},
		},
	}, func(arg *Argument, c *Expr[Complex], a, b *Expr[Real], cNonzero, ordered Fact) {
		line := arg.TermAs[Fun[Real, Complex]]("«line»")
		primitive := arg.TermAs[Fun[Real, Complex]]("«primitive»")
		interval := arg.TermAs[Set[Real]]("⟦a, b⟧")
		zero := arg.TermAs[Complex]("complex_of_real(&0)")
		derivative := arg.Have(
			"t ↦ exp(t·c)/c has derivative exp(t·c) at every t",
			"∀t:real. path_derivative_at(«primitive», t, «line»(t))",
			Derive(func(d *Argument) {
				t := d.FixAs[Real]("t")
				segment := d.Have(
					"the segment from 0 to c is the line u ↦ u·c",
					"segment_path(&0, c) = λu:real. complex_of_real(u) * c",
					Funext(),
					d.ForEach(func(u *Expr[Real]) Action {
						return ByArith(At(path_integral.SegmentPathDef, zero, c))
					}))
				speed := d.Have(
					"so the line moves with speed c",
					"path_derivative_at(λu:real. complex_of_real(u) * c, t, c)",
					ByArith(Normalized, segment, At(path_integral.SegmentPathDerivative, zero, c, t)))
				scaled := d.Have(
					"z ↦ exp(z)/c is its own derivative at t·c",
					"complex_derivative_at(«scaledExp», complex_of_real(t) * c, «scaledExp»(complex_of_real(t) * c))",
					By(
						At(complex_power_series.ExpDerivative, d.TermAs[Complex]("complex_of_real(t) * c")),
						At(
							complex_derivative.DerivativeScale,
							d.TermAs[Fun[Complex, Complex]]("complex_exp"),
							d.TermAs[Complex]("complex_of_real(t) * c"),
							d.TermAs[Complex]("«line»(t)"),
							d.TermAs[Complex]("complex_inv(c)"))))
				cancel := d.Have(
					"(exp(t·c)/c)·c is exp(t·c), as c is not zero",
					"«scaledExp»(complex_of_real(t) * c) * c = «line»(t)",
					ByArith(cNonzero))
				chain := d.Have(
					"by the chain rule along the line the primitive has derivative (exp(t·c)/c)·c",
					"path_derivative_at(«primitive», t, «scaledExp»(complex_of_real(t) * c) * c)",
					By(
						scaled,
						speed,
						At(
							path_integral.PathDerivativeCompose,
							d.TermAs[Fun[Complex, Complex]]("«scaledExp»"),
							d.TermAs[Fun[Real, Complex]]("λu:real. complex_of_real(u) * c"),
							t,
							d.TermAs[Complex]("«scaledExp»(complex_of_real(t) * c)"),
							c)))
				d.Show(
					"which is exp(t·c)",
					By(cancel, chain))
			}))
		primitiveContinuous := arg.Have(
			"so the parts of the primitive are continuous on [a, b]",
			"real_continuous_on(⟦a, b⟧, λt:real. re(«scaledExp»(complex_of_real(t) * c))) ∧ "+
				"real_continuous_on(⟦a, b⟧, λt:real. im(«scaledExp»(complex_of_real(t) * c)))",
			By(derivative, At(path_integral.PathDerivativeContinuousOn, primitive, line, interval)))
		lineContinuous := arg.Have(
			"the parts of t ↦ exp(t·c) are continuous on the line",
			"real_continuous_on(𝕌, λt:real. re(«line»(t))) ∧ real_continuous_on(𝕌, λt:real. im(«line»(t)))",
			By(At(lattice_poisson.ExpLineContinuous, c)))
		intervalContinuous := arg.Have(
			"hence on [a, b]",
			"real_continuous_on(⟦a, b⟧, λt:real. re(«line»(t))) ∧ "+
				"real_continuous_on(⟦a, b⟧, λt:real. im(«line»(t)))",
			By(
				lineContinuous,
				At(
					real_continuous.ContinuousOnSubset,
					arg.TermAs[Fun[Real, Real]]("λt:real. re(«line»(t))"),
					arg.TermAs[Set[Real]]("𝕌"),
					interval),
				At(
					real_continuous.ContinuousOnSubset,
					arg.TermAs[Fun[Real, Real]]("λt:real. im(«line»(t))"),
					arg.TermAs[Set[Real]]("𝕌"),
					interval),
				set_order.SubsetUniv))
		I, hasIntegral := arg.ObtainAs[Complex](
			"so t ↦ exp(t·c) has an integral I over [a, b]",
			"∃I:complex. complex_has_integral(«line», a, b, I)",
			By(ordered, intervalContinuous, At(path_integral.ComplexContinuousIntegrable, line, a, b)),
			Named("I"))
		value := arg.Have(
			"the integral is I",
			"complex_integral(«line», a, b) = I",
			By(hasIntegral, At(path_integral.ComplexHasIntegralValue, line, a, b, I)))
		increment := arg.Have(
			"by the fundamental theorem of calculus I is the increment of the primitive",
			"I = «scaledExp»(complex_of_real(b) * c) - «scaledExp»(complex_of_real(a) * c)",
			By(
				derivative,
				primitiveContinuous,
				hasIntegral,
				At(path_integral.ComplexNewtonLeibniz, primitive, line, a, b, I)))
		arg.Show(
			"so the integral is (exp(b·c) − exp(a·c))/c",
			ByArith(Normalized, increment, value))
	}),
})}

// ExpNegativeMultiplesTendToZero — for re z > 0 the exponentials exp(−n·z)
// tend to 0: their modulus is exp(−n·re z), which falls below ε as soon as
// n·re z exceeds 1/ε, because exp(x) ≥ 1 + x.
var ExpNegativeMultiplesTendToZero = expNegativeMultiplesTendToZeroThm{family.Add(registry.ProofEntry{
	Name: "ExpNegativeMultiplesTendToZero",
	Key:  "prop_e7daf7c5cdddc4a",
	Build: family.Theorem(Statement{
		Binders:    "∀z:complex.",
		Hypotheses: []string{"&0 < re(z)"},
		Conclusion: "(λn:num. exp(-&n * z)) ⟶ complex_of_real(&0)",
	}, func(a *Argument, z *Expr[Complex], positive Fact) {
		a.Do(Unfold(complex_topology.ComplexConvergesToDef))
		eps := a.FixAs[Real]("ε")
		epsPositive := a.Assume()
		N, archimedean := a.ObtainAs[Nat](
			"by the Archimedean property some N has N·re z > 1/ε",
			"∃N:num. &1 / ε < &N * re(z)",
			By(positive, At(real_archimedean.Archimedean, a.TermAs[Real]("re(z)"), a.TermAs[Real]("&1 / ε"))),
			Named("N"))
		a.Take(N)
		a.FixAs[Nat]("n")
		beyond := a.Assume()
		large := a.Have(
			"so does every n ≥ N",
			"&1 / ε < &n * re(z)",
			ByArith(archimedean, beyond, positive))
		exponential := a.Have(
			"and 1/ε < exp(n·re z), as exp(x) ≥ 1 + x",
			"&1 / ε < exp(&n * re(z))",
			ByArith(large, At(real_exp_log.ExpTangent, a.TermAs[Real]("&n * re(z)"))))
		scaled := a.Have(
			"so 1 < ε·exp(n·re z)",
			"&1 < ε * exp(&n * re(z))",
			ByArith(exponential, epsPositive))
		inverse := a.Have(
			"exp(n·re z) is positive with inverse exp(−n·re z)",
			"&0 < exp(&n * re(z)) ∧ exp(-(&n * re(z))) * exp(&n * re(z)) = &1",
			ByArith(
				At(real_exp_log.ExpPositive, a.TermAs[Real]("&n * re(z)")),
				At(real_exp_log.ExpAdd, a.TermAs[Real]("-(&n * re(z))"), a.TermAs[Real]("&n * re(z)")),
				real_exp_log.ExpZero))
		small := a.Have(
			"hence exp(−n·re z) < ε",
			"exp(-(&n * re(z))) < ε",
			ByArith(
				scaled,
				inverse,
				At(
					real_order_ring.LessThanCancelMulRight,
					a.TermAs[Real]("exp(-(&n * re(z)))"),
					eps,
					a.TermAs[Real]("exp(&n * re(z))"))))
		realPart := a.Have(
			"the real part of −n·z is −n·re z",
			"re(-complex_of_real(&n) * z) = -(&n * re(z))",
			ByArith(
				At(complex_field.PartsMul, a.TermAs[Complex]("-complex_of_real(&n)"), z),
				complex_field.PartsNeg,
				complex_field.PartsOfReal))
		modulus := a.Have(
			"so |exp(−n·z)| = exp(−n·re z)",
			"|exp(-complex_of_real(&n) * z)| = exp(-(&n * re(z)))",
			By(realPart, At(complex_power_series.AbsExp, a.TermAs[Complex]("-complex_of_real(&n) * z"))))
		a.Show(
			"which is below ε",
			ByArith(Normalized, modulus, small))
	}),
})}

// ZeroModeLineIntegral — for re z, re w > 0 the difference of the two zero
// modes, exp(t⁻·z) − exp(t⁻·w) with t⁻ = (t − |t|)/2 the negative part of t,
// is integrable on the line with integral 1/z − 1/w. It vanishes for t ≥ 0 and
// is dominated by a multiple of 1/(1 + t²); its integral over [−n, n] is
// (1 − exp(−n·z))/z − (1 − exp(−n·w))/w, which tends to 1/z − 1/w.
var ZeroModeLineIntegral = zeroModeLineIntegralThm{family.Add(registry.ProofEntry{
	Name: "ZeroModeLineIntegral",
	Key:  "prop_3378a16d650edabd",
	Build: family.Sections(Statement{
		Binders:    "∀z w:complex.",
		Hypotheses: []string{"&0 < re(z)", "&0 < re(w)"},
		Conclusion: "complex_integrable({x:num → real | vec⟨1⟩(&0, x)}, " +
			"    borel_sets(euclidean_topology(1)), " +
			"    product_lebesgue(1), " +
			"    λx:(num → real). «zeroModes»(x(0))) ∧ " +
			"complex_measure_integral({x:num → real | vec⟨1⟩(&0, x)}, " +
			"    borel_sets(euclidean_topology(1)), " +
			"    product_lebesgue(1), " +
			"    λx:(num → real). «zeroModes»(x(0))) = " +
			"complex_inv(z) - complex_inv(w)",
		Abbrev: Abbrev{
			{Name: "negativePart", Text: "λt:real. (t - |t|) / &2"},
			{Name: "zeroModes", Text: "λt:real. " +
				"    exp(complex_of_real(«negativePart»(t)) * z) - exp(complex_of_real(«negativePart»(t)) * w)"},
			{Name: "lebesgueSets", Text: "{U:set(real) | lebesgue_measurable(U)}"},
			{Name: "envelope", Text: "λt:real. " +
				"    (&1 + &4 / re(z) ^ 2 + (&1 + &4 / re(w) ^ 2)) * (λt:real. &1 / (&1 + t ^ 2))(t)"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		// The difference of the zero modes is continuous, measurable, and dominated by a
		// multiple of 1/(1 + t²): it vanishes for t ≥ 0, and for t < 0 each mode is at most
		// exp(−re·|t|) in modulus.
		kernelIntegrable := ctx.Lemma(Statement{
			Binders:    "∀z w:complex.",
			Hypotheses: []string{"&0 < re(z)", "&0 < re(w)"},
			Conclusion: "complex_integrable(𝕌, «lebesgueSets», lebesgue_outer_measure, «zeroModes») ∧ " +
				"complex_measurable(𝕌, borel_sets(real_topology), «zeroModes») ∧ " +
				"real_continuous_on(𝕌, λt:real. re(«zeroModes»(t))) ∧ " +
				"real_continuous_on(𝕌, λt:real. im(«zeroModes»(t)))",
		}, func(a *Argument, z, w *Expr[Complex], zPositive, wPositive Fact) {
			line := a.TermAs[Set[Real]]("𝕌")
			lebesgueSets := a.TermAs[Set[Set[Real]]]("«lebesgueSets»")
			lebesgue := a.Term("lebesgue_outer_measure")
			kernel := a.TermAs[Fun[Real, Complex]]("«zeroModes»")
			reciprocalSquare := a.TermAs[Fun[Real, Real]]("λt:real. &1 / (&1 + t ^ 2)")
			nonpositive := a.Have(
				"the negative part of a nonpositive t is t",
				"∀t:real. t ≤ &0 ⇒ «negativePart»(t) = t",
				ByArith(real_sgn_abs.AbsNegatedIffNonpos))
			nonnegative := a.Have(
				"and of a nonnegative t is zero",
				"∀t:real. &0 ≤ t ⇒ «negativePart»(t) = &0",
				ByArith(real_sgn_abs.AbsFixedIffNonneg))
			difference := a.Have(
				"t − |t| is continuous",
				"real_continuous_on(𝕌, λt:real. t - |t|)",
				By(
					At(real_continuous.ContinuousOnId, line),
					At(real_continuous.ContinuousOnAbs, a.TermAs[Fun[Real, Real]]("λt:real. t"), line),
					At(
						real_continuous.ContinuousOnSub,
						a.TermAs[Fun[Real, Real]]("λt:real. t"),
						a.TermAs[Fun[Real, Real]]("λt:real. |t|"),
						line)))
			negativePart := a.Have(
				"so is the negative part",
				"real_continuous_on(𝕌, «negativePart»)",
				ByArith(
					difference,
					At(real_continuous.ContinuousOnConst, a.TermAs[Real]("&2"), line),
					At(
						real_continuous.ContinuousOnDiv,
						a.TermAs[Fun[Real, Real]]("λt:real. t - |t|"),
						a.TermAs[Fun[Real, Real]]("λt:real. &2"),
						line)))
			modes := a.Have(
				"the parts of each zero mode t ↦ exp(t⁻·v) are continuous",
				"∀v:complex. "+
					"    real_continuous_on(𝕌, λt:real. re((λt:real. exp(&«negativePart»(t) * v))(t))) ∧ "+
					"    real_continuous_on(𝕌, λt:real. im((λt:real. exp(&«negativePart»(t) * v))(t)))",
				Derive(func(b *Argument) {
					b.FixAs[Complex]("v")
					onLine := b.Have(
						"the parts of t ↦ exp(t·v) are continuous",
						"real_continuous_on(𝕌, λt:real. re((λt:real. exp(complex_of_real(t) * v))(t))) ∧ "+
							"real_continuous_on(𝕌, λt:real. im((λt:real. exp(complex_of_real(t) * v))(t)))",
						By(At(lattice_poisson.ExpLineContinuous, b.TermAs[Complex]("v"))))
					b.Show(
						"composed with the continuous negative part",
						By(
							negativePart,
							difference,
							onLine,
							At(
								real_continuous.ContinuousOnCompose,
								b.TermAs[Fun[Real, Real]]("λt:real. re((λt:real. exp(complex_of_real(t) * v))(t))"),
								a.TermAs[Fun[Real, Real]]("«negativePart»"),
								line,
								line),
							At(
								real_continuous.ContinuousOnCompose,
								b.TermAs[Fun[Real, Real]]("λt:real. im((λt:real. exp(complex_of_real(t) * v))(t))"),
								a.TermAs[Fun[Real, Real]]("«negativePart»"),
								line,
								line),
							functions.ComposeApply,
							set_basic.InUniv))
				}))
			realPart := a.Have(
				"the real part of the difference is the difference of the real parts",
				"(λt:real. re(«zeroModes»(t))) = "+
					"λt:real. "+
					"    (λt:real. re((λt:real. exp(complex_of_real(«negativePart»(t)) * z))(t)))(t) - "+
					"    (λt:real. re((λt:real. exp(complex_of_real(«negativePart»(t)) * w))(t)))(t)",
				Funext(),
				a.ForEach(func(t *Expr[Real]) Action { return By(complex_field.PartsSub) }))
			imaginaryPart := a.Have(
				"and the imaginary part the difference of the imaginary parts",
				"(λt:real. im(«zeroModes»(t))) = "+
					"λt:real. "+
					"    (λt:real. im((λt:real. exp(complex_of_real(«negativePart»(t)) * z))(t)))(t) - "+
					"    (λt:real. im((λt:real. exp(complex_of_real(«negativePart»(t)) * w))(t)))(t)",
				Funext(),
				a.ForEach(func(t *Expr[Real]) Action { return By(complex_field.PartsSub) }))
			continuous := a.Have(
				"so the parts of the difference are continuous",
				"real_continuous_on(𝕌, λt:real. re(«zeroModes»(t))) ∧ "+
					"real_continuous_on(𝕌, λt:real. im(«zeroModes»(t)))",
				By(
					modes,
					imaginaryPart,
					realPart,
					At(
						real_continuous.ContinuousOnSub,
						a.TermAs[Fun[Real, Real]](
							"λt:real. re((λt:real. exp(complex_of_real(«negativePart»(t)) * z))(t))"),
						a.TermAs[Fun[Real, Real]](
							"λt:real. re((λt:real. exp(complex_of_real(«negativePart»(t)) * w))(t))"),
						line),
					At(
						real_continuous.ContinuousOnSub,
						a.TermAs[Fun[Real, Real]](
							"λt:real. im((λt:real. exp(complex_of_real(«negativePart»(t)) * z))(t))"),
						a.TermAs[Fun[Real, Real]](
							"λt:real. im((λt:real. exp(complex_of_real(«negativePart»(t)) * w))(t))"),
						line)))
			measurable := a.Have(
				"a continuous function is measurable, for the Borel and the Lebesgue sets",
				"complex_measurable(𝕌, borel_sets(real_topology), «zeroModes») ∧ "+
					"complex_measurable(𝕌, «lebesgueSets», «zeroModes»)",
				By(continuous, At(complex_measure_integral.ComplexContinuousMeasurable, kernel)))
			measure := a.Have(
				"Lebesgue measure on the line",
				"measure_on(𝕌, «lebesgueSets», lebesgue_outer_measure)",
				By(lebesgue_measure.LebesgueMeasureOn))
			arctan := a.Have(
				"1/(1 + t²) is integrable on the line, with integral π",
				"real_integrable(𝕌, «lebesgueSets», lebesgue_outer_measure, λt:real. &1 / (&1 + t ^ 2))",
				By(
					lebesgue_riemann.ArctanIntegral,
					At(lebesgue_integral.LebesgueHasIntegralIff, reciprocalSquare, a.TermAs[Real]("π"))))
			envelopeIntegrable := a.Have(
				"so is the envelope, a multiple of it",
				"real_integrable(𝕌, «lebesgueSets», lebesgue_outer_measure, «envelope»)",
				By(
					measure,
					arctan,
					At(
						measure_integral.IntegrableScale.Inst[Real](),
						line,
						lebesgueSets,
						lebesgue,
						reciprocalSquare,
						a.TermAs[Real]("&1 + &4 / re(z) ^ 2 + (&1 + &4 / re(w) ^ 2)"))))
			bounded := a.Have(
				"the envelope bounds the difference at every point",
				"∀t:real. |«zeroModes»(t)| ≤ «envelope»(t)",
				Derive(func(b *Argument) {
					t := b.FixAs[Real]("t")
					envelopePositive := b.Have(
						"the envelope's coefficient and 1/(1 + t²) are positive",
						"&0 < &1 + &4 / re(z) ^ 2 + (&1 + &4 / re(w) ^ 2) ∧ &0 < (λt:real. &1 / (&1 + t ^ 2))(t)",
						ByArith(zPositive, wPositive))
					b.Cases(b.Term("&0 ≤ t"))
					b.When(
						"for t ≥ 0 the two modes agree",
						func(c *Argument, tNonnegative Fact) {
							vanishing := c.Have(
								"both modes are exp(0) there, so the difference is zero",
								"exp(complex_of_real(«negativePart»(t)) * z) - exp(complex_of_real(«negativePart»(t)) * w) = "+
									"complex_of_real(&0)",
								ByArith(nonnegative, tNonnegative, complex_exp.ExpZero))
							c.Show(
								"and zero is below the positive envelope",
								ByArith(
									vanishing,
									envelopePositive,
									At(complex_abs.AbsOfReal, c.TermAs[Real]("&0")),
									real_sgn_abs.AbsOfZero))
						})
					b.Otherwise(
						"for t < 0 each mode decays like exp(−re·|t|)",
						func(c *Argument, tNegative Fact) {
							negative := c.Have(
								"the negative part of t is −|t|",
								"«negativePart»(t) = -|t|",
								ByArith(
									tNegative,
									nonpositive,
									real_order_ring.NotLessThan,
									At(real_sgn_abs.AbsNegatedIffNonpos, t)))
							zExponent := c.Have(
								"the real part of the z-exponent is −re z·|t|",
								"re(complex_of_real(«negativePart»(t)) * z) = -(re(z) * |t|)",
								ByArith(
									negative,
									At(complex_field.PartsMul, c.TermAs[Complex]("complex_of_real(«negativePart»(t))"), z),
									complex_field.PartsOfReal))
							zModulus := c.Have(
								"so the z-mode has modulus exp(−re z·|t|)",
								"|exp(complex_of_real(«negativePart»(t)) * z)| = exp(-(re(z) * |t|))",
								By(
									zExponent,
									At(
										complex_power_series.AbsExp,
										c.TermAs[Complex]("complex_of_real(«negativePart»(t)) * z"))))
							zBound := c.Have(
								"which is at most (1 + 4/re(z)²)/(1 + t²)",
								"exp(-(re(z) * |t|)) ≤ (&1 + &4 / re(z) ^ 2) / (&1 + t ^ 2)",
								By(zPositive, At(ExponentialDecayCauchyBound, c.TermAs[Real]("re(z)"), t)))
							wExponent := c.Have(
								"the real part of the w-exponent is −re w·|t|",
								"re(complex_of_real(«negativePart»(t)) * w) = -(re(w) * |t|)",
								ByArith(
									negative,
									At(complex_field.PartsMul, c.TermAs[Complex]("complex_of_real(«negativePart»(t))"), w),
									complex_field.PartsOfReal))
							wModulus := c.Have(
								"so the w-mode has modulus exp(−re w·|t|)",
								"|exp(complex_of_real(«negativePart»(t)) * w)| = exp(-(re(w) * |t|))",
								By(
									wExponent,
									At(
										complex_power_series.AbsExp,
										c.TermAs[Complex]("complex_of_real(«negativePart»(t)) * w"))))
							wBound := c.Have(
								"which is at most (1 + 4/re(w)²)/(1 + t²)",
								"exp(-(re(w) * |t|)) ≤ (&1 + &4 / re(w) ^ 2) / (&1 + t ^ 2)",
								By(wPositive, At(ExponentialDecayCauchyBound, c.TermAs[Real]("re(w)"), t)))
							triangle := c.Have(
								"by the triangle inequality the difference is at most the sum of the moduli",
								"|«zeroModes»(t)| ≤ "+
									"|exp(complex_of_real(«negativePart»(t)) * z)| + |exp(complex_of_real(«negativePart»(t)) * w)|",
								By(
									At(
										complex_abs.AbsTriangle,
										c.TermAs[Complex]("exp(complex_of_real(«negativePart»(t)) * z)"),
										c.TermAs[Complex]("-exp(complex_of_real(«negativePart»(t)) * w)")),
									At(complex_abs.AbsNeg, c.TermAs[Complex]("exp(complex_of_real(«negativePart»(t)) * w)")),
									complex_field.ComplexSubDef))
							c.Show(
								"so the difference is at most the envelope",
								ByArith(Normalized, wModulus, zModulus, triangle, wBound, zBound, zPositive, wPositive))
						})
				}))
			almostEverywhere := a.Have(
				"in particular almost everywhere",
				"measure_ae(𝕌, «lebesgueSets», lebesgue_outer_measure, λt:real. |«zeroModes»(t)| ≤ «envelope»(t))",
				By(
					bounded,
					measure,
					At(
						measure_space.AEOfEverywhere.Inst[Real](),
						line,
						lebesgueSets,
						lebesgue,
						a.TermAs[Set[Real]]("λt:real. |«zeroModes»(t)| ≤ «envelope»(t)"))))
			a.Show(
				"a measurable function dominated by an integrable one is integrable",
				By(
					continuous,
					measurable,
					measure,
					almostEverywhere,
					arctan,
					envelopeIntegrable,
					At(
						complex_measure_integral.ComplexIntegrableDominated.Inst[Real](),
						line,
						lebesgueSets,
						lebesgue,
						kernel,
						a.TermAs[Fun[Real, Real]]("«envelope»"))))
		})

		return ctx.Theorem(headline, func(a *Argument, z, w *Expr[Complex], zPositive, wPositive Fact) {
			kernel := a.TermAs[Fun[Real, Complex]]("«zeroModes»")
			integrable := a.Have(
				"the difference of the zero modes is integrable, measurable and continuous",
				"complex_integrable(𝕌, «lebesgueSets», lebesgue_outer_measure, «zeroModes») ∧ "+
					"complex_measurable(𝕌, borel_sets(real_topology), «zeroModes») ∧ "+
					"real_continuous_on(𝕌, λt:real. re(«zeroModes»(t))) ∧ "+
					"real_continuous_on(𝕌, λt:real. im(«zeroModes»(t)))",
				By(zPositive, wPositive, At(kernelIntegrable, z, w)))
			windows := a.Have(
				"its integrals over [−n, n] tend to its integral over the line",
				"(λn:num. complex_integral(«zeroModes», -&n, &n)) ⟶ "+
					"complex_measure_integral(𝕌, «lebesgueSets», lebesgue_outer_measure, «zeroModes»)",
				By(integrable, At(path_integral.WindowIntegralLimit, kernel)))
			nonzero := a.Have(
				"z and w are not zero",
				"z ≠ complex_of_real(&0) ∧ w ≠ complex_of_real(&0)",
				ByArith(zPositive, wPositive, At(complex_field.PartsOfReal, a.TermAs[Real]("&0"))))
			window := a.Have(
				"the integral over [−n, n] is (1 − exp(−n·z))/z − (1 − exp(−n·w))/w",
				"∀n:num. "+
					"    complex_integral(«zeroModes», -&n, &n) = "+
					"    complex_inv(z) * (complex_of_real(&1) - exp(-complex_of_real(&n) * z)) - "+
					"    complex_inv(w) * (complex_of_real(&1) - exp(-complex_of_real(&n) * w))",
				Derive(func(b *Argument) {
					b.FixAs[Nat]("n")
					left := b.TermAs[Real]("-&n")
					origin := b.TermAs[Real]("&0")
					right := b.TermAs[Real]("&n")
					line := b.TermAs[Set[Real]]("𝕌")
					negativeHalf := b.TermAs[Set[Real]]("⟦-&n, &0⟧")
					zLine := b.TermAs[Fun[Real, Complex]]("λt:real. exp(complex_of_real(t) * z)")
					wLine := b.TermAs[Fun[Real, Complex]]("λt:real. exp(complex_of_real(t) * w)")
					ends := b.Have(
						"−n ≤ 0 ≤ n",
						"-&n ≤ &0 ∧ &0 ≤ &n ∧ -&n ≤ &n",
						ByArith(real_order_ring.NumNonneg))
					windowContinuous := b.Have(
						"the parts of the difference are continuous on [−n, n]",
						"real_continuous_on(⟦-&n, &n⟧, λt:real. re(«zeroModes»(t))) ∧ "+
							"real_continuous_on(⟦-&n, &n⟧, λt:real. im(«zeroModes»(t)))",
						By(
							integrable,
							At(
								real_continuous.ContinuousOnSubset,
								b.TermAs[Fun[Real, Real]]("λt:real. re(«zeroModes»(t))"),
								line,
								b.TermAs[Set[Real]]("⟦-&n, &n⟧")),
							At(
								real_continuous.ContinuousOnSubset,
								b.TermAs[Fun[Real, Real]]("λt:real. im(«zeroModes»(t))"),
								line,
								b.TermAs[Set[Real]]("⟦-&n, &n⟧")),
							set_order.SubsetUniv))
					split := b.Have(
						"the integral over [−n, n] splits at 0",
						"complex_integral(«zeroModes», -&n, &0) + complex_integral(«zeroModes», &0, &n) = "+
							"complex_integral(«zeroModes», -&n, &n)",
						ByArith(
							Normalized,
							windowContinuous,
							ends,
							At(path_integral.ComplexIntegralAdditive, kernel, left, right, left, origin, right)))
					nonpositive := b.Have(
						"the negative part of a nonpositive t is t",
						"∀t:real. t ≤ &0 ⇒ «negativePart»(t) = t",
						ByArith(real_sgn_abs.AbsNegatedIffNonpos))
					vanishing := b.Have(
						"the difference vanishes for t ≥ 0, where both modes are exp(0)",
						"∀t:real. &0 ≤ t ⇒ «zeroModes»(t) = complex_of_real(&0)",
						Derive(func(c *Argument) {
							c.FixAs[Real]("t")
							tNonnegative := c.Assume()
							zeroPart := c.Have(
								"the negative part of t is zero",
								"«negativePart»(t) = &0",
								ByArith(tNonnegative, real_sgn_abs.AbsFixedIffNonneg))
							c.Show(
								"so both modes are 1",
								ByArith(zeroPart, complex_exp.ExpZero))
						}))
					unclamped := b.Have(
						"on [−n, 0] the difference is exp(t·z) − exp(t·w)",
						Statement{
							Binders:    "∀t:real.",
							Hypotheses: []string{"min(-&n, &0) ≤ t", "t ≤ max(-&n, &0)"},
							Conclusion: "«zeroModes»(t) = " +
								"(λt:real. exp(complex_of_real(t) * z) - exp(complex_of_real(t) * w))(t)",
						},
						By(nonpositive, ends, real_sup_inf.RealMinDef, real_sup_inf.RealMaxDef))
					negativeIntegral := b.Have(
						"so its integral over [−n, 0] is that of exp(t·z) − exp(t·w)",
						"complex_integral(«zeroModes», -&n, &0) = "+
							"complex_integral(λt:real. exp(complex_of_real(t) * z) - exp(complex_of_real(t) * w), -&n, &0)",
						By(
							unclamped,
							At(
								path_integral.ComplexIntegralCongruence,
								kernel,
								b.TermAs[Fun[Real, Complex]](
									"λt:real. exp(complex_of_real(t) * z) - exp(complex_of_real(t) * w)"),
								left,
								origin)))
					positiveVanishing := b.Have(
						"on [0, n] the difference is zero",
						"∀t:real. min(&0, &n) ≤ t ∧ t ≤ max(&0, &n) ⇒ «zeroModes»(t) = complex_of_real(&0)",
						By(vanishing, ends, real_sup_inf.RealMinDef))
					positiveIntegral := b.Have(
						"so its integral over [0, n] is zero",
						"complex_integral(«zeroModes», &0, &n) = &0",
						ByArith(
							Normalized,
							positiveVanishing,
							ends,
							At(
								path_integral.ComplexIntegralCongruence,
								kernel,
								b.TermAs[Fun[Real, Complex]]("λt:real. complex_of_real(&0)"),
								origin,
								right),
							At(path_integral.ComplexIntegralConst, origin, right, b.TermAs[Complex]("complex_of_real(&0)"))))
					zContinuous := b.Have(
						"the parts of t ↦ exp(t·z) are continuous",
						"real_continuous_on(𝕌, λt:real. re((λt:real. exp(complex_of_real(t) * z))(t))) ∧ "+
							"real_continuous_on(𝕌, λt:real. im((λt:real. exp(complex_of_real(t) * z))(t)))",
						By(At(lattice_poisson.ExpLineContinuous, z)))
					zHalfContinuous := b.Have(
						"hence on [−n, 0]",
						"real_continuous_on(⟦-&n, &0⟧, λt:real. re((λt:real. exp(complex_of_real(t) * z))(t))) ∧ "+
							"real_continuous_on(⟦-&n, &0⟧, λt:real. im((λt:real. exp(complex_of_real(t) * z))(t)))",
						By(
							zContinuous,
							At(
								real_continuous.ContinuousOnSubset,
								b.TermAs[Fun[Real, Real]]("λt:real. re((λt:real. exp(complex_of_real(t) * z))(t))"),
								line,
								negativeHalf),
							At(
								real_continuous.ContinuousOnSubset,
								b.TermAs[Fun[Real, Real]]("λt:real. im((λt:real. exp(complex_of_real(t) * z))(t))"),
								line,
								negativeHalf),
							set_order.SubsetUniv))
					wContinuous := b.Have(
						"the parts of t ↦ exp(t·w) are continuous",
						"real_continuous_on(𝕌, λt:real. re((λt:real. exp(complex_of_real(t) * w))(t))) ∧ "+
							"real_continuous_on(𝕌, λt:real. im((λt:real. exp(complex_of_real(t) * w))(t)))",
						By(At(lattice_poisson.ExpLineContinuous, w)))
					wHalfContinuous := b.Have(
						"hence on [−n, 0]",
						"real_continuous_on(⟦-&n, &0⟧, λt:real. re((λt:real. exp(complex_of_real(t) * w))(t))) ∧ "+
							"real_continuous_on(⟦-&n, &0⟧, λt:real. im((λt:real. exp(complex_of_real(t) * w))(t)))",
						By(
							wContinuous,
							At(
								real_continuous.ContinuousOnSubset,
								b.TermAs[Fun[Real, Real]]("λt:real. re((λt:real. exp(complex_of_real(t) * w))(t))"),
								line,
								negativeHalf),
							At(
								real_continuous.ContinuousOnSubset,
								b.TermAs[Fun[Real, Real]]("λt:real. im((λt:real. exp(complex_of_real(t) * w))(t))"),
								line,
								negativeHalf),
							set_order.SubsetUniv))
					separated := b.Have(
						"the integral of exp(t·z) − exp(t·w) over [−n, 0] is the difference of the two integrals",
						"complex_integral(λt:real. exp(complex_of_real(t) * z) - exp(complex_of_real(t) * w), -&n, &0) = "+
							"complex_integral(λt:real. exp(complex_of_real(t) * z), -&n, &0) - "+
							"complex_integral(λt:real. exp(complex_of_real(t) * w), -&n, &0)",
						By(wHalfContinuous, zHalfContinuous, ends, At(ComplexIntegralSub, zLine, wLine, left, origin)))
					zPrimitive := b.Have(
						"the integral of exp(t·z) over [−n, 0] is (exp(0·z) − exp(−n·z))/z",
						"complex_integral(λt:real. exp(complex_of_real(t) * z), -&n, &0) = "+
							"complex_inv(z) * (exp(complex_of_real(&0) * z) - exp(complex_of_real(-&n) * z))",
						By(nonzero, ends, At(ComplexExpIntervalIntegral, z, left, origin)))
					zAtZero := b.Have(
						"where exp(0·z) = 1",
						"exp(complex_of_real(&0) * z) = complex_of_real(&1)",
						ByArith(complex_exp.ExpZero))
					zAtLeft := b.Have(
						"and exp(−n·z) is spelled with −n as a complex number",
						"exp(complex_of_real(-&n) * z) = exp(-complex_of_real(&n) * z)",
						By(Normalized, At(complex_field.OfRealNeg, right)))
					zIntegral := b.Have(
						"so the integral of exp(t·z) over [−n, 0] is (1 − exp(−n·z))/z",
						"complex_integral(λt:real. exp(complex_of_real(t) * z), -&n, &0) = "+
							"complex_inv(z) * (complex_of_real(&1) - exp(-complex_of_real(&n) * z))",
						By(zAtLeft, zAtZero, zPrimitive, separated))
					wPrimitive := b.Have(
						"the integral of exp(t·w) over [−n, 0] is (exp(0·w) − exp(−n·w))/w",
						"complex_integral(λt:real. exp(complex_of_real(t) * w), -&n, &0) = "+
							"complex_inv(w) * (exp(complex_of_real(&0) * w) - exp(complex_of_real(-&n) * w))",
						By(nonzero, ends, At(ComplexExpIntervalIntegral, w, left, origin)))
					wAtZero := b.Have(
						"where exp(0·w) = 1",
						"exp(complex_of_real(&0) * w) = complex_of_real(&1)",
						ByArith(complex_exp.ExpZero))
					wAtLeft := b.Have(
						"and exp(−n·w) is spelled with −n as a complex number",
						"exp(complex_of_real(-&n) * w) = exp(-complex_of_real(&n) * w)",
						By(Normalized, At(complex_field.OfRealNeg, right)))
					wIntegral := b.Have(
						"so the integral of exp(t·w) over [−n, 0] is (1 − exp(−n·w))/w",
						"complex_integral(λt:real. exp(complex_of_real(t) * w), -&n, &0) = "+
							"complex_inv(w) * (complex_of_real(&1) - exp(-complex_of_real(&n) * w))",
						By(wAtLeft, wAtZero, wPrimitive, zIntegral, separated))
					b.Show(
						"adding the integrals over [−n, 0] and [0, n]",
						ByArith(Normalized, split, wIntegral, zIntegral, separated, negativeIntegral, positiveIntegral))
				}))
			zLimit := a.Have(
				"exp(−n·z) tends to 0",
				"(λn:num. exp(-complex_of_real(&n) * z)) ⟶ complex_of_real(&0)",
				By(zPositive, At(ExpNegativeMultiplesTendToZero, z)))
			zComplement := a.Have(
				"so 1 − exp(−n·z) tends to 1",
				"(λn:num. complex_of_real(&1) - exp(-complex_of_real(&n) * z)) ⟶ complex_of_real(&1)",
				ByArith(
					Normalized,
					zLimit,
					At(complex_topology.LimitConst, a.TermAs[Complex]("complex_of_real(&1)")),
					At(
						complex_topology.LimitSub,
						a.TermAs[Fun[Nat, Complex]]("λn:num. complex_of_real(&1)"),
						a.TermAs[Fun[Nat, Complex]]("λn:num. exp(-complex_of_real(&n) * z)"),
						a.TermAs[Complex]("complex_of_real(&1)"),
						a.TermAs[Complex]("complex_of_real(&0)"))))
			zWindow := a.Have(
				"and (1 − exp(−n·z))/z tends to 1/z",
				"(λn:num. complex_inv(z) * (complex_of_real(&1) - exp(-complex_of_real(&n) * z))) ⟶ complex_inv(z)",
				ByArith(
					Normalized,
					zComplement,
					At(complex_topology.LimitConst, a.TermAs[Complex]("complex_inv(z)")),
					At(
						complex_topology.LimitMul,
						a.TermAs[Fun[Nat, Complex]]("λn:num. complex_inv(z)"),
						a.TermAs[Fun[Nat, Complex]]("λn:num. complex_of_real(&1) - exp(-complex_of_real(&n) * z)"),
						a.TermAs[Complex]("complex_inv(z)"),
						a.TermAs[Complex]("complex_of_real(&1)"))))
			wLimit := a.Have(
				"exp(−n·w) tends to 0",
				"(λn:num. exp(-complex_of_real(&n) * w)) ⟶ complex_of_real(&0)",
				By(wPositive, At(ExpNegativeMultiplesTendToZero, w)))
			wComplement := a.Have(
				"so 1 − exp(−n·w) tends to 1",
				"(λn:num. complex_of_real(&1) - exp(-complex_of_real(&n) * w)) ⟶ complex_of_real(&1)",
				ByArith(
					Normalized,
					wLimit,
					zLimit,
					At(complex_topology.LimitConst, a.TermAs[Complex]("complex_of_real(&1)")),
					At(
						complex_topology.LimitSub,
						a.TermAs[Fun[Nat, Complex]]("λn:num. complex_of_real(&1)"),
						a.TermAs[Fun[Nat, Complex]]("λn:num. exp(-complex_of_real(&n) * w)"),
						a.TermAs[Complex]("complex_of_real(&1)"),
						a.TermAs[Complex]("complex_of_real(&0)"))))
			wWindow := a.Have(
				"and (1 − exp(−n·w))/w tends to 1/w",
				"(λn:num. complex_inv(w) * (complex_of_real(&1) - exp(-complex_of_real(&n) * w))) ⟶ complex_inv(w)",
				ByArith(
					Normalized,
					wComplement,
					zComplement,
					At(complex_topology.LimitConst, a.TermAs[Complex]("complex_inv(w)")),
					At(
						complex_topology.LimitMul,
						a.TermAs[Fun[Nat, Complex]]("λn:num. complex_inv(w)"),
						a.TermAs[Fun[Nat, Complex]]("λn:num. complex_of_real(&1) - exp(-complex_of_real(&n) * w)"),
						a.TermAs[Complex]("complex_inv(w)"),
						a.TermAs[Complex]("complex_of_real(&1)"))))
			windowsLimit := a.Have(
				"so their difference tends to 1/z − 1/w",
				"(λn:num. "+
					"    complex_inv(z) * (complex_of_real(&1) - exp(-complex_of_real(&n) * z)) - "+
					"    complex_inv(w) * (complex_of_real(&1) - exp(-complex_of_real(&n) * w))) ⟶ "+
					"complex_inv(z) - complex_inv(w)",
				By(
					wWindow,
					zWindow,
					At(
						complex_topology.LimitSub,
						a.TermAs[Fun[Nat, Complex]](
							"λn:num. complex_inv(z) * (complex_of_real(&1) - exp(-complex_of_real(&n) * z))"),
						a.TermAs[Fun[Nat, Complex]](
							"λn:num. complex_inv(w) * (complex_of_real(&1) - exp(-complex_of_real(&n) * w))"),
						a.TermAs[Complex]("complex_inv(z)"),
						a.TermAs[Complex]("complex_inv(w)"))))
			windowSequence := a.Have(
				"the window integrals are that difference",
				"(λn:num. complex_integral(«zeroModes», -&n, &n)) = "+
					"λn:num. "+
					"    complex_inv(z) * (complex_of_real(&1) - exp(-complex_of_real(&n) * z)) - "+
					"    complex_inv(w) * (complex_of_real(&1) - exp(-complex_of_real(&n) * w))",
				Funext(),
				a.ForEach(func(n *Expr[Nat]) Action { return By(window) }))
			windowsTend := a.Have(
				"so the window integrals tend to 1/z − 1/w",
				"(λn:num. complex_integral(«zeroModes», -&n, &n)) ⟶ complex_inv(z) - complex_inv(w)",
				By(windowSequence, wWindow, zWindow, windowsLimit, windows))
			lineIntegral := a.Have(
				"a limit is unique, so the integral over the line is 1/z − 1/w",
				"complex_measure_integral(𝕌, «lebesgueSets», lebesgue_outer_measure, «zeroModes») = "+
					"complex_inv(z) - complex_inv(w)",
				By(
					windowSequence,
					windowsTend,
					windows,
					At(
						complex_topology.LimitUnique,
						a.TermAs[Fun[Nat, Complex]]("λn:num. complex_integral(«zeroModes», -&n, &n)"),
						a.TermAs[Complex](
							"complex_measure_integral(𝕌, «lebesgueSets», lebesgue_outer_measure, «zeroModes»)"),
						a.TermAs[Complex]("complex_inv(z) - complex_inv(w)"))))
			a.Show(
				"Lebesgue measure on the line is product Lebesgue measure in dimension one",
				By(lineIntegral, integrable, At(product_coordinates.ProductLebesgueLine, kernel)))
		})
	}),
})}
