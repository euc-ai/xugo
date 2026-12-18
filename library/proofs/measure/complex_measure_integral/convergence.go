// convergence.go — dominated convergence for complex integrals, under
// almost-everywhere convergence and an integrable real bound.

package complex_measure_integral

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_abs"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_field"
	"github.com/euc-ai/xugo/library/proofs/measure/integral_convergence"
	"github.com/euc-ai/xugo/library/proofs/measure/measure_space"
	"github.com/euc-ai/xugo/library/proofs/real/real_sequences"
	"github.com/euc-ai/xugo/library/proofs/real/real_sgn_abs"
	"github.com/euc-ai/xugo/library/registry"
)

// ComplexDominatedConvergenceAE proves integrability and convergence of the
// integrals under real integrable domination and almost-everywhere convergence.
var ComplexDominatedConvergenceAE = complexDominatedConvergenceAEThm{family.Add(registry.ProofEntry{
	Name: "ComplexDominatedConvergenceAE",
	Key:  "prop_c9c84417b3908b1b",
	Build: family.Sections(Statement{
		Binders: "∀Ω:set(A). " +
			"∀S:set(set(A)). " +
			"∀μ:(set(A) → extended_nonneg_real). " +
			"∀f:(num → A → complex). " +
			"∀g:(A → complex). " +
			"∀h:(A → real).",
		Hypotheses: []string{
			"measure_on(Ω, S, μ)",
			"∀n:num. complex_measurable(Ω, S, f(n))",
			"complex_measurable(Ω, S, g)",
			"real_integrable(Ω, S, μ, h)",
			"measure_ae(Ω, S, μ, λx:A. real_converges_to(λn:num. |f(n, x) - g(x)|, &0))",
			"∀n:num. measure_ae(Ω, S, μ, λx:A. |f(n, x)| ≤ h(x))",
		},
		Conclusion: "complex_integrable(Ω, S, μ, g) ∧ " +
			"(∀n:num. complex_integrable(Ω, S, μ, f(n))) ∧ " +
			"real_converges_to( " +
			"    λn:num. |complex_measure_integral(Ω, S, μ, f(n)) - complex_measure_integral(Ω, S, μ, g)|, &0)",
	}, func(ctx *Script, headline string) *GoalStackNode {
		contractionConvergence := ctx.Lemma(Statement{
			Binders: "∀Ω:set(A). " +
				"∀S:set(set(A)). " +
				"∀μ:(set(A) → extended_nonneg_real). " +
				"∀f:(num → A → complex). " +
				"∀g:(A → complex). " +
				"∀h:(A → real). " +
				"∀φ:(complex → real).",
			Hypotheses: []string{
				"measure_on(Ω, S, μ)",
				"∀n:num. real_measurable(Ω, S, λx:A. φ(f(n, x)))",
				"real_measurable(Ω, S, λx:A. φ(g(x)))",
				"real_integrable(Ω, S, μ, h)",
				"measure_ae(Ω, S, μ, λx:A. (λn:num. |f(n, x) - g(x)|) ⟶ &0)",
				"∀n:num. measure_ae(Ω, S, μ, λx:A. |f(n, x)| ≤ h(x))",
				"∀z:complex. |φ(z)| ≤ |z|",
				"∀z w:complex. |φ(z) - φ(w)| ≤ |z - w|",
			},
			Conclusion: "real_integrable(Ω, S, μ, λx:A. φ(g(x))) ∧ " +
				"(∀n:num. real_integrable(Ω, S, μ, λx:A. φ(f(n, x)))) ∧ " +
				"(λn:num. measure_integral(Ω, S, μ, λx:A. φ(f(n, x)))) ⟶ measure_integral(Ω, S, μ, λx:A. φ(g(x)))",
		}, func(
			a *Argument,
			Ω *Expr[Set[A]],
			S *Expr[Set[Set[A]]],
			μ *Arrow[Set[A], ExtendedNonnegReal],
			f *Arrow2[Nat, A, Complex],
			g *Arrow[A, Complex],
			h *Arrow[A, Real],
			φ *Arrow[Complex, Real],
			measure, measurableSequence, measurableLimit, integrableBound, converges, dominates, modulusBound, contraction Fact,
		) {
			pointwiseLimit := a.Have(
				"a contraction preserves the limit at each point",
				"∀x:A. x ∈ Ω ∧ (λn:num. |f(n, x) - g(x)|) ⟶ &0 ⇒ (λn:num. φ(f(n, x))) ⟶ φ(g(x))",
				Derive(func(b *Argument) {
					b.FixAs[A]("x")
					pointwise := b.Assume()
					limit := b.TermAs[Real]("φ(g(x))")
					b.Show(
						"squeeze the distance to the constant limit",
						By(
							contraction,
							pointwise,
							real_sequences.LimitConst.At(limit),
							real_sequences.LimitSqueezeDistance.At(
								b.TermAs[Fun[Nat, Real]]("λn:num. φ(f(n, x))"),
								b.TermAs[Fun[Nat, Real]]("λn:num. φ(g(x))"),
								b.TermAs[Fun[Nat, Real]]("λn:num. |f(n, x) - g(x)|"),
								limit)))
				}),
			)
			contractedLimit := a.Have(
				"the contracted sequence converges almost everywhere",
				"measure_ae(Ω, S, μ, λx:A. (λn:num. φ(f(n, x))) ⟶ φ(g(x)))",
				By(
					pointwiseLimit,
					converges,
					measure_space.AEMono.At(
						Ω, S, μ,
						a.TermAs[Set[A]]("λx:A. (λn:num. |f(n, x) - g(x)|) ⟶ &0"),
						a.TermAs[Set[A]]("λx:A. (λn:num. φ(f(n, x))) ⟶ φ(g(x))"))),
			)
			contractedDomination := a.Have(
				"the same function dominates each contracted term almost everywhere",
				"∀n:num. measure_ae(Ω, S, μ, λx:A. |φ(f(n, x))| ≤ h(x))",
				Derive(func(b *Argument) {
					n := b.FixAs[Nat]("n")
					pointwiseBound := b.Have(
						"the contracted magnitude is bounded by the original modulus",
						"∀x:A. x ∈ Ω ∧ |f(n, x)| ≤ h(x) ⇒ |φ(f(n, x))| ≤ h(x)",
						Derive(func(c *Argument) {
							c.FixAs[A]("x")
							bound := c.Assume()
							c.Show(
								"compare the two magnitudes",
								ByArith(Normalized, bound, modulusBound.At(c.TermAs[Complex]("f(n, x)"))))
						}),
					)
					b.Show(
						"the domination passes to the contracted term",
						By(
							pointwiseBound,
							dominates.At(n),
							measure_space.AEMono.At(
								Ω, S, μ,
								b.TermAs[Set[A]]("λx:A. |f(n, x)| ≤ h(x)"),
								b.TermAs[Set[A]]("λx:A. |φ(f(n, x))| ≤ h(x)"))),
					)
				}),
			)
			a.Show(
				"apply real dominated convergence",
				By(
					measure,
					measurableSequence,
					measurableLimit,
					integrableBound,
					contractedLimit,
					contractedDomination,
					integral_convergence.DominatedConvergenceAE.At(
						Ω, S, μ,
						a.TermAs[Fun2[Nat, A, Real]]("λn:num. λx:A. φ(f(n, x))"),
						a.TermAs[Fun[A, Real]]("λx:A. φ(g(x))"),
						h)),
			)
		})

		modulusConvergence := ctx.Lemma(Statement{
			Binders: "∀v:(num → complex). ∀w:complex.",
			Hypotheses: []string{
				"(λn:num. re(v(n))) ⟶ re(w)",
				"(λn:num. im(v(n))) ⟶ im(w)",
			},
			Conclusion: "(λn:num. |v(n) - w|) ⟶ &0",
		}, func(a *Argument, v *Arrow[Nat, Complex], w *Expr[Complex], realLimit, imaginaryLimit Fact) {
			a.Do(Simp(Fwd(real_sequences.RealConvergesToDef)))
			a.FixAs[Real]("ε")
			positive := a.Assume()
			half := a.Have(
				"half the tolerance is positive",
				"&0 < ε / &2",
				ByArith(Normalized, positive))
			N, tail := a.ObtainAs[Nat](
				"find one tail where both parts are within half the tolerance",
				"∃N:num. ∀n:num. N ≤ n ⇒ |re(v(n)) - re(w)| < ε / &2 ∧ |im(v(n)) - im(w)| < ε / &2",
				By(
					half,
					realLimit,
					imaginaryLimit,
					real_sequences.LimitCommonIndex.At(
						a.TermAs[Fun[Nat, Real]]("λn:num. re(v(n))"),
						a.TermAs[Fun[Nat, Real]]("λn:num. im(v(n))"),
						a.TermAs[Real]("re(w)"),
						a.TermAs[Real]("im(w)"),
						a.TermAs[Real]("ε / &2"))),
			)
			a.Take(N)
			n := a.FixAs[Nat]("n")
			after := a.Assume()
			difference := a.TermAs[Complex]("v(n) - w")
			a.Show(
				"bound the modulus by the sum of the two magnitudes",
				ByArith(
					Normalized,
					after,
					tail.At(n),
					complex_field.PartsSub.At(v.Apply(n), w),
					complex_abs.AbsLeParts.At(difference),
					complex_abs.AbsNonneg.At(difference)),
			)
		})

		return ctx.Theorem(headline, func(
			a *Argument,
			Ω *Expr[Set[A]],
			S *Expr[Set[Set[A]]],
			μ *Arrow[Set[A], ExtendedNonnegReal],
			f *Arrow2[Nat, A, Complex],
			g *Arrow[A, Complex],
			h *Arrow[A, Real],
			measure, measurableSequence, measurableLimit, integrableBound, converges, dominates Fact,
		) {
			sigma := measure_space.MeasureSigmaAlgebra.Read(measure)
			modulusMeasurable := a.Have(
				"the moduli of the sequence and limit are measurable",
				"(∀n:num. real_measurable(Ω, S, λx:A. |f(n, x)|)) ∧ real_measurable(Ω, S, λx:A. |g(x)|)",
				By(measurableSequence, sigma, measurableLimit, ComplexMeasurableAbs),
			)
			modulusBounds := a.Have(
				"the modulus is a contraction and preserves magnitude",
				"(∀z:complex. |complex_abs(z)| ≤ |z|) ∧ (∀z w:complex. ||z| - |w|| ≤ |z - w|)",
				ByArith(Normalized, real_sgn_abs.AbsIdempotent, complex_abs.AbsTriangleReverse),
			)
			modulusIntegrable := a.Have(
				"the moduli of the sequence and limit are integrable",
				"real_integrable(Ω, S, μ, λx:A. |g(x)|) ∧ (∀n:num. real_integrable(Ω, S, μ, λx:A. |f(n, x)|))",
				By(
					measure,
					modulusMeasurable,
					integrableBound,
					converges,
					dominates,
					modulusBounds,
					At(contractionConvergence, Ω, S, μ, f, g, h, a.TermAs[Fun[Complex, Real]]("λz:complex. |z|"))),
			)
			complexIntegrable := a.Have(
				"the sequence and limit are complex integrable",
				"complex_integrable(Ω, S, μ, g) ∧ (∀n:num. complex_integrable(Ω, S, μ, f(n)))",
				By(measurableSequence, modulusIntegrable, measurableLimit, ComplexIntegrableDef),
			)
			realMeasurable := a.Have(
				"the real parts of the sequence and limit are measurable",
				"(∀n:num. real_measurable(Ω, S, λx:A. re(f(n, x)))) ∧ real_measurable(Ω, S, λx:A. re(g(x)))",
				By(measurableSequence, measurableLimit, ComplexMeasurableDef),
			)
			realBounds := a.Have(
				"the real part is a contraction bounded by the modulus",
				"(∀z:complex. |re(z)| ≤ |z|) ∧ (∀z w:complex. |re(z) - re(w)| ≤ |z - w|)",
				SplitConj(
					Case(
						"the real magnitude is bounded by the modulus",
						Cite(complex_abs.ReLessEqAbs)),
					Case(
						"compare the real part of the difference with its modulus",
						Derive(func(b *Argument) {
							z := b.FixAs[Complex]("z")
							w := b.FixAs[Complex]("w")
							b.Show(
								"the real part contracts distances",
								By(
									Normalized,
									complex_field.PartsSub.At(z, w),
									complex_abs.ReLessEqAbs.At(b.TermAs[Complex]("z - w"))))
						})),
				),
			)
			realLimit := a.Have(
				"the integrals of the real parts converge",
				"(λn:num. measure_integral(Ω, S, μ, λx:A. re(f(n, x)))) ⟶ "+
					"measure_integral(Ω, S, μ, λx:A. re(g(x)))",
				By(
					measure,
					realMeasurable,
					integrableBound,
					converges,
					dominates,
					realBounds,
					At(contractionConvergence, Ω, S, μ, f, g, h, a.TermAs[Fun[Complex, Real]]("λz:complex. re(z)"))),
			)
			imaginaryMeasurable := a.Have(
				"the imaginary parts of the sequence and limit are measurable",
				"(∀n:num. real_measurable(Ω, S, λx:A. im(f(n, x)))) ∧ real_measurable(Ω, S, λx:A. im(g(x)))",
				By(measurableSequence, measurableLimit, ComplexMeasurableDef),
			)
			imaginaryBounds := a.Have(
				"the imaginary part is a contraction bounded by the modulus",
				"(∀z:complex. |im(z)| ≤ |z|) ∧ (∀z w:complex. |im(z) - im(w)| ≤ |z - w|)",
				SplitConj(
					Case(
						"the imaginary magnitude is bounded by the modulus",
						Cite(complex_abs.ImLessEqAbs)),
					Case(
						"compare the imaginary part of the difference with its modulus",
						Derive(func(b *Argument) {
							z := b.FixAs[Complex]("z")
							w := b.FixAs[Complex]("w")
							b.Show(
								"the imaginary part contracts distances",
								By(
									Normalized,
									complex_field.PartsSub.At(z, w),
									complex_abs.ImLessEqAbs.At(b.TermAs[Complex]("z - w"))))
						})),
				),
			)
			imaginaryLimit := a.Have(
				"the integrals of the imaginary parts converge",
				"(λn:num. measure_integral(Ω, S, μ, λx:A. im(f(n, x)))) ⟶ "+
					"measure_integral(Ω, S, μ, λx:A. im(g(x)))",
				By(
					measure,
					imaginaryMeasurable,
					integrableBound,
					converges,
					dominates,
					imaginaryBounds,
					At(contractionConvergence, Ω, S, μ, f, g, h, a.TermAs[Fun[Complex, Real]]("λz:complex. im(z)"))),
			)
			componentLimits := a.Have(
				"both parts of the complex integrals converge",
				"(λn:num. re(complex_measure_integral(Ω, S, μ, f(n)))) ⟶ "+
					"re(complex_measure_integral(Ω, S, μ, g)) ∧ "+
					"(λn:num. im(complex_measure_integral(Ω, S, μ, f(n)))) ⟶ im(complex_measure_integral(Ω, S, μ, g))",
				Simp(Fwd(ComplexIntegralParts)),
				By(realLimit, imaginaryLimit),
			)
			complexLimit := a.Have(
				"the distance between the complex integrals tends to zero",
				"(λn:num. |complex_measure_integral(Ω, S, μ, f(n)) - complex_measure_integral(Ω, S, μ, g)|) ⟶ &0",
				By(
					componentLimits,
					At(
						modulusConvergence,
						a.TermAs[Fun[Nat, Complex]]("λn:num. complex_measure_integral(Ω, S, μ, f(n))"),
						a.TermAs[Complex]("complex_measure_integral(Ω, S, μ, g)"))),
			)
			a.Show(
				"combine integrability and convergence",
				By(complexIntegrable, complexLimit))
		})
	}),
})}
