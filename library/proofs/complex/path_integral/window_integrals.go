// window_integrals.go — the integral of a complex function over the windows
// [−n, n] against its Lebesgue integral over the line: for an integrable
// function with continuous parts, the window integrals converge to the
// Lebesgue integral.

package path_integral

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_abs"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_field"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_topology"
	"github.com/euc-ai/xugo/library/proofs/measure/complex_measure_integral"
	"github.com/euc-ai/xugo/library/proofs/measure/measure_integral"
	"github.com/euc-ai/xugo/library/proofs/measure/measure_space"
	"github.com/euc-ai/xugo/library/proofs/real/extended_nonneg_real"
	"github.com/euc-ai/xugo/library/proofs/real/lebesgue_integral"
	"github.com/euc-ai/xugo/library/proofs/real/lebesgue_measure"
	"github.com/euc-ai/xugo/library/proofs/real/lebesgue_riemann"
	"github.com/euc-ai/xugo/library/proofs/real/real_archimedean"
	"github.com/euc-ai/xugo/library/proofs/real/real_continuous"
	"github.com/euc-ai/xugo/library/proofs/real/real_integral"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_sequences"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/registry"
)

// WindowIntegralLimit — the integrals over the windows [−n, n] of an
// integrable function on the line with continuous real and imaginary parts
// converge to its integral. On each window the truncated parts are Riemann
// integrable with the window integrals as their Lebesgue integrals
// (LebesgueIntegralInterval); the truncations converge to the function at
// every point, inside the bound |f|, so dominated convergence carries the
// window integrals to the whole one.
var WindowIntegralLimit = windowIntegralLimitThm{family.Add(registry.ProofEntry{
	Name: "WindowIntegralLimit",
	Key:  "prop_c7436da57884be15",
	Build: family.Sections(Statement{
		Binders: "∀f:(real → complex).",
		Hypotheses: []string{
			"complex_integrable(𝕌, «lebesgueSets», lebesgue_outer_measure, f)",
			"real_continuous_on(𝕌, λx:real. re(f(x)))",
			"real_continuous_on(𝕌, λx:real. im(f(x)))",
		},
		Conclusion: "(λn:num. complex_integral(f, -&n, &n)) ⟶ " +
			"complex_measure_integral(𝕌, «lebesgueSets», lebesgue_outer_measure, f)",
		Abbrev: Abbrev{
			{Name: "lebesgueSets", Text: "{s:set(real) | lebesgue_measurable(s)}"},
			{Name: "window", Text: "λn:num. λx:real. COND(x ∈ ⟦-&n, &n⟧, f(x), complex_of_real(&0))"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		windowPart := ctx.Lemma(Statement{
			Binders:    "∀h:(real → real). ∀n:num.",
			Hypotheses: []string{"real_continuous_on(𝕌, h)"},
			Conclusion: "lebesgue_integrable(λx:real. COND(x ∈ ⟦-&n, &n⟧, h(x), &0)) ∧ " +
				"lebesgue_integral(λx:real. COND(x ∈ ⟦-&n, &n⟧, h(x), &0)) = real_integral(h, -&n, &n)",
		}, func(a *Argument, h *Arrow[Real, Real], n *Expr[Nat], continuous Fact) {
			carrier := a.TermAs[Set[Real]]("𝕌")
			interval := a.TermAs[Set[Real]]("⟦-&n, &n⟧")
			window := a.TermAs[Fun[Real, Real]]("λx:real. COND(x ∈ ⟦-&n, &n⟧, h(x), &0)")
			lower, upper := a.TermAs[Real]("-&n"), a.TermAs[Real]("&n")
			ordered := a.Have(
				"the window is not empty",
				"-&n ≤ &n",
				ByArith(real_order_ring.NumNonneg.At(n)))
			inside := a.Have(
				"on the window the truncation is h",
				"∀x:real. x ∈ ⟦-&n, &n⟧ ⇒ h(x) = COND(x ∈ ⟦-&n, &n⟧, h(x), &0)",
				Derive(func(b *Argument) {
					b.FixAs[Real]("x")
					within := b.Assume()
					b.Show(
						"the condition holds",
						By(within))
				}))
			continuousInside := a.Have(
				"so the truncation is continuous on the window",
				"real_continuous_on(⟦-&n, &n⟧, λx:real. COND(x ∈ ⟦-&n, &n⟧, h(x), &0))",
				By(
					continuous,
					inside,
					set_order.SubsetUniv.At(interval),
					real_continuous.ContinuousOnSubset.At(h, carrier, interval),
					real_continuous.ContinuousOnCongruence.At(interval, h, window)))
			outside := a.Have(
				"off the window it vanishes",
				"∀x:real. x ∉ ⟦-&n, &n⟧ ⇒ COND(x ∈ ⟦-&n, &n⟧, h(x), &0) = &0",
				Derive(func(b *Argument) {
					b.FixAs[Real]("x")
					beyond := b.Assume()
					b.Show(
						"the condition fails",
						By(beyond))
				}))
			same := a.Have(
				"over the window it integrates as h",
				"real_integral(λx:real. COND(x ∈ ⟦-&n, &n⟧, h(x), &0), -&n, &n) = real_integral(h, -&n, &n)",
				By(
					a.Have(
						"between the ends the two agree",
						"∀x:real. min(-&n, &n) ≤ x ∧ x ≤ max(-&n, &n) ⇒ COND(x ∈ ⟦-&n, &n⟧, h(x), &0) = h(x)",
						Derive(func(b *Argument) {
							b.FixAs[Real]("x")
							between := b.Assume()
							within := b.Have(
								"x lies in the window",
								"x ∈ ⟦-&n, &n⟧",
								ByArith(ordered, between))
							b.Show(
								"the condition holds",
								By(within))
						})),
					real_integral.IntegralCongruence.At(window, h, lower, upper)))
			a.Show(
				"a continuous function on a window, zero outside it",
				By(
					ordered,
					continuousInside,
					outside,
					same,
					lebesgue_riemann.LebesgueIntegralInterval.At(window, lower, upper)))
		})

		return ctx.Theorem(headline, func(
			a *Argument,
			f *Arrow[Real, Complex],
			integrable, realContinuous, imaginaryContinuous Fact,
		) {
			carrier := a.TermAs[Set[Real]]("𝕌")
			lebesgue := a.TermAs[Set[Set[Real]]]("«lebesgueSets»")
			μ := a.TermAs[Fun[Set[Real], extended_nonneg_real.ExtendedNonnegReal]]("lebesgue_outer_measure")
			windows := a.TermAs[Fun2[Nat, Real, Complex]]("«window»")
			realPart := a.TermAs[Fun[Real, Real]]("λx:real. re(f(x))")
			imaginaryPart := a.TermAs[Fun[Real, Real]]("λx:real. im(f(x))")
			modulus := a.TermAs[Fun[Real, Real]]("λx:real. |f(x)|")
			parts := a.Have(
				"the parts of a truncation are the truncated parts",
				"∀n:num. "+
					"    (λx:real. re(«window»(n, x))) = (λx:real. COND(x ∈ ⟦-&n, &n⟧, re(f(x)), &0)) ∧ "+
					"    (λx:real. im(«window»(n, x))) = (λx:real. COND(x ∈ ⟦-&n, &n⟧, im(f(x)), &0))",
				Derive(func(b *Argument) {
					b.FixAs[Nat]("n")
					pointwise := b.Have(
						"at each point",
						"∀x:real. "+
							"    re(«window»(n, x)) = COND(x ∈ ⟦-&n, &n⟧, re(f(x)), &0) ∧ "+
							"    im(«window»(n, x)) = COND(x ∈ ⟦-&n, &n⟧, im(f(x)), &0)",
						Derive(func(c *Argument) {
							c.FixAs[Real]("x")
							c.Cases(c.Term("x ∈ ⟦-&n, &n⟧"))
							c.When(
								"inside the window",
								func(d *Argument, within Fact) {
									d.Show(
										"the truncation is f",
										By(within))
								})
							c.Otherwise(
								"outside it",
								func(d *Argument, beyond Fact) {
									d.Show(
										"the truncation is 0",
										By(beyond, complex_field.PartsOfReal.At(d.TermAs[Real]("&0"))))
								})
						}))
					b.Show(
						"as functions",
						By(pointwise))
				}))
			windowIntegrals := a.Have(
				"each truncated part is integrable with the window integral",
				"∀n:num. "+
					"    lebesgue_integrable(λx:real. COND(x ∈ ⟦-&n, &n⟧, re(f(x)), &0)) ∧ "+
					"    lebesgue_integral(λx:real. COND(x ∈ ⟦-&n, &n⟧, re(f(x)), &0)) = "+
					"    real_integral(λx:real. re(f(x)), -&n, &n) ∧ "+
					"    lebesgue_integrable(λx:real. COND(x ∈ ⟦-&n, &n⟧, im(f(x)), &0)) ∧ "+
					"    lebesgue_integral(λx:real. COND(x ∈ ⟦-&n, &n⟧, im(f(x)), &0)) = "+
					"    real_integral(λx:real. im(f(x)), -&n, &n)",
				Derive(func(b *Argument) {
					n := b.FixAs[Nat]("n")
					b.Show(
						"by the window lemma for both parts",
						By(
							realContinuous,
							imaginaryContinuous,
							At(windowPart, realPart, n),
							At(windowPart, imaginaryPart, n)))
				}))
			measurable := a.Have(
				"each truncation is measurable",
				"∀n:num. complex_measurable(𝕌, «lebesgueSets», «window»(n))",
				Derive(func(b *Argument) {
					n := b.FixAs[Nat]("n")
					realWindow := b.TermAs[Fun[Real, Real]]("λx:real. COND(x ∈ ⟦-&n, &n⟧, re(f(x)), &0)")
					imaginaryWindow := b.TermAs[Fun[Real, Real]]("λx:real. COND(x ∈ ⟦-&n, &n⟧, im(f(x)), &0)")
					b.Show(
						"its parts are integrable, hence measurable",
						By(
							parts.At(n),
							windowIntegrals.At(n),
							lebesgue_integral.LebesgueIntegrableIff.At(realWindow),
							lebesgue_integral.LebesgueIntegrableIff.At(imaginaryWindow),
							measure_integral.RealIntegrableDef.At(carrier, lebesgue, μ, realWindow),
							measure_integral.RealIntegrableDef.At(carrier, lebesgue, μ, imaginaryWindow),
							complex_measure_integral.ComplexMeasurableDef.At(
								carrier,
								lebesgue,
								b.TermAs[Fun[Real, Complex]]("«window»(n)"))))
				}))
			values := a.Have(
				"the integral of each truncation is the window integral",
				"∀n:num. "+
					"    complex_measure_integral(𝕌, «lebesgueSets», lebesgue_outer_measure, «window»(n)) = "+
					"    complex_integral(f, -&n, &n)",
				Derive(func(b *Argument) {
					n := b.FixAs[Nat]("n")
					truncation := b.TermAs[Fun[Real, Complex]]("«window»(n)")
					realWindow := b.TermAs[Fun[Real, Real]]("λx:real. COND(x ∈ ⟦-&n, &n⟧, re(f(x)), &0)")
					imaginaryWindow := b.TermAs[Fun[Real, Real]]("λx:real. COND(x ∈ ⟦-&n, &n⟧, im(f(x)), &0)")
					b.Show(
						"compare real and imaginary parts",
						By(
							parts.At(n),
							windowIntegrals.At(n),
							lebesgue_integral.LebesgueIntegralEq.At(realWindow),
							lebesgue_integral.LebesgueIntegralEq.At(imaginaryWindow),
							complex_measure_integral.ComplexIntegralParts.At(carrier, lebesgue, μ, truncation),
							b.Have(
								"the parts of the window integral",
								"re(complex_integral(f, -&n, &n)) = real_integral(λx:real. re(f(x)), -&n, &n) ∧ "+
									"im(complex_integral(f, -&n, &n)) = real_integral(λx:real. im(f(x)), -&n, &n)",
								Simp(Fwd(ComplexIntegralDef)),
								Basic()),
							complex_field.ComplexEq.At(
								b.TermAs[Complex](
									"complex_measure_integral(𝕌, «lebesgueSets», lebesgue_outer_measure, «window»(n))"),
								b.TermAs[Complex]("complex_integral(f, -&n, &n)"))))
				}))
			converge := a.Have(
				"the truncations converge to f at every point",
				"∀x:real. x ∈ 𝕌 ⇒ (λn:num. |«window»(n, x) - f(x)|) ⟶ &0",
				Derive(func(b *Argument) {
					x := b.FixAs[Real]("x")
					b.Assume()
					N, bounds := b.UnpackAs[Nat](real_archimedean.ExistsNumBounds.At(x), "N")
					eventually := b.Have(
						"from the window that contains x on, the difference is 0",
						"∀ε:real. &0 < ε ⇒ ∃M:num. ∀n:num. M ≤ n ⇒ ||«window»(n, x) - f(x)| - &0| < ε",
						Derive(func(c *Argument) {
							c.FixAs[Real]("ε")
							small := c.Assume()
							c.Take(N)
							c.FixAs[Nat]("n")
							large := c.Assume()
							within := c.Have(
								"x lies in the window",
								"x ∈ ⟦-&n, &n⟧",
								ByArith(bounds, large))
							c.Show(
								"the truncation is f there",
								ByArith(within, small))
						}))
					b.Show(
						"which is convergence to 0",
						By(
							eventually,
							real_sequences.RealConvergesToDef.At(
								b.TermAs[Fun[Nat, Real]]("λn:num. |«window»(n, x) - f(x)|"),
								b.TermAs[Real]("&0"))))
				}))
			bounded := a.Have(
				"the truncations are dominated by |f|",
				"∀n:num. ∀x:real. x ∈ 𝕌 ⇒ |«window»(n, x)| ≤ |f(x)|",
				Derive(func(b *Argument) {
					b.FixAs[Nat]("n")
					x := b.FixAs[Real]("x")
					b.Assume()
					b.Cases(b.Term("x ∈ ⟦-&n, &n⟧"))
					b.When(
						"inside the window",
						func(d *Argument, within Fact) {
							d.Show(
								"the truncation is f",
								ByArith(within))
						})
					b.Otherwise(
						"outside it",
						func(d *Argument, beyond Fact) {
							d.Show(
								"the truncation is 0",
								ByArith(beyond, complex_abs.AbsNonneg.At(f.Apply(x))))
						})
				}))
			convergeAlmost := a.Have(
				"so the truncations converge almost everywhere",
				"measure_ae(𝕌, "+
					"    «lebesgueSets», "+
					"    lebesgue_outer_measure, "+
					"    λx:real. (λn:num. |«window»(n, x) - f(x)|) ⟶ &0)",
				By(
					converge,
					lebesgue_measure.LebesgueMeasureOn,
					measure_space.AEOfEverywhere.At(
						carrier,
						lebesgue,
						μ,
						a.TermAs[Set[Real]]("λx:real. (λn:num. |«window»(n, x) - f(x)|) ⟶ &0"))))
			boundedAlmost := a.Have(
				"and are dominated almost everywhere",
				"∀n:num. measure_ae(𝕌, «lebesgueSets», lebesgue_outer_measure, λx:real. |«window»(n, x)| ≤ |f(x)|)",
				Derive(func(b *Argument) {
					n := b.FixAs[Nat]("n")
					b.Show(
						"the bound holds everywhere",
						By(
							bounded.At(n),
							lebesgue_measure.LebesgueMeasureOn,
							measure_space.AEOfEverywhere.At(
								carrier,
								lebesgue,
								μ,
								b.TermAs[Set[Real]]("λx:real. |«window»(n, x)| ≤ |f(x)|"))))
				}))
			limit := a.Have(
				"dominated convergence",
				"(λn:num. "+
					"    |complex_measure_integral(𝕌, «lebesgueSets», lebesgue_outer_measure, «window»(n)) - "+
					"        complex_measure_integral(𝕌, «lebesgueSets», lebesgue_outer_measure, f)|) ⟶ "+
					"&0",
				By(
					lebesgue_measure.LebesgueMeasureOn,
					measurable,
					integrable,
					complex_measure_integral.ComplexIntegrableDef.At(carrier, lebesgue, μ, f),
					convergeAlmost,
					boundedAlmost,
					complex_measure_integral.ComplexDominatedConvergenceAE.At(
						carrier, lebesgue, μ, windows, f, modulus)))
			integral := a.TermAs[Complex](
				"complex_measure_integral(𝕌, «lebesgueSets», lebesgue_outer_measure, f)")
			near := a.Unfolded(limit, real_sequences.RealConvergesToDef)
			eventually := a.Have(
				"the window integrals come within any ε of the integral",
				Statement{
					Binders: "∀ε:real.",
					Hypotheses: []string{
						"&0 < ε",
					},
					Conclusion: "∃N:num. ∀n:num. " +
						"    N ≤ n ⇒ " +
						"    |complex_integral(f, -&n, &n) - " +
						"        complex_measure_integral(𝕌, «lebesgueSets», lebesgue_outer_measure, f)| < " +
						"    ε",
				},
				Derive(func(b *Argument) {
					ε := b.FixAs[Real]("ε")
					small := b.Assume()
					N, tail := b.UnpackAs[Nat](GroupPremises(small, near.At(ε)), "N")
					b.Take(N)
					n := b.FixAs[Nat]("n")
					large := b.Assume()
					b.Show(
						"the truncated integral is the window integral",
						ByArith(
							large,
							tail.At(n),
							values.At(n),
							complex_abs.AbsNonneg.At(
								b.TermAs[Complex](
									"complex_measure_integral(𝕌, «lebesgueSets», lebesgue_outer_measure, «window»(n)) - "+
										"complex_measure_integral(𝕌, «lebesgueSets», lebesgue_outer_measure, f)"))))
				}))
			a.Show(
				"which is the convergence of the window integrals",
				By(
					eventually,
					complex_topology.ComplexConvergesToDef.At(
						a.TermAs[Fun[Nat, Complex]]("λn:num. complex_integral(f, -&n, &n)"),
						integral)))
		})
	}),
})}
