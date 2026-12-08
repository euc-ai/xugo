// completeness.go — the completeness of Lᵖ on functions. Fatou's lemma for
// the seminorm (LpFatou) reads ‖f‖ₚᵖ as the integral of |f|ᵖ in ⟦0, ∞⟧
// (LpPowerNonnegIntegral) and carries a bound on the seminorms to an
// almost-everywhere limit; with it, a Cauchy sequence of Lᵖ functions has a
// subsequence converging almost everywhere to a function of Lᵖ, to which the
// whole sequence converges in the seminorm (FastCauchyLimit).

package lp_space

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/submodule"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_abs"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_field"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_topology"
	"github.com/euc-ai/xugo/library/proofs/measure/almost_everywhere_function"
	"github.com/euc-ai/xugo/library/proofs/measure/complex_measure_integral"
	"github.com/euc-ai/xugo/library/proofs/measure/integral_convergence"
	"github.com/euc-ai/xugo/library/proofs/measure/measurable_function"
	"github.com/euc-ai/xugo/library/proofs/measure/measure_space"
	"github.com/euc-ai/xugo/library/proofs/measure/nonneg_integral"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/real/extended_nonneg_real"
	"github.com/euc-ai/xugo/library/proofs/real/real_continuous"
	"github.com/euc-ai/xugo/library/proofs/real/real_derivative"
	"github.com/euc-ai/xugo/library/proofs/real/real_pow"
	"github.com/euc-ai/xugo/library/proofs/real/real_rpow"
	"github.com/euc-ai/xugo/library/proofs/real/real_sequences"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/topology/complete_metric"
	"github.com/euc-ai/xugo/library/registry"
)

// LpFatou — Fatou's lemma for the Lᵖ seminorm: a measurable g to which a
// sequence of Lᵖ functions converges almost everywhere, their seminorms
// eventually at most B, lies in Lᵖ with ‖g‖ₚ ≤ B. Pointwise the pth power
// of |g| lies below the lower limit of the powers of the |fₙ|, so by
// Fatou's lemma its integral lies below the lower limit of their integrals
// ‖fₙ‖ₚᵖ, which are eventually at most Bᵖ. That integral is then finite,
// so g lies in Lᵖ, and it is ‖g‖ₚᵖ, so ‖g‖ₚ ≤ B.
var LpFatou = lpFatouThm{family.Add(registry.ProofEntry{
	Name: "LpFatou",
	Key:  "prop_6d3e5d04198fe7f6",
	Build: family.Sections(Statement{
		Binders: "∀Ω:set(A). " +
			"∀S:set(set(A)). " +
			"∀μ:(set(A) → extended_nonneg_real). " +
			"∀p B:real. " +
			"∀N:num. " +
			"∀f:(num → A → complex). " +
			"∀g:(A → complex).",
		Hypotheses: []string{
			"measure_on(Ω, S, μ)",
			"&0 < p",
			"g ∈ measurable_functions(Ω, S)",
			"∀n:num. f(n) ∈ lp_functions(Ω, S, μ, p)",
			"measure_ae(Ω, S, μ, λx:A. (λn:num. f(n, x)) ⟶ g(x))",
			"∀n:num. N ≤ n ⇒ lp_seminorm(Ω, S, μ, p, f(n)) ≤ B",
		},
		Conclusion: "g ∈ lp_functions(Ω, S, μ, p) ∧ lp_seminorm(Ω, S, μ, p, g) ≤ B",
	},
		func(ctx *Script, headline string) *GoalStackNode {
			// The pth power of the limit of a nonnegative-limit sequence lies below
			// the lower limit of the pth powers: at a positive limit the power is
			// continuous there, and at the limit 0 the power is 0.
			powerBelowLiminf := ctx.Lemma(Statement{
				Binders: "∀s:(num → real). ∀l p:real.",
				Hypotheses: []string{
					"s ⟶ l",
					"&0 ≤ l",
					"&0 < p",
				},
				Conclusion: "extended_of_real(real_rpow(l, p)) ≤ " +
					"extended_liminf(λn:num. extended_of_real(real_rpow(s(n), p)))",
			},
				func(a *Argument, s *Arrow[Nat, Real], l, p *Expr[Real], converges, nonneg, positive Fact) {
					power := a.TermAs[Fun[Real, Real]]("λz:real. real_rpow(z, p)")
					positiveLimit := a.Assuming(
						a.Term("&0 < l"),
						"at l = 0 the power is 0, whose image is the least value",
						Given(func(b *Argument, notPositive Fact) {
							b.Show(
								"0 to the power p is 0",
								ByArith(notPositive, nonneg, positive, real_rpow.RpowZeroBase.At(p), extended_nonneg_real.ZeroLe))
						}))
					continuous := a.Have(
						"at a positive l the power is differentiable, so continuous",
						"real_continuous_at(λz:real. real_rpow(z, p), l)",
						By(
							positiveLimit,
							real_rpow.RpowDerivativeBase.At(l, p),
							real_derivative.DerivativeContinuous.At(power, l, a.TermAs[Real]("p * real_rpow(l, p - &1)"))))
					powers := a.Have(
						"so the powers of the terms tend to the power of l",
						"(λn:num. real_rpow(s(n), p)) ⟶ real_rpow(l, p)",
						By(
							continuous,
							converges,
							real_continuous.ContinuousAtSequential.At(power, s, l),
							functions.ComposeApply))
					a.Show(
						"and the image of a limit lies below the lower limit of the images",
						By(powers, extended_nonneg_real.LimitLeLiminf))
				})
			return ctx.Theorem(headline,
				func(
					a *Argument,
					Ω *Expr[Set[A]],
					S *Expr[Set[Set[A]]],
					μ *Arrow[Set[A], ExtendedNonnegReal],
					p, B *Expr[Real],
					N *Expr[Nat],
					f *Arrow2[Nat, A, Complex],
					g *Arrow[A, Complex],
					measure, positive, measurableG, inLp, converges, bounded Fact,
				) {
					sigma := measure_space.MeasureSigmaAlgebra.Read(measure)
					U, UDef := a.LetAs[Fun2[Nat, A, ExtendedNonnegReal]](
						"U",
						"λn:num. λx:A. extended_of_real(«absPow»(p, f(n), x))")
					V, VDef := a.LetAs[Fun[A, ExtendedNonnegReal]]("V", "λx:A. extended_of_real(«absPow»(p, g, x))")
					powers := a.Have(
						"each U(n) = |f(n)|ᵖ is measurable, with integral ‖f(n)‖ₚᵖ",
						"∀n:num. "+
							"    extended_measurable(Ω, S, U(n)) ∧ "+
							"    nonneg_integral(Ω, S, μ, U(n)) = "+
							"    extended_of_real(real_rpow(lp_seminorm(Ω, S, μ, p, f(n)), p))",
						Derive(func(b *Argument) {
							n := b.FixAs[Nat]("n")
							b.Show(
								"f(n) lies in Lᵖ",
								By(
									UDef,
									sigma,
									positive,
									inLp.At(n),
									LpPowerNonnegIntegral.At(Ω, S, μ, p, b.TermAs[Fun[A, Complex]]("f(n)"))))
						}))
					pointwise := a.Have(
						"where f(n, x) tends to g(x), V(x) lies below the lower limit of the U(n, x)",
						"∀x:A. x ∈ Ω ∧ (λn:num. f(n, x)) ⟶ g(x) ⇒ V(x) ≤ extended_liminf(λn:num. U(n, x))",
						Derive(func(b *Argument) {
							b.FixAs[A]("x")
							given := b.Conjuncts(
								b.Assume(),
								"x lies in Ω",
								"f(n, x) tends to g(x)")
							b.Show(
								"|f(n, x)| tends to |g(x)|, and the power of the limit lies below the lower limit of the powers",
								By(
									UDef,
									VDef,
									given[1],
									complex_topology.LimitAbs,
									positive,
									complex_abs.AbsNonneg,
									At(
										powerBelowLiminf,
										b.TermAs[Fun[Nat, Real]]("λn:num. |f(n, x)|"),
										b.TermAs[Real]("|g(x)|"),
										p)))
						}))
					almostEverywhere := a.Have(
						"so V lies below the lower limit of the U(n) almost everywhere",
						"measure_ae(Ω, S, μ, λx:A. V(x) ≤ extended_liminf(λn:num. U(n, x)))",
						By(
							converges,
							pointwise,
							measure_space.AEMono.At(
								Ω,
								S,
								μ,
								a.TermAs[Set[A]]("λx:A. (λn:num. f(n, x)) ⟶ g(x)"),
								a.TermAs[Set[A]]("λx:A. V(x) ≤ extended_liminf(λn:num. U(n, x))"))))
					fatou := a.Have(
						"by Fatou's lemma the integral of V lies below the lower limit of the integrals of the U(n)",
						"nonneg_integral(Ω, S, μ, V) ≤ extended_liminf(λn:num. nonneg_integral(Ω, S, μ, U(n)))",
						By(measure, powers, almostEverywhere, integral_convergence.FatouAE.At(Ω, S, μ, U, V)))
					nonnegB := a.Have(
						"B is nonnegative, bounding the seminorm of f(N)",
						"&0 ≤ B",
						ByArith(bounded.At(N), LpSeminormNonneg.At(Ω, S, μ, p, a.TermAs[Fun[A, Complex]]("f(N)"))))
					tailIntegrals := a.Have(
						"from N on the integrals of the U(n) are at most Bᵖ",
						"∀n:num. N ≤ n ⇒ nonneg_integral(Ω, S, μ, U(n)) ≤ extended_of_real(real_rpow(B, p))",
						Derive(func(b *Argument) {
							n := b.FixAs[Nat]("n")
							late := b.Assume()
							fn := b.TermAs[Fun[A, Complex]]("f(n)")
							b.Show(
								"‖f(n)‖ₚ ≤ B, so ‖f(n)‖ₚᵖ ≤ Bᵖ",
								By(
									late,
									bounded.At(n),
									powers.At(n),
									positive,
									LpSeminormNonneg.At(Ω, S, μ, p, fn),
									real_rpow.RpowLessEqBase.At(b.TermAs[Real]("lp_seminorm(Ω, S, μ, p, f(n))"), B, p),
									extended_nonneg_real.OfRealMono))
						}))
					limitIntegral := a.Have(
						"so the integral of V is at most Bᵖ",
						"nonneg_integral(Ω, S, μ, V) ≤ extended_of_real(real_rpow(B, p))",
						By(
							fatou,
							tailIntegrals,
							extended_nonneg_real.LiminfLeEventualBound.At(
								a.TermAs[Fun[Nat, ExtendedNonnegReal]]("λn:num. nonneg_integral(Ω, S, μ, U(n))"),
								a.TermAs[ExtendedNonnegReal]("extended_of_real(real_rpow(B, p))"),
								N),
							extended_nonneg_real.LeTrans))
					finite := a.Have(
						"in particular it is finite",
						"nonneg_integral(Ω, S, μ, V) ≠ extended_infinity",
						By(
							limitIntegral,
							extended_nonneg_real.LeInfinity,
							extended_nonneg_real.LeAntisym,
							extended_nonneg_real.OfRealNotInfinity))
					gInLp := a.Have(
						"so the measurable g lies in Lᵖ",
						"g ∈ lp_functions(Ω, S, μ, p)",
						BySets(measurableG, VDef, finite, LpFunctionsDef.At(Ω, S, μ, p)))
					gPower := a.Have(
						"and the integral of V is ‖g‖ₚᵖ",
						"nonneg_integral(Ω, S, μ, V) = extended_of_real(real_rpow(lp_seminorm(Ω, S, μ, p, g), p))",
						By(VDef, sigma, positive, gInLp, LpPowerNonnegIntegral.At(Ω, S, μ, p, g)))
					seminorm := a.TermAs[Real]("lp_seminorm(Ω, S, μ, p, g)")
					powerBound := a.Have(
						"so ‖g‖ₚᵖ ≤ Bᵖ, compared in the reals",
						"real_rpow(lp_seminorm(Ω, S, μ, p, g), p) ≤ real_rpow(B, p)",
						By(
							gPower,
							limitIntegral,
							real_rpow.RpowNonneg,
							extended_nonneg_real.OfRealLe.At(
								a.TermAs[Real]("real_rpow(lp_seminorm(Ω, S, μ, p, g), p)"),
								a.TermAs[Real]("real_rpow(B, p)"))))
					seminormBound := a.Have(
						"and ‖g‖ₚ ≤ B: a larger seminorm would have a larger pth power",
						"lp_seminorm(Ω, S, μ, p, g) ≤ B",
						ByArith(nonnegB, positive, powerBound, real_rpow.RpowLessBase.At(B, seminorm, p)))
					a.Show(
						"g lies in Lᵖ with ‖g‖ₚ ≤ B",
						By(gInLp, seminormBound))
				})
		}),
})}

// FastCauchyLimit — for p ≥ 1, a Cauchy sequence in Lᵖ whose terms are all
// measurable for a sub-σ-algebra G of S has a subsequence converging almost
// everywhere to a G-measurable g in Lᵖ, and the whole sequence converges to
// g in the seminorm. Choose σ increasing with ‖f(m) − f(n)‖ₚ < r(j) for m,
// n ≥ σ(j), where r(j) = t^(1+1/p) at t = 2⁻ʲ: by Markov's inequality the
// increment f(σ(j+1)) − f(σ(j)) is below 2⁻ʲ off a set E(j) of G of measure
// at most 2⁻ʲ. By Borel–Cantelli almost every point lies in only finitely
// many E(j); there the increments are eventually geometric, so f(σ(j), x)
// converges, and its limit g is G-measurable. Fatou's lemma for the
// seminorm bounds ‖f(n) − g‖ₚ by the Cauchy bound, which puts g in Lᵖ and
// makes the whole sequence converge to it.
var FastCauchyLimit = fastCauchyLimitThm{family.Add(registry.ProofEntry{
	Name: "FastCauchyLimit",
	Key:  "prop_e53a992d9784e540",
	Reading: "The limit is G-measurable without completeness " +
		"of G. Almost everywhere is with respect to S.",
	Build: family.Sections(Statement{
		Binders: "∀Ω:set(A). " +
			"∀S:set(set(A)). " +
			"∀μ:(set(A) → extended_nonneg_real). " +
			"∀p:real. " +
			"∀G:set(set(A)). " +
			"∀f:(num → A → complex).",
		Hypotheses: []string{
			"measure_on(Ω, S, μ)",
			"&1 ≤ p",
			"sigma_algebra_on(Ω, G)",
			"G ⊆ S",
			"∀n:num. f(n) ∈ lp_functions(Ω, S, μ, p) ∧ complex_measurable(Ω, G, f(n))",
			"metric_cauchy(lp_function_module(Ω, S, μ, p).carrier, " +
				"    norm_distance(lp_function_module(Ω, S, μ, p), lp_seminorm(Ω, S, μ, p)), " +
				"    f)",
		},
		Conclusion: "∃g:(A → complex). ∃σ:(num → num). " +
			"    g ∈ lp_functions(Ω, S, μ, p) ∧ " +
			"    complex_measurable(Ω, G, g) ∧ " +
			"    (∀n:num. σ(n) < σ(n + 1)) ∧ " +
			"    measure_ae(Ω, S, μ, λx:A. real_converges_to(λn:num. |f(σ(n), x) - g(x)|, &0)) ∧ " +
			"    real_converges_to(λn:num. lp_seminorm(Ω, S, μ, p, λx:A. f(n, x) - g(x)), &0)",
	},
		func(ctx *Script, headline string) *GoalStackNode {
			// In the measurable function module, f plus the negative of g is the
			// pointwise difference f − g.
			measurableModuleDifference := ctx.Lemma("∀Ω:set(A). ∀S:set(set(A)). ∀f g:(A → complex). "+
				"    measurable_function_module(Ω, S).add(f, measurable_function_module(Ω, S).neg(g)) = "+
				"    λx:A. f(x) - g(x)",
				func(a *Argument, Ω *Expr[Set[A]], S *Expr[Set[Set[A]]], f, g *Arrow[A, Complex]) {
					a.Show(
						"the module adds and negates pointwise, and f(x) + −g(x) is f(x) − g(x)",
						Simp(
							Fwd(almost_everywhere_function.MeasurableFunctionModuleRecord),
							Fwd(module_record.ModAddDef),
							Fwd(module_record.ModNegDef)),
						Funext(),
						Simp(Fwd(complex_field.ComplexSubDef)),
						Basic())
				})
			// Lᵖ is closed under differences: it is a submodule of the measurable
			// functions, where f plus the negative of g is f − g.
			lpDifference := ctx.Lemma(Statement{
				Binders: "∀Ω:set(A). " +
					"∀S:set(set(A)). " +
					"∀μ:((A → bool) → extended_nonneg_real). " +
					"∀p:real. " +
					"∀f g:(A → complex).",
				Hypotheses: []string{
					"measure_on(Ω, S, μ)",
					"&1 ≤ p",
					"f ∈ lp_functions(Ω, S, μ, p)",
					"g ∈ lp_functions(Ω, S, μ, p)",
				},
				Conclusion: "(λx:A. f(x) - g(x)) ∈ lp_functions(Ω, S, μ, p)",
			},
				func(
					a *Argument,
					Ω *Expr[Set[A]],
					S *Expr[Set[Set[A]]],
					μ *Arrow[Set[A], ExtendedNonnegReal],
					p *Expr[Real],
					f, g *Arrow[A, Complex],
					measure, exponent, fIn, gIn Fact,
				) {
					a.Show(
						"Lᵖ is a submodule of the measurable functions, so closed under f + (−g), which is f − g",
						By(
							Normalized,
							measure,
							exponent,
							LpSeminorm.At(Ω, S, μ, p),
							fIn,
							gIn,
							submodule.SubmoduleSub.At(
								a.TermAs[module_record.RingOps[Complex]]("complex_ring"),
								a.TermAs[module_record.ModuleOps[Complex, Fun[A, Complex]]]("measurable_function_module(Ω, S)"),
								a.TermAs[Set[Fun[A, Complex]]]("lp_functions(Ω, S, μ, p)"),
								f,
								g),
							At(measurableModuleDifference, Ω, S, f, g)))
				})
			// (y^(1/p))^p = y for p > 0 and y ≥ 0, the two exponents multiplying to 1.
			inversePower := ctx.Lemma(Statement{
				Binders: "∀p y:real.",
				Hypotheses: []string{
					"&0 < p",
					"&0 ≤ y",
				},
				Conclusion: "real_rpow(real_rpow(y, real_inv(p)), p) = y",
			},
				func(a *Argument, p, y *Expr[Real], positive, nonneg Fact) {
					reciprocal := a.Have(
						"1/p and p are reciprocal",
						"real_inv(p) * p = &1",
						ByArith(positive))
					a.Show(
						"(y^(1/p))^p = y^((1/p)·p) = y¹ = y",
						By(
							Normalized,
							nonneg,
							reciprocal,
							real_rpow.RpowRpow.At(y, a.TermAs[Real]("real_inv(p)"), p),
							real_rpow.RpowOneExponent.At(y)))
				})
			// Markov's inequality for |h|ᵖ at the level tᵖ: where ‖h‖ₚ is below
			// (tᵖ·t)^(1/p), so ‖h‖ₚᵖ below tᵖ·t, the G-measurable set E on which
			// |h|ᵖ reaches tᵖ has measure at most t, and off E, |h| < t.
			markovBound := ctx.Lemma(Statement{
				Binders: "∀Ω:set(A). " +
					"∀S G:set(set(A)). " +
					"∀μ:(set(A) → extended_nonneg_real). " +
					"∀p t:real. " +
					"∀h:(A → complex).",
				Hypotheses: []string{
					"measure_on(Ω, S, μ)",
					"sigma_algebra_on(Ω, G)",
					"&0 < p",
					"&0 < t",
					"h ∈ lp_functions(Ω, S, μ, p)",
					"complex_measurable(Ω, G, h)",
					"lp_seminorm(Ω, S, μ, p, h) < real_rpow(real_rpow(t, p) * t, real_inv(p))",
				},
				Conclusion: "«E» ∈ G ∧ μ(«E») ≤ extended_of_real(t) ∧ (∀x:A. x ∈ Ω ∧ x ∉ «E» ⇒ |h(x)| < t)",
				Abbrev: Abbrev{
					{Name: "E", Text: "{x:A | " +
						"    x ∈ Ω ∧ extended_of_real(real_rpow(t, p)) ≤ extended_of_real(«absPow»(p, h, x))}"},
				},
			},
				func(
					a *Argument,
					Ω *Expr[Set[A]],
					S, G *Expr[Set[Set[A]]],
					μ *Arrow[Set[A], ExtendedNonnegReal],
					p, t *Expr[Real],
					h *Arrow[A, Complex],
					measure, sigmaG, positive, threshold, inLp, measurableG, small Fact,
				) {
					sigma := measure_space.MeasureSigmaAlgebra.Read(measure)
					power := a.TermAs[Fun[A, ExtendedNonnegReal]]("λx:A. extended_of_real(«absPow»(p, h, x))")
					level := a.TermAs[Real]("real_rpow(t, p)")
					powerFacts := a.Conjuncts(
						GroupPremises(sigma, positive, inLp, LpPowerNonnegIntegral.At(Ω, S, μ, p, h)),
						"|h|ᵖ, in ⟦0, ∞⟧, is S-measurable",
						"with integral ‖h‖ₚᵖ")
					levelPositive := a.Have(
						"the level tᵖ is positive",
						"&0 < real_rpow(t, p)",
						By(threshold, real_rpow.RpowPositive))
					seminormPower := a.Have(
						"‖h‖ₚ < (tᵖ·t)^(1/p), so ‖h‖ₚᵖ ≤ tᵖ·t: the pth power is increasing and undoes the (1/p)th",
						"real_rpow(lp_seminorm(Ω, S, μ, p, h), p) ≤ real_rpow(t, p) * t",
						ByArith(
							small,
							positive,
							threshold,
							levelPositive,
							LpSeminormNonneg.At(Ω, S, μ, p, h),
							real_rpow.RpowLessBase.At(
								a.TermAs[Real]("lp_seminorm(Ω, S, μ, p, h)"),
								a.TermAs[Real]("real_rpow(real_rpow(t, p) * t, real_inv(p))"),
								p),
							At(inversePower, p, a.TermAs[Real]("real_rpow(t, p) * t"))))
					integralBound := a.Have(
						"so the integral of |h|ᵖ, which is ‖h‖ₚᵖ, is at most tᵖ·t",
						"«absPowIntegral»(Ω, S, μ, p, h) ≤ extended_of_real(real_rpow(t, p) * t)",
						By(powerFacts[1], seminormPower, extended_nonneg_real.OfRealMono))
					markov := a.Have(
						"Markov's inequality at the level tᵖ: tᵖ·μ(E) ≤ ∫|h|ᵖ",
						"extended_of_real(real_rpow(t, p)) * μ(«E») ≤ «absPowIntegral»(Ω, S, μ, p, h)",
						By(measure, powerFacts[0], levelPositive, nonneg_integral.Markov.At(Ω, S, μ, power, level)))
					massBound := a.Have(
						"so tᵖ·μ(E) ≤ tᵖ·t, and the positive tᵖ cancels",
						"μ(«E») ≤ extended_of_real(t)",
						By(
							levelPositive,
							markov,
							integralBound,
							extended_nonneg_real.LeTrans.At(
								a.TermAs[ExtendedNonnegReal]("extended_of_real(real_rpow(t, p)) * μ(«E»)"),
								a.TermAs[ExtendedNonnegReal]("«absPowIntegral»(Ω, S, μ, p, h)"),
								a.TermAs[ExtendedNonnegReal]("extended_of_real(real_rpow(t, p) * t)")),
							real_rpow.RpowNonneg.At(t, p),
							extended_nonneg_real.OfRealMul.At(level, t),
							extended_nonneg_real.MulLeCancel.At(
								level,
								a.TermAs[ExtendedNonnegReal]("μ(«E»)"),
								a.TermAs[ExtendedNonnegReal]("extended_of_real(t)"))))
					outside := a.Have(
						"off E, |h(x)| < t: there |h(x)|ᵖ is below tᵖ, and the pth power is increasing",
						"∀x:A. x ∈ Ω ∧ x ∉ «E» ⇒ |h(x)| < t",
						Derive(func(b *Argument) {
							b.FixAs[A]("x")
							off := b.Assume()
							below := b.Have(
								"x lies in Ω but not in E, so |h(x)|ᵖ does not reach tᵖ",
								"¬(extended_of_real(real_rpow(t, p)) ≤ extended_of_real(«absPow»(p, h, x)))",
								BySets(off))
							modulus := b.TermAs[Real]("|h(x)|")
							b.Show(
								"had |h(x)| reached t, its pth power would reach tᵖ",
								ByArith(
									below,
									threshold,
									positive,
									real_rpow.RpowLessEqBase.At(t, modulus, p),
									extended_nonneg_real.OfRealMono.At(level, b.TermAs[Real]("«absPow»(p, h, x)"))))
						}))
					a.Show(
						"and E lies in G: |h|ᵖ, which E is a superlevel set of, is G-measurable, h being so",
						By(
							sigmaG,
							measurableG,
							positive,
							complex_measure_integral.ComplexMeasurableAbs.At(Ω, G, h),
							RealMeasurableRpow.At(Ω, G, a.TermAs[Fun[A, Real]]("λx:A. |h(x)|"), p),
							measurable_function.ExtendedMeasurableOfReal.At(Ω, G, a.TermAs[Fun[A, Real]]("«absPow»(p, h)")),
							measurable_function.ExtendedMeasurableAtLeast.At(Ω, G, power, level),
							massBound,
							outside))
				})
			// A sequence Cauchy in the seminorm, a subsequence of which converges
			// almost everywhere to a measurable g, converges to g in the seminorm,
			// and g lies in Lᵖ. Past the index N where the Cauchy bound ε holds,
			// f(n) − f(σ(k)) → f(n) − g almost everywhere with seminorms below ε,
			// so by Fatou's lemma for the seminorm f(n) − g lies in Lᵖ with
			// ‖f(n) − g‖ₚ ≤ ε.
			cauchyLimit := ctx.Lemma(Statement{
				Binders: "∀Ω:set(A). " +
					"∀S:set(set(A)). " +
					"∀μ:((A → bool) → extended_nonneg_real). " +
					"∀p:real. " +
					"∀f:(num → A → complex). " +
					"∀g:(A → complex). " +
					"∀σ:(num → num).",
				Hypotheses: []string{
					"measure_on(Ω, S, μ)",
					"&1 ≤ p",
					"∀n:num. f(n) ∈ lp_functions(Ω, S, μ, p)",
					"g ∈ measurable_functions(Ω, S)",
					"∀k:num. σ(k) < σ(k + 1)",
					"measure_ae(Ω, S, μ, λx:A. (λk:num. f(σ(k), x)) ⟶ g(x))",
					"∀ε:real. " +
						"    &0 < ε ⇒ " +
						"    ∃N:num. ∀m n:num. N ≤ m ∧ N ≤ n ⇒ lp_seminorm(Ω, S, μ, p, λx:A. f(m, x) - f(n, x)) < ε",
				},
				Conclusion: "g ∈ lp_functions(Ω, S, μ, p) ∧ " +
					"(λn:num. lp_seminorm(Ω, S, μ, p, λx:A. f(n, x) - g(x))) ⟶ &0",
			},
				func(
					a *Argument,
					Ω *Expr[Set[A]],
					S *Expr[Set[Set[A]]],
					μ *Arrow[Set[A], ExtendedNonnegReal],
					p *Expr[Real],
					f *Arrow2[Nat, A, Complex],
					g *Arrow[A, Complex],
					σ *Arrow[Nat, Nat],
					measure, exponent, inLp, measurableG, increasing, aeLimit, cauchy Fact,
				) {
					positive := a.Have(
						"the exponent is positive",
						"&0 < p",
						ByArith(exponent))
					near := a.Have(
						"past the index where the Cauchy bound ε holds, f(n) − g lies in Lᵖ with ‖f(n) − g‖ₚ ≤ ε",
						Statement{
							Binders:    "∀ε:real.",
							Hypotheses: []string{"&0 < ε"},
							Conclusion: "∃N:num. ∀n:num. " +
								"    N ≤ n ⇒ " +
								"    (λx:A. f(n, x) - g(x)) ∈ lp_functions(Ω, S, μ, p) ∧ " +
								"    lp_seminorm(Ω, S, μ, p, λx:A. f(n, x) - g(x)) ≤ ε",
						},
						Derive(func(b *Argument) {
							ε := b.FixAs[Real]("ε")
							positiveε := b.Assume()
							N, tail := b.UnpackAs[Nat](GroupPremises(positiveε, cauchy.At(ε)))
							b.Take(N)
							n := b.FixAs[Nat]("n")
							late := b.Assume()
							u, uDef := b.LetAs[Fun2[Nat, A, Complex]]("u", "λk:num. λx:A. f(n, x) - f(σ(k), x)")
							h, hDef := b.LetAs[Fun[A, Complex]]("h", "λx:A. f(n, x) - g(x)")
							fn := b.TermAs[Fun[A, Complex]]("f(n)")
							uInLp := b.Have(
								"each u(k) = f(n) − f(σ(k)) lies in Lᵖ, a difference of two of its functions",
								"∀k:num. u(k) ∈ lp_functions(Ω, S, μ, p)",
								Derive(func(c *Argument) {
									k := c.FixAs[Nat]("k")
									c.Show(
										"f(n) and f(σ(k)) lie in Lᵖ",
										By(
											Normalized,
											uDef,
											measure,
											exponent,
											inLp.At(n),
											inLp.At(σ.Apply(k)),
											At(lpDifference, Ω, S, μ, p, fn, c.TermAs[Fun[A, Complex]]("f(σ(k))"))))
								}))
							fnMeasurable := b.Have(
								"f(n), in Lᵖ, is a measurable function vanishing off Ω",
								"f(n) ∈ measurable_functions(Ω, S)",
								BySets(inLp.At(n), LpFunctionsDef.At(Ω, S, μ, p)))
							hMeasurable := b.Have(
								"and so is h = f(n) − g, g being one",
								"h ∈ measurable_functions(Ω, S)",
								By(
									Normalized,
									hDef,
									measure_space.MeasureSigmaAlgebra.Read(measure),
									fnMeasurable,
									measurableG,
									almost_everywhere_function.MeasurableFunctionsSub.At(Ω, S, fn, g)))
							pointwise := b.Have(
								"where f(σ(k), x) → g(x), u(k, x) = f(n, x) − f(σ(k), x) → f(n, x) − g(x) = h(x)",
								"∀x:A. x ∈ Ω ∧ (λk:num. f(σ(k), x)) ⟶ g(x) ⇒ (λk:num. u(k, x)) ⟶ h(x)",
								Derive(func(c *Argument) {
									x := c.FixAs[A]("x")
									given := c.Assume()
									c.Show(
										"the difference of a constant and a convergent sequence converges",
										By(
											Normalized,
											uDef,
											hDef,
											given,
											complex_topology.LimitConst.At(f.Apply(n, x)),
											complex_topology.LimitSub.At(
												c.TermAs[Fun[Nat, Complex]]("λk:num. f(n, x)"),
												c.TermAs[Fun[Nat, Complex]]("λk:num. f(σ(k), x)"),
												f.Apply(n, x),
												g.Apply(x))))
								}))
							uBound := b.Have(
								"from N on ‖u(k)‖ₚ < ε, both n and σ(k) ≥ k lying past N",
								"∀k:num. N ≤ k ⇒ lp_seminorm(Ω, S, μ, p, u(k)) ≤ ε",
								Derive(func(c *Argument) {
									k := c.FixAs[Nat]("k")
									lateK := c.Assume()
									c.Show(
										"the Cauchy bound at n and σ(k)",
										ByArith(
											uDef,
											late,
											lateK,
											increasing,
											nat_order.LessEqStrictlyIncreasing.At(σ, k),
											tail.At(n, σ.Apply(k))))
								}))
							b.Show(
								"u(k) → h almost everywhere, so by Fatou's lemma for the seminorm h lies in Lᵖ with ‖h‖ₚ ≤ ε",
								By(
									measure,
									positive,
									hMeasurable,
									uInLp,
									aeLimit,
									pointwise,
									measure_space.AEMono.At(
										Ω,
										S,
										μ,
										b.TermAs[Set[A]]("λx:A. (λk:num. f(σ(k), x)) ⟶ g(x)"),
										b.TermAs[Set[A]]("λx:A. (λk:num. u(k, x)) ⟶ h(x)")),
									uBound,
									LpFatou.At(Ω, S, μ, p, ε, N, u, h)))
						}))
					limitInLp := a.Have(
						"g lies in Lᵖ: some f(N) − g does, and g = f(N) − (f(N) − g)",
						"g ∈ lp_functions(Ω, S, μ, p)",
						Derive(func(b *Argument) {
							N, unitTail := b.UnpackAs[Nat](near.At(b.TermAs[Real]("&1")))
							recovered := b.Have(
								"f(N) − (f(N) − g) is g",
								"(λx:A. f(N, x) - (f(N, x) - g(x))) = g",
								Funext(),
								ByArith())
							b.Show(
								"a difference of two functions of Lᵖ",
								By(
									measure,
									exponent,
									inLp.At(N),
									unitTail.At(N),
									nat_order.LessEqRefl,
									recovered,
									At(
										lpDifference,
										Ω,
										S,
										μ,
										p,
										b.TermAs[Fun[A, Complex]]("f(N)"),
										b.TermAs[Fun[A, Complex]]("λx:A. f(N, x) - g(x)"))))
						}))
					seminormLimit := a.Have(
						"and ‖f(n) − g‖ₚ → 0: from some N on it is at most ε/2 < ε",
						"(λn:num. lp_seminorm(Ω, S, μ, p, λx:A. f(n, x) - g(x))) ⟶ &0",
						Simp(Fwd(real_sequences.RealConvergesToDef)),
						Derive(func(b *Argument) {
							b.FixAs[Real]("ε")
							positiveε := b.Assume()
							half := b.Have(
								"ε/2 is positive",
								"&0 < ε / &2",
								ByArith(positiveε))
							N, halfTail := b.UnpackAs[Nat](GroupPremises(half, near.At(b.TermAs[Real]("ε / &2"))))
							b.Take(N)
							n := b.FixAs[Nat]("n")
							late := b.Assume()
							b.Show(
								"‖f(n) − g‖ₚ is nonnegative and at most ε/2",
								ByArith(
									positiveε,
									late,
									halfTail.At(n),
									LpSeminormNonneg.At(Ω, S, μ, p, b.TermAs[Fun[A, Complex]]("λx:A. f(n, x) - g(x)"))))
						}))
					a.Show(
						"g lies in Lᵖ, and the whole sequence converges to it in the seminorm",
						By(limitInLp, seminormLimit))
				})
			return ctx.Theorem(headline,
				func(
					a *Argument,
					Ω *Expr[Set[A]],
					S *Expr[Set[Set[A]]],
					μ *Arrow[Set[A], ExtendedNonnegReal],
					p *Expr[Real],
					G *Expr[Set[Set[A]]],
					f *Arrow2[Nat, A, Complex],
					measure, exponent, sigmaG, subSigma, terms, cauchy Fact,
				) {
					positive := a.Have(
						"the exponent is positive",
						"&0 < p",
						ByArith(exponent))
					// f is Cauchy for the distance ‖u − v‖ₚ.
					seminormCauchy := a.Simplified(cauchy, Fwd(LpDistance))
					q, qDef := a.LetAs[Real]("q", "&1 / &2")
					qPositive := a.Have(
						"q = 1/2 is positive",
						"&0 < q",
						ByArith(qDef))
					qBelowOne := a.Have(
						"and below 1",
						"q < &1",
						ByArith(qDef))
					weightsPositive := a.Have(
						"so every qⁿ is positive",
						"∀n:num. &0 < q ^ n",
						a.ForEach(func(n *Expr[Nat]) Action {
							return By(qPositive, real_pow.PowPos)
						}))
					// A seminorm below t^(1 + 1/p) has its pth power below tᵖ·t, which
					// Markov's inequality turns into a set of measure at most t off which
					// the function is below t.
					r, rDef := a.LetAs[Fun[Nat, Real]](
						"r", "λn:num. real_rpow(real_rpow(q ^ n, p) * q ^ n, real_inv(p))")
					tolerancesPositive := a.Have(
						"the tolerance r(n) = ((qⁿ)ᵖ·qⁿ)^(1/p), which is t^(1+1/p) at t = qⁿ, "+
							"chosen so that Markov's inequality gives μ(E(n)) ≤ qⁿ, is positive",
						"∀n:num. &0 < r(n)",
						Derive(func(b *Argument) {
							n := b.FixAs[Nat]("n")
							b.Show(
								"qⁿ and (qⁿ)ᵖ are positive, so is their product and its (1/p)th power",
								ByArith(
									rDef,
									weightsPositive.At(n),
									real_rpow.RpowPositive.At(b.TermAs[Real]("q ^ n"), p),
									real_rpow.RpowPositive.At(
										b.TermAs[Real]("real_rpow(q ^ n, p) * q ^ n"),
										b.TermAs[Real]("real_inv(p)"))))
						}))
					σ, selection := a.ObtainAs[Fun[Nat, Nat]](
						"choose σ strictly increasing, any two terms from σ(j) on within r(j) of each other",
						"∃σ:(num → num). "+
							"    (∀j:num. σ(j) < σ(j + 1)) ∧ "+
							"    (∀j m n:num. σ(j) ≤ m ∧ σ(j) ≤ n ⇒ lp_seminorm(Ω, S, μ, p, λx:A. f(m, x) - f(n, x)) < r(j))",
						By(
							seminormCauchy,
							tolerancesPositive,
							complete_metric.CauchyTailSelection.At(
								a.TermAs[Set[Fun[A, Complex]]]("lp_function_module(Ω, S, μ, p).carrier"),
								a.TermAs[Fun2[Fun[A, Complex], Fun[A, Complex], Real]](
									"λu:(A → complex). λv:(A → complex). lp_seminorm(Ω, S, μ, p, λx:A. u(x) - v(x))"),
								f,
								r)))
					selected := a.Conjuncts(
						selection,
						"σ is strictly increasing",
						"from σ(j) on, any two terms are within r(j) of each other")
					_, incrementsDef := a.LetAs[Fun2[Nat, A, Complex]](
						"increments",
						"λn:num. λx:A. f(σ(n + 1), x) - f(σ(n), x)")
					E, EDef := a.LetAs[Fun[Nat, Set[A]]](
						"E",
						"λn:num. "+
							"    {x:A | "+
							"        x ∈ Ω ∧ "+
							"        extended_of_real(real_rpow(q ^ n, p)) ≤ extended_of_real(«absPow»(p, increments(n), x))}")
					incrementsIn := a.Have(
						"each increment f(σ(n + 1)) − f(σ(n)) lies in Lᵖ and is G-measurable, as the two terms are",
						"∀n:num. increments(n) ∈ lp_functions(Ω, S, μ, p) ∧ complex_measurable(Ω, G, increments(n))",
						Derive(func(b *Argument) {
							b.FixAs[Nat]("n")
							later := b.TermAs[Fun[A, Complex]]("f(σ(n + 1))")
							earlier := b.TermAs[Fun[A, Complex]]("f(σ(n))")
							b.Show(
								"a difference of two such functions",
								By(
									incrementsDef,
									terms.At(b.TermAs[Nat]("σ(n + 1)")),
									terms.At(b.TermAs[Nat]("σ(n)")),
									measure,
									exponent,
									sigmaG,
									At(lpDifference, Ω, S, μ, p, later, earlier),
									complex_measure_integral.ComplexMeasurableSub.At(Ω, G, later, earlier)))
						}))
					smallIncrements := a.Have(
						"σ(n) and σ(n + 1) both lie from σ(n) on, so ‖increments(n)‖ₚ < r(n) = ((qⁿ)ᵖ·qⁿ)^(1/p)",
						"∀n:num. "+
							"    lp_seminorm(Ω, S, μ, p, increments(n)) < real_rpow(real_rpow(q ^ n, p) * q ^ n, real_inv(p))",
						Derive(func(b *Argument) {
							n := b.FixAs[Nat]("n")
							b.Show(
								"the selection at σ(n + 1) and σ(n)",
								ByArith(
									incrementsDef,
									rDef,
									selected[0].At(n),
									selected[1].At(n, b.TermAs[Nat]("σ(n + 1)"), b.TermAs[Nat]("σ(n)"))))
						}))
					events := a.Have(
						"by Markov's inequality at t = qⁿ, E(n) lies in G "+
							"with μ(E(n)) ≤ qⁿ, and off it |increments(n)| < qⁿ",
						"∀n:num. "+
							"    E(n) ∈ G ∧ "+
							"    μ(E(n)) ≤ extended_of_real(q ^ n) ∧ "+
							"    (∀x:A. x ∈ Ω ∧ x ∉ E(n) ⇒ |increments(n, x)| < q ^ n)",
						Derive(func(b *Argument) {
							n := b.FixAs[Nat]("n")
							b.Show(
								"Markov's bound for increments(n) at the level qⁿ",
								By(
									Normalized,
									EDef,
									measure,
									sigmaG,
									positive,
									weightsPositive.At(n),
									incrementsIn.At(n),
									smallIncrements.At(n),
									At(
										markovBound,
										Ω,
										S,
										G,
										μ,
										p,
										b.TermAs[Real]("q ^ n"),
										b.TermAs[Fun[A, Complex]]("increments(n)"))))
						}))
					seriesFinite := a.Have(
						"so Σ μ(E(n)) ≤ Σ qⁿ = 1/(1 − q) is finite",
						"extended_series(λn:num. μ(E(n))) ≠ extended_infinity",
						ByArith(
							qPositive,
							qBelowOne,
							events,
							extended_nonneg_real.SeriesMono.At(
								a.TermAs[Fun[Nat, ExtendedNonnegReal]]("λn:num. μ(E(n))"),
								a.TermAs[Fun[Nat, ExtendedNonnegReal]]("λn:num. extended_of_real(q ^ n)")),
							extended_nonneg_real.SeriesGeometricRatio.At(q),
							extended_nonneg_real.LeInfinity,
							extended_nonneg_real.LeAntisym,
							extended_nonneg_real.OfRealNotInfinity))
					finitelyMany := a.Have(
						"by Borel–Cantelli for μ on the sub-σ-algebra G, "+
							"almost every point lies in only finitely many E(n)",
						"measure_ae(Ω, G, μ, λx:A. ∃N:num. ∀n:num. N ≤ n ⇒ x ∉ E(n))",
						By(
							measure,
							sigmaG,
							subSigma,
							measure_space.SubSigmaMeasure.At(Ω, S, μ, G),
							events,
							seriesFinite,
							measure_space.BorelCantelli.At(Ω, G, μ, E)))
					D, null := a.ObtainAs[Set[A]](
						"so the points of Ω in infinitely many E(n) lie in a μ-null set D of G",
						"∃D:set(A). "+
							"    D ∈ G ∧ μ(D) = extended_of_real(&0) ∧ {x:A | x ∈ Ω ∧ ¬(∃N:num. ∀n:num. N ≤ n ⇒ x ∉ E(n))} ⊆ D",
						By(
							finitelyMany,
							measure_space.AlmostEverywhereDef.At(
								Ω,
								G,
								μ,
								a.TermAs[Set[A]]("λx:A. ∃N:num. ∀n:num. N ≤ n ⇒ x ∉ E(n)")),
							measure_space.NullSetDef.At(
								Ω,
								G,
								μ,
								a.TermAs[Set[A]]("{x:A | x ∈ Ω ∧ ¬(∃N:num. ∀n:num. N ≤ n ⇒ x ∉ E(n))}"))))
					nullSet := a.Conjuncts(
						null,
						"D lies in G",
						"D is μ-null",
						"every point of Ω in infinitely many E(n) lies in D")
					convergesOffD := a.Have(
						"off D, f(σ(n), x) converges: its steps are eventually below qⁿ",
						"∀x:A. x ∈ Ω ∧ x ∉ D ⇒ ∃l:complex. (λn:num. f(σ(n), x)) ⟶ l",
						Derive(func(b *Argument) {
							b.FixAs[A]("x")
							offD := b.Assume()
							N, eventually := b.ObtainAs[Nat](
								"x lies in no E(n) from some N on",
								"∃N:num. ∀n:num. N ≤ n ⇒ x ∉ E(n)",
								BySets(offD, nullSet[2]))
							steps := b.Have(
								"so from N on |f(σ(n + 1), x) − f(σ(n), x)| ≤ qⁿ",
								"∀n:num. N ≤ n ⇒ |f(σ(n + 1), x) - f(σ(n), x)| ≤ q ^ n",
								Derive(func(c *Argument) {
									n := c.FixAs[Nat]("n")
									late := c.Assume()
									c.Show(
										"x lies in Ω and, from N on, not in E(n), off which |increments(n, x)| < qⁿ",
										ByArith(incrementsDef, offD, late, eventually.At(n), events.At(n)))
								}))
							b.Show(
								"a complex sequence with eventually geometric steps converges",
								ByArith(
									qPositive,
									qBelowOne,
									steps,
									complex_topology.GeometricStepsConverge.At(
										b.TermAs[Fun[Nat, Complex]]("λn:num. f(σ(n), x)"),
										q,
										N)))
						}))
					g, limit := a.ObtainAs[Fun[A, Complex]](
						"so f(σ(n)) has a G-measurable limit g off D, zero outside Ω",
						"∃g:(A → complex). "+
							"    complex_measurable(Ω, G, g) ∧ "+
							"    (∀x:A. x ∉ Ω ⇒ g(x) = &0) ∧ "+
							"    (∀x:A. x ∈ Ω ∧ x ∉ D ⇒ (λn:num. f(σ(n), x)) ⟶ g(x))",
						By(
							sigmaG,
							nullSet[0],
							terms,
							convergesOffD,
							complex_measure_integral.ComplexMeasurableLimitOffNull.At(
								Ω,
								D,
								G,
								a.TermAs[Fun2[Nat, A, Complex]]("λn:num. f(σ(n))"))))
					limitParts := a.Conjuncts(
						limit,
						"g is G-measurable",
						"g vanishes off Ω",
						"off D, f(σ(n)) → g")
					DinS := a.Have(
						"D lies in S as well, G being contained in S",
						"D ∈ S",
						BySets(nullSet[0], subSigma))
					aeLimit := a.Have(
						"so f(σ(n)) → g almost everywhere for μ on S",
						"measure_ae(Ω, S, μ, λx:A. (λn:num. f(σ(n), x)) ⟶ g(x))",
						By(
							DinS,
							nullSet[1],
							limitParts[2],
							measure_space.AEOffNullSet.At(Ω, S, μ, D),
							measure_space.AEMono.At(
								Ω,
								S,
								μ,
								a.TermAs[Set[A]]("λx:A. x ∉ D"),
								a.TermAs[Set[A]]("λx:A. (λn:num. f(σ(n), x)) ⟶ g(x)"))))
					gInG := a.Have(
						"g is a G-measurable function vanishing off Ω",
						"g ∈ measurable_functions(Ω, G)",
						BySets(limitParts[0], limitParts[1], almost_everywhere_function.MeasurableFunctionsDef.At(Ω, G)))
					cauchyTails := a.Unfolded(seminormCauchy, complete_metric.MetricCauchyDef)
					lpLimit := a.Have(
						"so g, S-measurable as G ⊆ S, lies in Lᵖ, and f(n) → g in the seminorm",
						"g ∈ lp_functions(Ω, S, μ, p) ∧ (λn:num. lp_seminorm(Ω, S, μ, p, λx:A. f(n, x) - g(x))) ⟶ &0",
						By(
							measure,
							exponent,
							subSigma,
							gInG,
							almost_everywhere_function.MeasurableFunctionsSubSigma.At(Ω, S, G, g),
							selected[0],
							aeLimit,
							cauchyTails,
							At(cauchyLimit, Ω, S, μ, p, f, g, σ)))
					a.Take(g)
					a.Take(σ)
					a.Show(
						"g and σ: where f(σ(n)) → g, which is almost everywhere, |f(σ(n)) − g| → 0",
						By(
							lpLimit,
							limitParts[0],
							selected[0],
							aeLimit,
							complex_topology.LimitIffDistanceToZero,
							measure_space.AEMono.At(
								Ω,
								S,
								μ,
								a.TermAs[Set[A]]("λx:A. (λn:num. f(σ(n), x)) ⟶ g(x)"),
								a.TermAs[Set[A]]("λx:A. (λn:num. |f(σ(n), x) - g(x)|) ⟶ &0"))))
				})
		}),
})}
