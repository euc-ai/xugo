// density.go — the functions with finitely many values are dense in Lᵖ:
// a measurable function with finitely many values approximates each f in
// Lᵖ within any ε in the seminorm, the errors of a pointwise approximation
// tending to 0 in Lᵖ by dominated convergence.

package lp_space

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/function_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/submodule"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_abs"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_field"
	"github.com/euc-ai/xugo/library/proofs/measure/almost_everywhere_function"
	"github.com/euc-ai/xugo/library/proofs/measure/complex_measure_integral"
	"github.com/euc-ai/xugo/library/proofs/measure/integral_convergence"
	"github.com/euc-ai/xugo/library/proofs/measure/measure_integral"
	"github.com/euc-ai/xugo/library/proofs/measure/measure_space"
	"github.com/euc-ai/xugo/library/proofs/real/real_rpow"
	"github.com/euc-ai/xugo/library/proofs/real/real_sequences"
	"github.com/euc-ai/xugo/library/registry"
)

// SimpleDenseInLp — every function in Lᵖ is approximated within any ε in
// the seminorm by a function in Lᵖ with finitely many values on Ω. Take
// measurable sₙ with finitely many values, zero off Ω, with |f − sₙ| ≤ 2|f|
// and |f − sₙ| → 0 pointwise on Ω (ComplexSimpleApproximation). Then
// |f − sₙ|ᵖ → 0 pointwise, dominated by the integrable 2ᵖ|f|ᵖ, so by
// dominated convergence ‖f − sₙ‖ₚᵖ = ∫|f − sₙ|ᵖ → 0, and falls below εᵖ at
// some N. The error f − s_N, measurable with integrable pth power, lies in
// Lᵖ, and so does s_N = f − (f − s_N), Lᵖ being a submodule.
var SimpleDenseInLp = simpleDenseInLpThm{family.Add(registry.ProofEntry{
	Name: "SimpleDenseInLp",
	Key:  "prop_d66f9dac05ab8119",
	Build: family.Theorem(Statement{
		Binders: "∀Ω:set(A). " +
			"∀S:set(set(A)). " +
			"∀μ:(set(A) → extended_nonneg_real). " +
			"∀p:real. " +
			"∀f:(A → complex). " +
			"∀ε:real.",
		Hypotheses: []string{
			"measure_on(Ω, S, μ)",
			"&1 ≤ p",
			"f ∈ lp_functions(Ω, S, μ, p)",
			"&0 < ε",
		},
		Conclusion: "∃s:(A → complex). " +
			"    s ∈ lp_functions(Ω, S, μ, p) ∧ " +
			"    finite(image(s, Ω)) ∧ " +
			"    lp_seminorm(Ω, S, μ, p, λx:A. f(x) - s(x)) < ε",
	}, func(
		a *Argument,
		Ω *Expr[Set[A]],
		S *Expr[Set[Set[A]]],
		μ *Arrow[Set[A], ExtendedNonnegReal],
		p *Expr[Real],
		f *Arrow[A, Complex],
		ε *Expr[Real],
		measure, exponent, inLp, tolerance Fact,
	) {
		sigma := a.Simplified(measure_space.MeasureSigmaAlgebra.Read(measure))
		positive := a.Have(
			"the exponent is positive",
			"&0 < p",
			ByArith(exponent))
		fIn := a.Have(
			"f, in Lᵖ, is a measurable function vanishing off Ω",
			"f ∈ measurable_functions(Ω, S)",
			BySets(inLp, LpFunctionsDef.At(Ω, S, μ, p)))
		fParts := a.Conjuncts(
			a.Unfolded(fIn, almost_everywhere_function.MeasurableFunctionsDef),
			"f is measurable",
			"f vanishes off Ω")
		_, approximation := a.UnpackAs[Fun[Nat, Fun[A, Complex]]](
			GroupPremises(
				sigma,
				fParts[0],
				complex_measure_integral.ComplexSimpleApproximation.At(Ω, S, f)))
		s := a.Conjuncts(
			approximation,
			"each sₙ is measurable with finitely many values on Ω",
			"each sₙ vanishes off Ω",
			"|f − sₙ| ≤ 2|f| on Ω",
			"|f − sₙ| → 0 on Ω")
		errorsMeasurable := a.Have(
			"each error f − sₙ is measurable",
			"∀n:num. complex_measurable(Ω, S, λx:A. f(x) - s(n, x))",
			Derive(func(b *Argument) {
				n := b.FixAs[Nat]("n")
				b.Show(
					"as a difference of measurable functions",
					By(
						sigma,
						fParts[0],
						s[0].At(n),
						complex_measure_integral.ComplexMeasurableSub.At(
							Ω, S, f, b.TermAs[Fun[A, Complex]]("s(n)"))))
			}))
		powersMeasurable := a.Have(
			"and so is the pth power of its modulus",
			"∀n:num. real_measurable(Ω, S, λx:A. real_rpow(|f(x) - s(n, x)|, p))",
			Derive(func(b *Argument) {
				n := b.FixAs[Nat]("n")
				modulus := b.TermAs[Fun[A, Real]]("λx:A. |f(x) - s(n, x)|")
				b.Show(
					"a positive power of the measurable modulus of a measurable function",
					By(
						sigma,
						positive,
						errorsMeasurable.At(n),
						complex_measure_integral.ComplexMeasurableAbs.At(
							Ω, S, b.TermAs[Fun[A, Complex]]("λx:A. f(x) - s(n, x)")),
						RealMeasurableRpow.At(Ω, S, modulus, p)))
			}))
		powersVanish := a.Have(
			"|f − sₙ|ᵖ → 0 on Ω, a positive power of a nonnegative sequence tending to 0",
			"∀x:A. x ∈ Ω ⇒ (λn:num. real_rpow(|f(x) - s(n, x)|, p)) ⟶ &0",
			Derive(func(b *Argument) {
				x := b.FixAs[A]("x")
				inΩ := b.Assume()
				b.Show(
					"the moduli |f(x) − sₙ(x)| are nonnegative and tend to 0",
					By(
						inΩ,
						positive,
						s[3].At(x),
						complex_abs.AbsNonneg,
						real_rpow.RpowTendsToZero.At(
							b.TermAs[Fun[Nat, Real]]("λn:num. |f(x) - s(n, x)|"), p)))
			}))
		powersDominated := a.Have(
			"|f − sₙ|ᵖ ≤ (2|f|)ᵖ = 2ᵖ|f|ᵖ on Ω",
			"∀n:num. ∀x:A. x ∈ Ω ⇒ |real_rpow(|f(x) - s(n, x)|, p)| ≤ real_rpow(&2, p) * real_rpow(|f(x)|, p)",
			Derive(func(b *Argument) {
				n := b.FixAs[Nat]("n")
				x := b.FixAs[A]("x")
				inΩ := b.Assume()
				errorModulus := b.TermAs[Real]("|f(x) - s(n, x)|")
				modulus := b.TermAs[Real]("|f(x)|")
				b.Show(
					"the power is monotone in its nonnegative base and multiplicative",
					ByArith(
						inΩ,
						positive,
						s[2].At(n, x),
						complex_abs.AbsNonneg.At(b.TermAs[Complex]("f(x) - s(n, x)")),
						complex_abs.AbsNonneg.At(f.Apply(x)),
						real_rpow.RpowNonneg.At(errorModulus, p),
						real_rpow.RpowLessEqBase.At(errorModulus, b.TermAs[Real]("&2 * |f(x)|"), p),
						real_rpow.RpowMulBase.At(b.TermAs[Real]("&2"), modulus, p)))
			}))
		dominating := a.Have(
			"2ᵖ|f|ᵖ is integrable, |f|ᵖ being so for f in Lᵖ",
			"real_integrable(Ω, S, μ, λx:A. real_rpow(&2, p) * real_rpow(|f(x)|, p))",
			By(
				measure,
				LpPowerIntegral.At(Ω, S, μ, p, f),
				sigma,
				positive,
				inLp,
				measure_integral.IntegrableScale.At(
					Ω, S, μ, a.TermAs[Fun[A, Real]]("«absPow»(p, f)"), a.TermAs[Real]("real_rpow(&2, p)"))))
		errorPowers := a.TermAs[Fun[Nat, Fun[A, Real]]]("λn:num. λx:A. real_rpow(|f(x) - s(n, x)|, p)")
		dominated := a.Conjuncts(
			GroupPremises(
				measure,
				powersMeasurable,
				powersVanish,
				powersDominated,
				dominating,
				integral_convergence.DominatedConvergence.At(
					Ω,
					S,
					μ,
					errorPowers,
					a.TermAs[Fun[A, Real]]("λx:A. &0"),
					a.TermAs[Fun[A, Real]]("λx:A. real_rpow(&2, p) * real_rpow(|f(x)|, p)"))),
			"the limit 0 is integrable",
			"by dominated convergence each |f − sₙ|ᵖ is integrable",
			"and ∫|f − sₙ|ᵖ → ∫0")
		N, tail := a.ObtainAs[Nat](
			"∫0 = 0, so ∫|f − sₙ|ᵖ falls below the positive εᵖ from some N on",
			"∃N:num. ∀n:num. "+
				"    N ≤ n ⇒ "+
				"    |measure_integral(Ω, S, μ, λx:A. real_rpow(|f(x) - s(n, x)|, p)) - &0| < real_rpow(ε, p)",
			By(
				dominated[2],
				measure_integral.IntegralZero.At(Ω, S, μ),
				tolerance,
				real_rpow.RpowPositive.At(ε, p),
				real_sequences.RealConvergesToDef.At(
					a.TermAs[Fun[Nat, Real]](
						"λn:num. measure_integral(Ω, S, μ, λx:A. real_rpow(|f(x) - s(n, x)|, p))"),
					a.TermAs[Real]("&0"))))
		errorN := a.TermAs[Fun[A, Complex]]("λx:A. f(x) - s(N, x)")
		errorVanishes := a.Have(
			"the error f − s_N vanishes off Ω, as f and s_N do",
			"∀x:A. x ∉ Ω ⇒ f(x) - s(N, x) = &0",
			a.ForEach(func(x *Expr[A]) Action {
				return ByArith(fParts[1].At(x), s[1].At(N, x))
			}))
		errorMeasurable := a.Have(
			"so f − s_N, being measurable, is a measurable function vanishing off Ω",
			"(λx:A. f(x) - s(N, x)) ∈ measurable_functions(Ω, S)",
			BySets(
				errorsMeasurable.At(N),
				errorVanishes,
				almost_everywhere_function.MeasurableFunctionsDef.At(Ω, S)))
		errorInLp := a.Have(
			"and, its pth power being integrable, f − s_N lies in Lᵖ",
			"(λx:A. f(x) - s(N, x)) ∈ lp_functions(Ω, S, μ, p)",
			By(errorMeasurable, dominated[1].At(N), LpFunctionsOfIntegrablePower.At(Ω, S, μ, p, errorN)))
		lpSubmodule := a.Have(
			"the functions of Lᵖ form a submodule of the measurable functions",
			"submodule(complex_ring, measurable_function_module(Ω, S), lp_functions(Ω, S, μ, p))",
			By(measure, exponent, LpSeminorm.At(Ω, S, μ, p)))
		moduleDifference := a.Have(
			"in the measurable function module, f minus g is the pointwise difference f − g",
			"∀g:(A → complex). "+
				"    measurable_function_module(Ω, S).add(f, measurable_function_module(Ω, S).neg(g)) = "+
				"    (λx:A. f(x) - g(x))",
			Simp(
				Fwd(almost_everywhere_function.MeasurableFunctionModuleDef),
				Fwd(module_record.RestrictModuleDef),
				Fwd(function_module.FunctionModuleDef),
				Fwd(module_record.ModAddDef),
				Fwd(module_record.ModNegDef),
				Fwd(function_module.FunAddDef),
				Fwd(function_module.FunNegDef),
				Fwd(complex_field.ComplexRingDef),
				Fwd(complex_field.ComplexSubDef)),
			Basic())
		recovered := a.Have(
			"f − (f − s_N) is s_N",
			"(λx:A. f(x) - (f(x) - s(N, x))) = s(N)",
			Funext(),
			ByArith())
		approximantInLp := a.Have(
			"so s_N = f − (f − s_N) lies in Lᵖ, a submodule being closed under differences",
			"s(N) ∈ lp_functions(Ω, S, μ, p)",
			By(
				lpSubmodule,
				inLp,
				errorInLp,
				moduleDifference.At(errorN),
				recovered,
				submodule.SubmoduleSub.At(
					a.TermAs[module_record.RingOps[Complex]]("complex_ring"),
					a.TermAs[module_record.ModuleOps[Complex, Fun[A, Complex]]]("measurable_function_module(Ω, S)"),
					a.TermAs[Set[Fun[A, Complex]]]("lp_functions(Ω, S, μ, p)"),
					f,
					errorN)))
		seminorm := a.TermAs[Real]("lp_seminorm(Ω, S, μ, p, λx:A. f(x) - s(N, x))")
		errorPower := a.Conjuncts(
			GroupPremises(sigma, positive, errorInLp, LpPowerIntegral.At(Ω, S, μ, p, errorN)),
			"|f − s_N|ᵖ is integrable",
			"with integral ‖f − s_N‖ₚᵖ")
		close := a.Have(
			"‖f − s_N‖ₚᵖ = ∫|f − s_N|ᵖ < εᵖ, so ‖f − s_N‖ₚ < ε, the pth power being monotone",
			"lp_seminorm(Ω, S, μ, p, λx:A. f(x) - s(N, x)) < ε",
			ByArith(
				tolerance,
				positive,
				tail.At(N),
				errorPower[1],
				real_rpow.RpowLessEqBase.At(ε, seminorm, p)))
		a.Take(a.TermAs[Fun[A, Complex]]("s(N)"))
		a.Show(
			"s_N lies in Lᵖ, takes finitely many values on Ω and is within ε of f",
			By(approximantInLp, s[0].At(N), close))
	}),
})}
