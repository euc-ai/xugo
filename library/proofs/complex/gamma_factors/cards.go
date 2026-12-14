package gamma_factors

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_cpow"
	"github.com/euc-ai/xugo/library/proofs/complex/holomorphic_integral"
	"github.com/euc-ai/xugo/library/proofs/measure/complex_measure_integral"
	"github.com/euc-ai/xugo/library/proofs/measure/integral_convergence"
	"github.com/euc-ai/xugo/library/proofs/real/lebesgue_riemann"
	"github.com/euc-ai/xugo/library/proofs/real/real_integral"
	"github.com/euc-ai/xugo/library/registry"
)

var EulerGammaBound = eulerGammaBoundThm{family.Add(registry.ProofEntry{
	Name: "EulerGammaBound",
	Key:  "prop_4921f2cd94705332",
	Reading: "For σ = Re s > 0 the Euler approximants tend to the gamma " +
		"integral and their reciprocal moduli are bounded by ∣s∣ exp(σ + ∣s∣²).",
	Deps: []registry.EntryLike{
		real_integral.IntegrationByParts,
		lebesgue_riemann.LebesgueIntegralInterval,
		complex_measure_integral.ComplexDominatedConvergenceAE,
		complex_cpow.CpowHolomorphicExponent,
		complex_cpow.CpowPathDerivative,
		complex_cpow.AbsCpow,
	},
	Build: family.Card(Statement{
		Binders: "∀s:complex.",
		Hypotheses: []string{
			"&0 < re(s)",
		},
		Conclusion: "(λn:num. gamma_partial(s, n)) ⟶ gamma_mellin(s) ∧ " +
			"(∀n:num. 0 < n ⇒ &1 ≤ |gamma_partial(s, n)| * |s| * exp(re(s) + |s| ^ 2))",
	},
		"Z20 · §1 · Arith/Thesis/Local. Integrate the real and imaginary parts by parts on an "+
			"interval cut off away from zero, then remove the cutoff. Bound the finite product by "+
			"a real exponential and dominate the integral by an integrable real function."),
})}

var GammaFactors = gammaFactorsThm{family.Add(registry.ProofEntry{
	Name: "GammaFactors",
	Key:  "prop_5aa5760e0920bf3d",
	Reading: "The gamma function has the Mellin integral, recurrence, " +
		"meromorphic continuation, no zeros and an entire reciprocal. The " +
		"real and complex factors are π^(−s/2)Γ(s/2) and 2(2π)^(−s)Γ(s).",
	Deps: []registry.EntryLike{
		holomorphic_integral.HolomorphicIntegral,
		EulerGammaBound,
		integral_convergence.DominatedConvergence,
		complex_cpow.CpowHolomorphicExponent,
		complex_cpow.CpowDerivativeExponent,
		real_integral.IntegrationByParts,
		lebesgue_riemann.LebesgueIntegralInterval,
	},
	Build: family.Card(
		"∀s:complex. "+
			"    holomorphic_on(𝕌, λz:complex. complex_inv(euler_gamma(z))) ∧ "+
			"    (euler_gamma(s) = &0 ⇔ ∃n:num. s = -complex_of_real(&n)) ∧ "+
			"    (&0 < re(s) ⇒ "+
			"        (λn:num. "+
			"            complex_integral( "+
			"                λt:real. complex_cpow(complex_of_real(t), s - &1) * complex_of_real(exp(-t)), "+
			"                real_of_num(1) / real_of_num(suc(n)), "+
			"                &suc(n))) ⟶ "+
			"        euler_gamma(s)) ∧ "+
			"    (euler_gamma(s) ≠ &0 ⇒ euler_gamma(s + &1) = s * euler_gamma(s)) ∧ "+
			"    (&0 < re(s) ⇒ "+
			"        (λn:num. "+
			"            complex_integral(λt:real. "+
			"                    complex_of_real(&4 * exp(-(&2 * π * t ^ 2))) * "+
			"                    complex_cpow(complex_of_real(t), s + s - &1), "+
			"                real_of_num(1) / &suc(n), "+
			"                &suc(n))) ⟶ "+
			"        gamma_complex_place(s))",
		"Z07 · §1 · Arith/Thesis/Local. Control both tails uniformly on compact sets, "+
			"absorbing log t for differentiation. Use the Euler approximants to exclude "+
			"zeros in the right half-plane. Continue the reciprocal by the recurrence."),
})}
