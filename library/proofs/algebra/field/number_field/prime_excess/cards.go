package prime_excess

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/dedekind_zeta"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/frobenius_primes"
	"github.com/euc-ai/xugo/library/registry"
)

var AveragedConverse = averagedConverseThm{family.Add(registry.ProofEntry{
	Name: "AveragedConverse",
	Key:  "prop_777936f051b1c4ad",
	Reading: "Under the critical-line hypothesis for K, every permitted " +
		"logarithmic interval of length ℓ contains a dilation whose weighted prime " +
		"mass is at most the logarithmic measure of E times 1/[K:ℚ] + C m^(δ/1000)/√X.",
	Deps: []registry.EntryLike{
		dedekind_zeta.DedekindContinuation,
		frobenius_primes.CyclicPrimeSeries,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(complex). ∀g:permutation(complex). ∀l:real.",
		Hypotheses: []string{
			"nf_galois(K)",
			"g ∈ nf_group(K).carrier",
			"&0 < l",
			"∀z:complex. &0 < re(z) ∧ re(z) < &1 ∧ dedekind_zeta(K, z) = &0 ⇒ re(z) = real_of_num(1) / &2",
		},
		Conclusion: "∃C:real. " +
			"    &0 < C ∧ " +
			"    (∀X m d u:real. ∀E:set(real). " +
			"        real_of_num(1) ≤ X ∧ " +
			"        real_of_num(1) ≤ m ∧ " +
			"        &0 < d ∧ " +
			"        d < &1 / &1000 ∧ " +
			"        lebesgue_measurable(E) ∧ " +
			"        (∀x:real. x ∈ E ⇒ &0 < x ∧ |log(x)| ≤ d * log(m) / &1000) ∧ " +
			"        |u| ≤ d * log(m) / &1000 ∧ " +
			"        |u + l| ≤ d * log(m) / &1000 ⇒ " +
			"        ∃t:real. " +
			"            u ≤ t ∧ " +
			"            t ≤ u + l ∧ " +
			"            real_sum({p:num | nat_prime(p) ∧ exp(t) * &p / X ∈ E}, frob_mass(K, g)) ≤ " +
			"            lebesgue_integral(λx:real. COND(x ∈ E, &1 / x, &0)) * " +
			"            (&1 / &nf_degree(K) + C * exp(d * log(m) / &1000) / real_sqrt(X)))",
	},
		"Average over the dilations using a compactly supported smooth weight. Establish the required "+
			"global estimates for its explicit formula and then choose a point below the average."),
})}
