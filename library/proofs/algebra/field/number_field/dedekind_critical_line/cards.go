package dedekind_critical_line

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_norm"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/cyclic_reciprocity"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/dedekind_zeta"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/digit_prime"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/hecke_analysis"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/ideal_norm"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/prime_excess"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/ring_of_integers"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/rational_image"
	"github.com/euc-ai/xugo/library/proofs/complex/cauchy_integral"
	"github.com/euc-ai/xugo/library/proofs/complex/riemann_zeta"
	"github.com/euc-ai/xugo/library/proofs/real/real_field"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/digit_assembly"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/erh_upper"
	"github.com/euc-ai/xugo/library/registry"
)

var RationalIdealSeries = rationalIdealSeriesThm{family.Add(registry.ProofEntry{
	Name: "RationalIdealSeries",
	Key:  "prop_22309e4cb048b682",
	Reading: "The rational image in ℝ is a number field whose nonzero integral " +
		"ideals correspond bijectively to positive integers n via (n), with norm n.",
	Deps: []registry.EntryLike{
		real_field.FieldOn,
		rational_image.RationalEmbedding,
		number_field.NumberFieldDef,
		number_field.NumberFieldScalars,
		ring_of_integers.IntegralNormInInt,
		field_norm.FieldNormScalar,
		ideal_norm.PrincipalIdealIndexAbsNorm,
	},
	Build: family.Card(
		"number_field(rational_host) ∧ "+
			"nf_integers(rational_host).carrier = integer_image(real_ring) ∧ "+
			"(∀n:num. "+
			"    0 < n ⇒ "+
			"    nf_ideals(rational_host, n) = {ideal_span(nf_integers(rational_host), {real_of_num(n)})}) ∧ "+
			"(∀I:set(real). "+
			"    ring_ideal(nf_integers(rational_host), I) ∧ I ≠ {real_of_num(0)} ⇒ "+
			"    ∃n:num. 0 < n ∧ I ∈ nf_ideals(rational_host, n))",
		"X04 · §1 · Rational. The basis {1} gives degree one and the norm of an element is the "+
			"element itself, identifying the integer ring. Choose the least positive ideal element and "+
			"use division with remainder for generation and uniqueness. Compute the principal ideal index."),
})}

var DedekindCriticalLine = dedekindCriticalLineThm{family.Add(registry.ProofEntry{
	Name: "DedekindCriticalLine",
	Key:  "prop_f38d4263e361ec12",
	Reading: "For every number field F, every zero s of its " +
		"Dedekind zeta function with 0 < Re s < 1 satisfies Re s = 1/2.",
	Deps: []registry.EntryLike{
		prime_excess.PrimeTarget,
		digit_prime.HasDigitPrimes,
		erh_upper.ArithmeticBound,
		digit_assembly.GainLowerBound,
		number_field_places.FieldHost,
		dedekind_zeta.DedekindContinuation,
	},
	Build: family.Card(Statement{
		Binders: "∀F:field_ops(A). ∀z:complex.",
		Hypotheses: []string{
			"number_field(F)",
			"&0 < re(z)",
			"re(z) < &1",
			"dedekind_zeta(F, z) = complex_of_real(&0)",
		},
		Conclusion: "re(z) = &1 / &2",
	},
		"X01 · Theorem 1.1 · Comparison/CriticalLine. Embed a counterexample in the common "+
			"host and cancel the regularizing factor on the strip. Choose the prime target, digit "+
			"data and common prices, then use the same scale and construction to obtain 6 ≤ e ≤ 5."),
})}

var RiemannHypothesis = riemannHypothesisThm{family.Add(registry.ProofEntry{
	Name:    "RiemannHypothesis",
	Key:     "prop_3e7a4c449deee6c6",
	Reading: "Every zero of the Riemann zeta function in the open critical strip has real part 1/2.",
	Deps: []registry.EntryLike{
		DedekindCriticalLine,
		RationalIdealSeries,
		dedekind_zeta.DedekindContinuation,
		riemann_zeta.ZetaContinuation,
		riemann_zeta.ZetaSums,
		cauchy_integral.IdentityTheorem,
	},
	Build: family.Card(Statement{
		Binders: "∀z:complex.",
		Hypotheses: []string{
			"&0 < re(z)",
			"re(z) < &1",
			"riemann_zeta(z) = complex_of_real(&0)",
		},
		Conclusion: "re(z) = &1 / &2",
	},
		"X02 · §1 · Rational. Reindex the rational ideal series to identify the regularizations on "+
			"Re s > 1. For a target s choose R > max(2,∣s∣²/(2 Re s)). The disk D(R,R) contains s and "+
			"2 inside the right half-plane. Apply the identity theorem and the number-field result."),
})}

var CyclicHeckeCriticalLine = cyclicHeckeCriticalLineThm{family.Add(registry.ProofEntry{
	Name: "CyclicHeckeCriticalLine",
	Key:  "prop_e296269bf669f500",
	Reading: "Every zero in the open strip of a Hecke L-function supplied " +
		"by a character of the given cyclic extension lies on the critical line.",
	Deps: []registry.EntryLike{
		DedekindCriticalLine,
		cyclic_reciprocity.CyclicCharacters,
		hecke_analysis.HeckeContinue,
		hecke_analysis.HeckeEuler,
		dedekind_zeta.DedekindContinuation,
		hecke_analysis.FiniteEulerCorrection,
	},
	Build: family.Card(Statement{
		Binders: "∀F E:field_ops(complex). " +
			"∀ψ:(prod(set(complex) → complex, (complex → complex) → complex) → complex). " +
			"∀ρ:(permutation(complex) → complex). " +
			"∀s:complex.",
		Hypotheses: []string{
			"nf_cyclic(F, E)",
			"finite_hecke(F, ψ)",
			"group_character(nf_relative_group(F, E), ρ)",
			"finite({P:set(complex) | " +
				"        nf_prime(F, P) ∧ " +
				"        (∃W:set(complex). ∃g:permutation(complex). " +
				"            W ∈ nf_fibre(F, E, P) ∧ nf_frobenius(F, E, P, W, g) ∧ hecke_value(F, ψ, P) ≠ ρ(g))})",
			"&0 < re(s)",
			"re(s) < &1",
			"hecke_l(F, ψ, s) = &0",
		},
		Conclusion: "re(s) = &1 / &2",
	},
		"X03 · Corollary 1.2part · Primes/FrobHecke. Compare the cyclic character product "+
			"with the upper zeta function on Re s > 1. Finite Euler corrections are invertible "+
			"in the strip. Continue the identity and use holomorphy of each factor there to "+
			"lift zeros to the upper zeta function. Apply the Dedekind critical-line theorem."),
})}
