package idele_class

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/class_number"
	"github.com/euc-ai/xugo/library/registry"
)

var RayClass = rayClassThm{family.Add(registry.ProofEntry{
	Name: "RayClass",
	Key:  "prop_81cdd0e31d231422",
	Reading: "The idèle quotient for a ray modulus with real sign conditions " +
		"is finite and has ideal representatives. A subgroup containing the ray " +
		"subgroup and almost all prime uniformizers is the whole group.",
	Deps: []registry.EntryLike{
		IdeleNormQuotient,
		class_number.ClassNumberFinite,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(complex). ∀T:(set(complex) → num).",
		Hypotheses: []string{
			"nf_host(K)",
			"finite(fun_support(0, T))",
		},
		Conclusion: "subgroup(idele_group(K), idele_ray(K, T)) ∧ " +
			"finite(left_cosets(idele_group(K).mul, idele_carrier(K), idele_ray(K, T))) ∧ " +
			"(∀H:set(prod(set(complex) → complex, (complex → complex) → complex)). " +
			"    subgroup(idele_group(K), H) ∧ " +
			"    idele_ray(K, T) ⊆ H ∧ " +
			"    finite({P:set(complex) | nf_prime(K, P) ∧ idele_uniformizer(K, P) ∉ H}) ⇒ " +
			"    H = idele_carrier(K)) ∧ " +
			"(∃h:(set(complex) → set(prod(set(complex) → complex, (complex → complex) → complex))). " +
			"    image(h, " +
			"        {I:set(complex) | " +
			"            ring_ideal(nf_integers(K), I) ∧ " +
			"            I ≠ {complex_of_real(&0)} ∧ " +
			"            (∀P:set(complex). nf_prime(K, P) ∧ 0 < T(P) ⇒ ¬(I ⊆ P))}) = " +
			"    left_cosets(idele_group(K).mul, idele_carrier(K), idele_ray(K, T)) ∧ " +
			"    (∀P:set(complex). " +
			"        nf_prime(K, P) ∧ T(P) = 0 ⇒ " +
			"        h(P) = left_coset(idele_group(K).mul, idele_uniformizer(K, P), idele_ray(K, T))) ∧ " +
			"    (∀I J:set(complex). " +
			"        ring_ideal(nf_integers(K), I) ∧ " +
			"        ring_ideal(nf_integers(K), J) ∧ " +
			"        I ≠ {complex_of_real(&0)} ∧ " +
			"        J ≠ {complex_of_real(&0)} ∧ " +
			"        (∀P:set(complex). nf_prime(K, P) ∧ 0 < T(P) ⇒ ¬(I ⊆ P) ∧ ¬(J ⊆ P)) ⇒ " +
			"        h(ideal_mul(nf_integers(K), I, J)) = set_mul(idele_group(K).mul, h(I), h(J)) ∧ " +
			"        (h(I) = h(J) ⇔ " +
			"            ∃a:complex. " +
			"                a ∈ field_units(K).carrier ∧ " +
			"                I = image(K.mul(a), J) ∧ " +
			"                (∀u:(complex → complex). u ∈ nf_real_places(K) ⇒ &0 < re(u(a))) ∧ " +
			"                (∀P:set(complex). " +
			"                    nf_prime(K, P) ∧ 0 < T(P) ⇒ " +
			"                    a = &1 ∨ int_of_num(T(P)) ≤ nf_order(K, P, a - &1)))))",
	},
		"Use weak approximation and the Chinese remainder theorem for the local "+
			"congruences and signs. The residue unit groups and ideal class group are finite. "+
			"Avoid any prescribed finite set of primes when choosing ideal representatives."),
})}
