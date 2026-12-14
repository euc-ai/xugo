package idele_class

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/class_number"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/local_fields"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/separable_trace_norm"
	"github.com/euc-ai/xugo/library/proofs/complex/group_character"
	"github.com/euc-ai/xugo/library/registry"
)

var IdeleNormQuotient = ideleNormQuotientThm{family.Add(registry.ProofEntry{
	Name: "IdeleNormQuotient",
	Key:  "prop_36ebc9de04c18d19",
	Reading: "The idèle norm is a group homomorphism, sends diagonal elements " +
		"to diagonal norms and composes in towers. Principal idèles have modulus one.",
	Deps: []registry.EntryLike{
		local_fields.LocalNormOrder,
		number_field_places.ProductFormula,
		local_fields.AdicCompletion,
		local_fields.LocalResidueTower,
		local_fields.LocalGlobalDecomposition,
		separable_trace_norm.TraceNormTower,
		separable_trace_norm.TraceNormTransport,
	},
	Build: family.Card(Statement{
		Binders: "∀F E L:field_ops(complex).",
		Hypotheses: []string{
			"nf_extension(F, E)",
			"nf_extension(E, L)",
		},
		Conclusion: "group_homomorphism(idele_group(E), idele_group(F), idele_norm(F, E)) ∧ " +
			"(∀a:complex. " +
			"    a ∈ field_units(E).carrier ⇒ " +
			"    idele_norm(F, E, idele_diagonal(E, a)) = " +
			"    idele_diagonal(F, field_norm(field_ring(E), F.carrier, a))) ∧ " +
			"(∀x:prod(set(complex) → complex, (complex → complex) → complex). " +
			"    x ∈ idele_carrier(L) ⇒ idele_norm(F, L, x) = idele_norm(F, E, idele_norm(E, L, x))) ∧ " +
			"(∀a:complex. " +
			"    a ∈ field_units(F).carrier ⇒ " +
			"    real_product(nf_embeddings(F), λu:(complex → complex). |u(a)|) * " +
			"    real_product({P:set(complex) | nf_prime(F, P) ∧ nf_order(F, P, a) ≠ int_of_num(0)}, " +
			"        λP:set(complex). real_zpow(&number_ideal_norm(field_ring(F), P), -nf_order(F, P, a))) = " +
			"    &1)",
	},
		"H02 · §3 · Arith/Adele/Defs. Multiply the component norms above v after pulling them back to "+
			"the same completion. Unit norms preserve the restricted product. The local decomposition "+
			"gives compatibility on principal elements, and the scalar product formula gives their modulus."),
})}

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
		"H03 · §3 · Arith/Adele/Ray. Use weak approximation and the Chinese remainder theorem "+
			"for the local congruences and signs. The residue unit groups and ideal class group are "+
			"finite. Avoid any prescribed finite set of primes when choosing ideal representatives."),
})}

var FiniteHecke = finiteHeckeThm{family.Add(registry.ProofEntry{
	Name: "FiniteHecke",
	Key:  "prop_78061231a90e1092",
	Reading: "A finite-order continuous Hecke character factors through a ray quotient. " +
		"Its conductor has finite support and detects precisely the ramified finite places.",
	Deps: []registry.EntryLike{
		RayClass,
		group_character.CharacterSecondOrthogonality,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(complex). " +
			"∀χ:(prod(set(complex) → complex, (complex → complex) → complex) → complex).",
		Hypotheses: []string{
			"nf_host(K)",
			"finite_hecke(K, χ)",
		},
		Conclusion: "finite({P:set(complex) | nf_prime(K, P) ∧ ¬hecke_unramified(K, χ, P)}) ∧ " +
			"(∃T:(set(complex) → num). " +
			"    finite(fun_support(0, T)) ∧ " +
			"    idele_ray(K, T) ⊆ group_kernel(complex_of_real(&1), idele_carrier(K), χ) ∧ " +
			"    (∀P:set(complex). nf_prime(K, P) ⇒ (T(P) = 0 ⇔ hecke_unramified(K, χ, P)))) ∧ " +
			"(finite(fun_support(0, hecke_conductor(K, χ))) ∧ " +
			"    (∀P:set(complex). " +
			"        nf_prime(K, P) ⇒ " +
			"        hecke_depth(K, χ, P, hecke_conductor(K, χ, P)) ∧ " +
			"        (∀n:num. hecke_depth(K, χ, P, n) ⇒ hecke_conductor(K, χ, P) ≤ n)) ∧ " +
			"    (∃f:(set(prod(set(complex) → complex, (complex → complex) → complex)) → complex). " +
			"        group_character(quotient_group(idele_group(K), idele_ray(K, hecke_conductor(K, χ))), " +
			"            f) ∧ " +
			"        (∀x:prod(set(complex) → complex, (complex → complex) → complex). " +
			"            x ∈ idele_carrier(K) ⇒ " +
			"            χ(x) = f(left_coset(idele_group(K).mul, x, idele_ray(K, hecke_conductor(K, χ)))))))",
	},
		"H04 · §3 · Arith/CFT/HeckeFinite. Read finitely many local conditions from the open "+
			"kernel. Minimize the congruence depth at each finite place, keeping the real signature "+
			"conditions. Compare the resulting primitive Euler values with those for a larger modulus."),
})}
