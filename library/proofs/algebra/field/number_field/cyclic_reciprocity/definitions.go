package cyclic_reciprocity

import (
	"github.com/euc-ai/xugo/library/registry"
)

var NfCyclotomicDef = nfCyclotomicDefThm{family.Define(registry.DefEntry{
	Name:  "NfCyclotomicDef",
	Key:   "prop_cbc02cf9d2b465bb",
	Deps:  []registry.EntryLike{},
	Const: "nf_cyclotomic",
	Type:  "field_ops(complex) → (permutation(complex) → complex) → num → bool",
	Equations: []string{
		"∀F:field_ops(complex). ∀ρ:(permutation(complex) → complex). ∀m:num. " +
			"    nf_cyclotomic(F, ρ, m) ⇔ " +
			"    nf_character(F, ρ) ∧ " +
			"    0 < m ∧ " +
			"    (∀g:permutation(complex). " +
			"        g ∈ nf_absolute(F).carrier ∧ " +
			"        (∀z:complex. " +
			"            monoid_pow(complex_mul, complex_of_real(&1), z, m) = &1 ⇒ " +
			"            permutation_map(g, z) = z) ⇒ " +
			"        ρ(g) = &1)",
	},
})}

var CyclicArtinDef = cyclicArtinDefThm{family.Define(registry.DefEntry{
	Name:  "CyclicArtinDef",
	Key:   "prop_ad3874bf863e983c",
	Deps:  []registry.EntryLike{},
	Const: "cyclic_artin",
	Type: "field_ops(complex) → " +
		"field_ops(complex) → " +
		"(prod(set(complex) → complex, (complex → complex) → complex) → permutation(complex)) → " +
		"bool",
	Equations: []string{
		"∀F:field_ops(complex). " +
			"∀E:field_ops(complex). " +
			"∀u:(prod(set(complex) → complex, (complex → complex) → complex) → permutation(complex)). " +
			"    cyclic_artin(F, E, u) ⇔ " +
			"    group_homomorphism(idele_group(F), nf_relative_group(F, E), u) ∧ " +
			"    image(u, idele_carrier(F)) = nf_relative_group(F, E).carrier ∧ " +
			"    group_kernel(nf_relative_group(F, E).one, idele_carrier(F), u) = idele_norm_group(F, E) ∧ " +
			"    (∀P W:set(complex). " +
			"        nf_prime(F, P) ∧ W ∈ nf_fibre(F, E, P) ∧ nf_rel_e(F, E, P, W) = 1 ⇒ " +
			"        nf_frobenius(F, E, P, W, u(idele_uniformizer(F, P))) ∧ " +
			"        (∀a:complex. " +
			"            a ∈ adic_units(F, P) ⇒ u(idele_place(F, P, a)) = nf_relative_group(F, E).one))",
	},
})}
