package norm_index_bounds

import (
	"github.com/euc-ai/xugo/library/registry"
)

var NfAbsoluteDef = nfAbsoluteDefThm{family.Define(registry.DefEntry{
	Name:  "NfAbsoluteDef",
	Key:   "prop_b9f54ab75014cc0b",
	Deps:  []registry.EntryLike{},
	Const: "nf_absolute",
	Type:  "field_ops(complex) → group_ops(permutation(complex))",
	Equations: []string{
		"∀F:field_ops(complex). " +
			"    nf_absolute(F) = " +
			"    galois_group(complex_field_ops, " +
			"        F.carrier, " +
			"        separable_closure(complex_field_ops, rational_image(complex_field_ops)))",
	},
})}

var NfCharacterDef = nfCharacterDefThm{family.Define(registry.DefEntry{
	Name: "NfCharacterDef",
	Key:  "prop_7a74caa36a51c817",
	Deps: []registry.EntryLike{
		NfAbsoluteDef,
	},
	Const: "nf_character",
	Type:  "field_ops(complex) → (permutation(complex) → complex) → bool",
	Equations: []string{
		"∀F:field_ops(complex). ∀ρ:(permutation(complex) → complex). " +
			"    nf_character(F, ρ) ⇔ " +
			"    group_character(nf_absolute(F), ρ) ∧ " +
			"    (∃L:field_ops(complex). " +
			"        nf_extension(F, L) ∧ " +
			"        nf_absolute(L).carrier ⊆ group_kernel(complex_of_real(&1), nf_absolute(F).carrier, ρ))",
	},
})}

var NfKernelFieldDef = nfKernelFieldDefThm{family.Define(registry.DefEntry{
	Name: "NfKernelFieldDef",
	Key:  "prop_c5c867f59a0de579",
	Deps: []registry.EntryLike{
		NfAbsoluteDef,
	},
	Const: "nf_kernel_field",
	Type:  "field_ops(complex) → (permutation(complex) → complex) → field_ops(complex)",
	Equations: []string{
		"∀F:field_ops(complex). ∀ρ:(permutation(complex) → complex). " +
			"    nf_kernel_field(F, ρ) = " +
			"    restrict_field(complex_field_ops, " +
			"        fixed_field(separable_closure(complex_field_ops, rational_image(complex_field_ops)), " +
			"            group_kernel(complex_of_real(&1), nf_absolute(F).carrier, ρ)))",
	},
})}

var NfGoodCharacterDef = nfGoodCharacterDefThm{family.Define(registry.DefEntry{
	Name: "NfGoodCharacterDef",
	Key:  "prop_e46f995593b39fff",
	Deps: []registry.EntryLike{
		NfKernelFieldDef,
	},
	Const: "nf_good_character",
	Type:  "field_ops(complex) → (permutation(complex) → complex) → set(complex) → bool",
	Equations: []string{
		"∀F:field_ops(complex). ∀ρ:(permutation(complex) → complex). ∀P:set(complex). " +
			"    nf_good_character(F, ρ, P) ⇔ " +
			"    nf_prime(F, P) ∧ " +
			"    (∀W:set(complex). " +
			"        W ∈ nf_fibre(F, nf_kernel_field(F, ρ), P) ⇒ nf_rel_e(F, nf_kernel_field(F, ρ), P, W) = 1)",
	},
})}

var NfCharacterValueDef = nfCharacterValueDefThm{family.Define(registry.DefEntry{
	Name: "NfCharacterValueDef",
	Key:  "prop_669a41bff42ab294",
	Deps: []registry.EntryLike{
		NfAbsoluteDef,
		NfKernelFieldDef,
	},
	Const: "nf_character_value",
	Type:  "field_ops(complex) → (permutation(complex) → complex) → set(complex) → complex",
	Equations: []string{
		"∀F:field_ops(complex). ∀ρ:(permutation(complex) → complex). ∀P:set(complex). " +
			"    nf_character_value(F, ρ, P) = " +
			"    εa:complex. ∃W:set(complex). ∃g:permutation(complex). " +
			"        g ∈ nf_absolute(F).carrier ∧ " +
			"        W ∈ nf_fibre(F, nf_kernel_field(F, ρ), P) ∧ " +
			"        nf_frobenius(F, " +
			"            nf_kernel_field(F, ρ), " +
			"            P, " +
			"            W, " +
			"            permutation_restrict(nf_kernel_field(F, ρ).carrier, g)) ∧ " +
			"        a = ρ(g)",
	},
})}

var NfMatchDef = nfMatchDefThm{family.Define(registry.DefEntry{
	Name: "NfMatchDef",
	Key:  "prop_d81e6652a4e9c6e5",
	Deps: []registry.EntryLike{
		NfCharacterDef,
		NfCharacterValueDef,
		NfGoodCharacterDef,
	},
	Const: "nf_match",
	Type: "field_ops(complex) → " +
		"(permutation(complex) → complex) → " +
		"(prod(set(complex) → complex, (complex → complex) → complex) → complex) → " +
		"bool",
	Equations: []string{
		"∀F:field_ops(complex). " +
			"∀ρ:(permutation(complex) → complex). " +
			"∀ψ:(prod(set(complex) → complex, (complex → complex) → complex) → complex). " +
			"    nf_match(F, ρ, ψ) ⇔ " +
			"    nf_character(F, ρ) ∧ " +
			"    finite_hecke(F, ψ) ∧ " +
			"    finite({P:set(complex) | " +
			"            nf_prime(F, P) ∧ " +
			"            ¬(nf_good_character(F, ρ, P) ∧ " +
			"                hecke_unramified(F, ψ, P) ∧ " +
			"                nf_character_value(F, ρ, P) = hecke_value(F, ψ, P))})",
	},
})}

var NfMatchableDef = nfMatchableDefThm{family.Define(registry.DefEntry{
	Name: "NfMatchableDef",
	Key:  "prop_a408a35c218a75b9",
	Deps: []registry.EntryLike{
		NfMatchDef,
	},
	Const: "nf_matchable",
	Type:  "field_ops(complex) → (permutation(complex) → complex) → bool",
	Equations: []string{
		"∀F:field_ops(complex). ∀ρ:(permutation(complex) → complex). " +
			"    nf_matchable(F, ρ) ⇔ " +
			"    ∃ψ:(prod(set(complex) → complex, (complex → complex) → complex) → complex). nf_match(F, ρ, ψ)",
	},
})}

var NfRestrictCharDef = nfRestrictCharDefThm{family.Define(registry.DefEntry{
	Name: "NfRestrictCharDef",
	Key:  "prop_e410da954e535c81",
	Deps: []registry.EntryLike{
		NfAbsoluteDef,
	},
	Const: "nf_restrict_char",
	Type: "field_ops(complex) → " +
		"(permutation(complex) → complex) → " +
		"(permutation(complex) → complex)",
	Equations: []string{
		"∀E:field_ops(complex). ∀ρ:(permutation(complex) → complex). " +
			"    nf_restrict_char(E, ρ) = λg:permutation(complex). COND(g ∈ nf_absolute(E).carrier, ρ(g), &0)",
	},
})}

var NfHeckePullDef = nfHeckePullDefThm{family.Define(registry.DefEntry{
	Name:  "NfHeckePullDef",
	Key:   "prop_76e167ccfaf68bcb",
	Deps:  []registry.EntryLike{},
	Const: "nf_hecke_pull",
	Type: "field_ops(complex) → " +
		"field_ops(complex) → " +
		"(prod(set(complex) → complex, (complex → complex) → complex) → complex) → " +
		"(prod(set(complex) → complex, (complex → complex) → complex) → complex)",
	Equations: []string{
		"∀F:field_ops(complex). " +
			"∀E:field_ops(complex). " +
			"∀ψ:(prod(set(complex) → complex, (complex → complex) → complex) → complex). " +
			"    nf_hecke_pull(F, E, ψ) = " +
			"    λx:prod(set(complex) → complex, (complex → complex) → complex). " +
			"        COND(x ∈ idele_carrier(E), ψ(idele_norm(F, E, x)), &0)",
	},
})}

var NfCharPowerDef = nfCharPowerDefThm{family.Define(registry.DefEntry{
	Name: "NfCharPowerDef",
	Key:  "prop_a53578ed7a8c1036",
	Deps: []registry.EntryLike{
		NfAbsoluteDef,
	},
	Const: "nf_char_power",
	Type: "field_ops(complex) → " +
		"(permutation(complex) → complex) → " +
		"num → " +
		"(permutation(complex) → complex)",
	Equations: []string{
		"∀F:field_ops(complex). ∀ρ:(permutation(complex) → complex). ∀n:num. " +
			"    nf_char_power(F, ρ, n) = " +
			"    λg:permutation(complex). " +
			"        COND(g ∈ nf_absolute(F).carrier, " +
			"            monoid_pow(complex_mul, complex_of_real(&1), ρ(g), n), " +
			"            &0)",
	},
})}

var NfAnnDef = nfAnnDefThm{family.Define(registry.DefEntry{
	Name: "NfAnnDef",
	Key:  "prop_8a9daa83ef28d0ae",
	Deps: []registry.EntryLike{
		NfKernelFieldDef,
	},
	Const: "nf_ann",
	Type: "field_ops(complex) → " +
		"(permutation(complex) → complex) → " +
		"set(prod(set(complex) → complex, (complex → complex) → complex) → complex)",
	Equations: []string{
		"∀F:field_ops(complex). ∀ρ:(permutation(complex) → complex). " +
			"    nf_ann(F, ρ) = " +
			"    {ψ:prod(set(complex) → complex, (complex → complex) → complex) → complex | " +
			"        finite_hecke(F, ψ) ∧ " +
			"        idele_norm_group(F, nf_kernel_field(F, ρ)) ⊆ " +
			"        group_kernel(complex_of_real(&1), idele_carrier(F), ψ)}",
	},
})}
