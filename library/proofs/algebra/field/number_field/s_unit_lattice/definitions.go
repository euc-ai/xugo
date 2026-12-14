package s_unit_lattice

import (
	"github.com/euc-ai/xugo/library/registry"
)

var SPlacesDef = sPlacesDefThm{family.Define(registry.DefEntry{
	Name:  "SPlacesDef",
	Key:   "prop_83ba2677dd90267",
	Deps:  []registry.EntryLike{},
	Const: "s_places",
	Type: "field_ops(complex) → " +
		"set(set(complex)) → " +
		"set(prod(set(complex), set(complex → complex)))",
	Equations: []string{
		"∀K:field_ops(complex). ∀S:set(set(complex)). " +
			"    s_places(K, S) = " +
			"    {z:prod(set(complex), set(complex → complex)) | " +
			"        (fst(z) ∈ S ∧ snd(z) = ∅) ∨ " +
			"        (fst(z) = ∅ ∧ " +
			"            (∃u:(complex → complex). " +
			"                u ∈ nf_embeddings(K) ∧ snd(z) = {u, λx:complex. complex_conj(u(x))}))}",
	},
})}

var SUnitsDef = sUnitsDefThm{family.Define(registry.DefEntry{
	Name:  "SUnitsDef",
	Key:   "prop_aab8b9f3860ecd2c",
	Deps:  []registry.EntryLike{},
	Const: "s_units",
	Type:  "field_ops(complex) → set(set(complex)) → set(complex)",
	Equations: []string{
		"∀K:field_ops(complex). ∀S:set(set(complex)). " +
			"    s_units(K, S) = " +
			"    {x:complex | " +
			"        x ∈ field_units(K).carrier ∧ " +
			"        (∀P:set(complex). nf_prime(K, P) ∧ P ∉ S ⇒ nf_order(K, P, x) = int_of_num(0))}",
	},
})}

var SLogDef = sLogDefThm{family.Define(registry.DefEntry{
	Name:  "SLogDef",
	Key:   "prop_f9caf32f684974ad",
	Deps:  []registry.EntryLike{},
	Const: "s_log",
	Type:  "field_ops(complex) → prod(set(complex), set(complex → complex)) → complex → real",
	Equations: []string{
		"∀K:field_ops(complex). ∀z:prod(set(complex), set(complex → complex)). ∀x:complex. " +
			"    s_log(K, z, x) = " +
			"    COND(fst(z) = ∅, " +
			"        real_sum(snd(z), λu:(complex → complex). log(|u(x)|)), " +
			"        -real_of_int(nf_order(K, fst(z), x)) * log(&number_ideal_norm(field_ring(K), fst(z))))",
	},
})}

var SActionDef = sActionDefThm{family.Define(registry.DefEntry{
	Name:  "SActionDef",
	Key:   "prop_990d08397fd8b572",
	Deps:  []registry.EntryLike{},
	Const: "s_action",
	Type: "field_ops(complex) → " +
		"permutation(complex) → " +
		"prod(set(complex), set(complex → complex)) → " +
		"prod(set(complex), set(complex → complex))",
	Equations: []string{
		"∀K:field_ops(complex). ∀g:permutation(complex). ∀z:prod(set(complex), set(complex → complex)). " +
			"    s_action(K, g, z) = " +
			"    (image(permutation_map(g), fst(z)), " +
			"        image( " +
			"            λu:(complex → complex). λx:complex. u(permutation_map(permutation_inverse(g), x)), " +
			"            snd(z)))",
	},
})}

var SGeneratorsDef = sGeneratorsDefThm{family.Define(registry.DefEntry{
	Name: "SGeneratorsDef",
	Key:  "prop_9b0700c28ef0cdf3",
	Deps: []registry.EntryLike{
		SActionDef,
		SLogDef,
		SPlacesDef,
		SUnitsDef,
	},
	Const: "s_generators",
	Type: "field_ops(complex) → " +
		"field_ops(complex) → " +
		"set(set(complex)) → " +
		"(prod(set(complex), set(complex → complex)) → complex) → " +
		"bool",
	Equations: []string{
		"∀F:field_ops(complex). " +
			"∀E:field_ops(complex). " +
			"∀S:set(set(complex)). " +
			"∀u:(prod(set(complex), set(complex → complex)) → complex). " +
			"    s_generators(F, E, S, u) ⇔ " +
			"    ∀z:prod(set(complex), set(complex → complex)). " +
			"        z ∈ s_places(E, S) ⇒ " +
			"        u(z) ∈ s_units(E, S) ∧ " +
			"        (∀g:permutation(complex). " +
			"            g ∈ nf_relative_group(F, E).carrier ⇒ " +
			"            u(s_action(E, g, z)) = permutation_map(g, u(z))) ∧ " +
			"        (1 < card(s_places(E, S)) ⇒ " +
			"            &0 < s_log(E, z, u(z)) ∧ " +
			"            (∀w:prod(set(complex), set(complex → complex)). " +
			"                w ∈ s_places(E, S) ∧ w ≠ z ⇒ s_log(E, w, u(z)) < &0))",
	},
})}

var SWordDef = sWordDefThm{family.Define(registry.DefEntry{
	Name: "SWordDef",
	Key:  "prop_b698929f6ef3f16b",
	Deps: []registry.EntryLike{
		SPlacesDef,
	},
	Const: "s_word",
	Type: "field_ops(complex) → " +
		"set(set(complex)) → " +
		"(prod(set(complex), set(complex → complex)) → complex) → " +
		"(prod(set(complex), set(complex → complex)) → int) → " +
		"complex",
	Equations: []string{
		"∀E:field_ops(complex). " +
			"∀S:set(set(complex)). " +
			"∀u:(prod(set(complex), set(complex → complex)) → complex). " +
			"∀a:(prod(set(complex), set(complex → complex)) → int). " +
			"    s_word(E, S, u, a) = " +
			"    complex_product(s_places(E, S), " +
			"        λz:prod(set(complex), set(complex → complex)). group_zpow(field_units(E), u(z), a(z)))",
	},
})}

var SOrbitsDef = sOrbitsDefThm{family.Define(registry.DefEntry{
	Name: "SOrbitsDef",
	Key:  "prop_163fc464b5895e97",
	Deps: []registry.EntryLike{
		SActionDef,
		SPlacesDef,
	},
	Const: "s_orbits",
	Type: "field_ops(complex) → " +
		"field_ops(complex) → " +
		"set(set(complex)) → " +
		"set(set(prod(set(complex), set(complex → complex))))",
	Equations: []string{
		"∀F:field_ops(complex). ∀E:field_ops(complex). ∀S:set(set(complex)). " +
			"    s_orbits(F, E, S) = image(group_orbit(nf_relative_group(F, E), s_action(E)), s_places(E, S))",
	},
})}
