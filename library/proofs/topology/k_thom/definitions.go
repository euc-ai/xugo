package k_thom

import (
	"github.com/euc-ai/xugo/library/registry"
)

var exteriorDef = exteriorDefThm{family.Define(registry.DefEntry{
	Name:  "exteriorDef",
	Key:   "prop_ae9cffe98a244697",
	Const: "projection_exterior",
	Type:  "set(set(A)) → projection_bundle_ops(A) → num → projection_bundle_ops(A)",
	Equations: []string{
		"∀T:set(set(A)). ∀P:projection_bundle_ops(A). ∀e:num. " +
			"    projection_exterior(T, P, e) = " +
			"    mk_projection_bundle(nat_pow(2, P.size), " +
			"        λx:A. λa:num. λb:num. " +
			"            COND(x ∈ ⋃T ∧ nat_mod(card(exterior_mask(P.size, a)), 2) = e, " +
			"                exterior_power(complex_ring, P.size, P.projection(x), a, b), " +
			"                complex_of_real(&0)))",
	},
})}

var koszulMapDef = koszulMapDefThm{family.Define(registry.DefEntry{
	Name:  "koszulMapDef",
	Key:   "prop_a369e918f5f8cfd0",
	Deps:  []registry.EntryLike{exteriorDef},
	Const: "koszul_projection_map",
	Type:  "set(set(A)) → projection_bundle_ops(A) → prod(A, num → complex) → num → num → complex",
	Equations: []string{
		"∀T:set(set(A)). ∀P:projection_bundle_ops(A). ∀p:prod(A, num → complex). ∀a b:num. " +
			"    koszul_projection_map(T, P, p, a, b) = " +
			"    COND(p ∈ projection_total_space(T, P), " +
			"        module_sum(complex_add, " +
			"            complex_of_real(&0), " +
			"            {k:num | k < nat_pow(2, P.size)}, " +
			"            λk:num. " +
			"                koszul_ambient_matrix(P.size, snd(p), a, k) * " +
			"                (projection_exterior(T, P, 0)).projection(fst(p), k, b)), " +
			"        complex_of_real(&0))",
	},
})}

var koszulTripleDef = koszulTripleDefThm{family.Define(registry.DefEntry{
	Name:  "koszulTripleDef",
	Key:   "prop_cfde640ef080adbc",
	Deps:  []registry.EntryLike{exteriorDef, koszulMapDef},
	Const: "koszul_triple",
	Type:  "set(set(A)) → projection_bundle_ops(A) → relative_triple(prod(A, num → complex))",
	Equations: []string{
		"∀T:set(set(A)). ∀P:projection_bundle_ops(A). " +
			"    koszul_triple(T, P) = " +
			"    mk_kc_triple(projection_pullback(projection_total_topology(T, P), " +
			"            λp:prod(A, num → complex). fst(p), " +
			"            projection_exterior(T, P, 0)), " +
			"        projection_pullback(projection_total_topology(T, P), " +
			"            λp:prod(A, num → complex). fst(p), " +
			"            projection_exterior(T, P, 1)), " +
			"        koszul_projection_map(T, P))",
	},
})}

var CompactThomMapDef = compactThomMapDefThm{family.Define(registry.DefEntry{
	Name:  "CompactThomMapDef",
	Key:   "prop_bf27a24edabfabed",
	Deps:  []registry.EntryLike{koszulTripleDef},
	Const: "k_thom_map",
	Type: "set(set(A)) → " +
		"projection_bundle_ops(A) → " +
		"set(virtual_bundle(A)) → " +
		"set(relative_triple(prod(A, num → complex)))",
	Equations: []string{
		"∀T:set(set(A)). ∀P:projection_bundle_ops(A). ∀a:set(virtual_bundle(A)). " +
			"    k_thom_map(T, P, a) = " +
			"    induced_map(λv:virtual_bundle(A). " +
			"            kc_class(projection_total_topology(T, P), " +
			"                kc_triple_product(kc_triple_pullback(projection_total_topology(T, P), " +
			"                        λp:prod(A, num → complex). fst(p), " +
			"                        mk_kc_triple(v.pos, v.neg, λx:A. λi:num. λj:num. complex_of_real(&0))), " +
			"                    koszul_triple(T, P))), " +
			"        a)",
	},
})}

var ThomMapDef = thomMapDefThm{family.Define(registry.DefEntry{
	Name:  "ThomMapDef",
	Key:   "prop_cf4bd31ac5f3b2fc",
	Deps:  []registry.EntryLike{koszulTripleDef},
	Const: "kc_thom_map",
	Type: "set(set(A)) → " +
		"projection_bundle_ops(A) → " +
		"set(relative_triple(A)) → " +
		"set(relative_triple(prod(A, num → complex)))",
	Equations: []string{
		"∀T:set(set(A)). ∀P:projection_bundle_ops(A). ∀a:set(relative_triple(A)). " +
			"    kc_thom_map(T, P, a) = " +
			"    induced_map(λb:relative_triple(A). " +
			"            kc_class(projection_total_topology(T, P), " +
			"                kc_triple_product(kc_triple_pullback(projection_total_topology(T, P), " +
			"                        λp:prod(A, num → complex). fst(p), " +
			"                        b), " +
			"                    koszul_triple(T, P))), " +
			"        a)",
	},
})}

var IsomorphismPredicateDef = isomorphismPredicateDefThm{family.Define(registry.DefEntry{
	Name:  "IsomorphismPredicateDef",
	Key:   "prop_58686112026a15a5",
	Deps:  []registry.EntryLike{ThomMapDef},
	Const: "kc_thom_isomorphism",
	Type:  "set(set(A)) → projection_bundle_ops(A) → bool",
	Equations: []string{
		"∀T:set(set(A)). ∀P:projection_bundle_ops(A). " +
			"    kc_thom_isomorphism(T, P) ⇔ " +
			"    group_isomorphism(kc_group(T), kc_group(projection_total_topology(T, P)), kc_thom_map(T, P))",
	},
})}
