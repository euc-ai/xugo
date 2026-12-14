package k_theory

import (
	"github.com/euc-ai/xugo/library/registry"
)

var virtualDef = virtualDefThm{family.Define(registry.DefEntry{
	Name:  "virtualDef",
	Key:   "prop_14cd5c8389cbb226",
	Deps:  []registry.EntryLike{VirtualBundleData.Fields[0], VirtualBundleData.Fields[1]},
	Const: "k_virtual_bundle",
	Type:  "set(set(A)) → virtual_bundle(A) → bool",
	Equations: []string{
		"∀T:set(set(A)). ∀v:virtual_bundle(A). " +
			"    k_virtual_bundle(T, v) ⇔ " +
			"    continuous_projection_bundle(T, v.pos) ∧ continuous_projection_bundle(T, v.neg)",
	},
})}

var StableDef = stableDefThm{family.Define(registry.DefEntry{
	Name:  "StableDef",
	Key:   "prop_51fdbd741e158eb3",
	Deps:  []registry.EntryLike{virtualDef, VirtualBundleData.Fields[0], VirtualBundleData.Fields[1]},
	Const: "k_stable_equivalent",
	Type:  "set(set(A)) → virtual_bundle(A) → virtual_bundle(A) → bool",
	Equations: []string{
		"∀T:set(set(A)). ∀u v:virtual_bundle(A). " +
			"    k_stable_equivalent(T, u, v) ⇔ " +
			"    k_virtual_bundle(T, u) ∧ " +
			"    k_virtual_bundle(T, v) ∧ " +
			"    ∃R:projection_bundle_ops(A). " +
			"        continuous_projection_bundle(T, R) ∧ " +
			"        projection_isomorphic(T, " +
			"            projection_sum(projection_sum(u.pos, v.neg), R), " +
			"            projection_sum(projection_sum(v.pos, u.neg), R))",
	},
})}

var ClassDef = classDefThm{family.Define(registry.DefEntry{
	Name:  "ClassDef",
	Key:   "prop_c4e000b43909ec7b",
	Deps:  []registry.EntryLike{StableDef},
	Const: "k_class",
	Type:  "set(set(A)) → virtual_bundle(A) → set(virtual_bundle(A))",
	Equations: []string{
		"∀T:set(set(A)). ∀v:virtual_bundle(A). " +
			"    k_class(T, v) = {u:virtual_bundle(A) | k_stable_equivalent(T, v, u)}",
	},
})}

var addRepresentativeDef = addRepresentativeDefThm{family.Define(registry.DefEntry{
	Name: "addRepresentativeDef",
	Key:  "prop_e832b8f34d87ab65",
	Deps: []registry.EntryLike{
		VirtualBundleData.Inj,
		VirtualBundleData.Fields[0],
		VirtualBundleData.Fields[1],
	},
	Const: "k_virtual_add",
	Type:  "virtual_bundle(A) → virtual_bundle(A) → virtual_bundle(A)",
	Equations: []string{
		"∀u v:virtual_bundle(A). " +
			"    k_virtual_add(u, v) = mk_virtual(projection_sum(u.pos, v.pos), projection_sum(u.neg, v.neg))",
	},
})}

var multiplyRepresentativeDef = multiplyRepresentativeDefThm{family.Define(registry.DefEntry{
	Name: "multiplyRepresentativeDef",
	Key:  "prop_263a93ef44bb99b",
	Deps: []registry.EntryLike{
		VirtualBundleData.Inj,
		VirtualBundleData.Fields[0],
		VirtualBundleData.Fields[1],
	},
	Const: "k_virtual_multiply",
	Type:  "virtual_bundle(A) → virtual_bundle(A) → virtual_bundle(A)",
	Equations: []string{
		"∀u v:virtual_bundle(A). " +
			"    k_virtual_multiply(u, v) = " +
			"    mk_virtual( " +
			"        projection_sum(projection_tensor(u.pos, v.pos), projection_tensor(u.neg, v.neg)), " +
			"        projection_sum(projection_tensor(u.pos, v.neg), projection_tensor(u.neg, v.pos)))",
	},
})}

var AddDef = addDefThm{family.Define(registry.DefEntry{
	Name:  "AddDef",
	Key:   "prop_c523cf254d741b95",
	Deps:  []registry.EntryLike{ClassDef, addRepresentativeDef},
	Const: "k_add",
	Type:  "set(set(A)) → set(virtual_bundle(A)) → set(virtual_bundle(A)) → set(virtual_bundle(A))",
	Equations: []string{
		"∀T:set(set(A)). ∀C D:set(virtual_bundle(A)). " +
			"    k_add(T, C, D) = " +
			"    induced_map(λu:virtual_bundle(A). " +
			"            induced_map(λv:virtual_bundle(A). k_class(T, k_virtual_add(u, v)), D), " +
			"        C)",
	},
})}

var NegateDef = negateDefThm{family.Define(registry.DefEntry{
	Name: "NegateDef",
	Key:  "prop_af4cbb6523d5a01a",
	Deps: []registry.EntryLike{
		ClassDef,
		VirtualBundleData.Inj,
		VirtualBundleData.Fields[0],
		VirtualBundleData.Fields[1],
	},
	Const: "k_negate",
	Type:  "set(set(A)) → set(virtual_bundle(A)) → set(virtual_bundle(A))",
	Equations: []string{
		"∀T:set(set(A)). ∀C:set(virtual_bundle(A)). " +
			"    k_negate(T, C) = induced_map(λu:virtual_bundle(A). k_class(T, mk_virtual(u.neg, u.pos)), C)",
	},
})}

var MultiplyDef = multiplyDefThm{family.Define(registry.DefEntry{
	Name:  "MultiplyDef",
	Key:   "prop_b5efea1e69451899",
	Deps:  []registry.EntryLike{ClassDef, multiplyRepresentativeDef},
	Const: "k_multiply",
	Type:  "set(set(A)) → set(virtual_bundle(A)) → set(virtual_bundle(A)) → set(virtual_bundle(A))",
	Equations: []string{
		"∀T:set(set(A)). ∀C D:set(virtual_bundle(A)). " +
			"    k_multiply(T, C, D) = " +
			"    induced_map(λu:virtual_bundle(A). " +
			"            induced_map(λv:virtual_bundle(A). k_class(T, k_virtual_multiply(u, v)), D), " +
			"        C)",
	},
})}

var RingDef = ringDefThm{family.Define(registry.DefEntry{
	Name: "RingDef",
	Key:  "prop_287e34791ca2a99a",
	Deps: []registry.EntryLike{
		VirtualBundleData.Inj,
		virtualDef,
		StableDef,
		ClassDef,
		AddDef,
		NegateDef,
		MultiplyDef,
	},
	Const: "k_ring",
	Type:  "set(set(A)) → ring_ops(set(virtual_bundle(A)))",
	Equations: []string{
		"∀T:set(set(A)). " +
			"    k_ring(T) = " +
			"    mk_ring(k_add(T), " +
			"        k_class(T, mk_virtual(projection_trivial(T, 0), projection_trivial(T, 0))), " +
			"        k_negate(T), " +
			"        k_multiply(T), " +
			"        k_class(T, mk_virtual(projection_trivial(T, 1), projection_trivial(T, 0))), " +
			"        λC:set(virtual_bundle(A)). λD:set(virtual_bundle(A)). k_add(T, C, k_negate(T, D)), " +
			"        quotient_on({v:virtual_bundle(A) | k_virtual_bundle(T, v)}, k_stable_equivalent(T)))",
	},
})}

var PullbackDef = pullbackDefThm{family.Define(registry.DefEntry{
	Name: "PullbackDef",
	Key:  "prop_45dd68c072bbfef1",
	Deps: []registry.EntryLike{
		ClassDef,
		VirtualBundleData.Inj,
		VirtualBundleData.Fields[0],
		VirtualBundleData.Fields[1],
	},
	Const: "k_pullback",
	Type:  "set(set(A)) → (A → B) → set(virtual_bundle(B)) → set(virtual_bundle(A))",
	Equations: []string{
		"∀T:set(set(A)). ∀f:(A → B). ∀C:set(virtual_bundle(B)). " +
			"    k_pullback(T, f, C) = " +
			"    induced_map(λv:virtual_bundle(B). " +
			"            k_class(T, " +
			"                mk_virtual(projection_pullback(T, f, v.pos), " +
			"                    projection_pullback(T, f, v.neg))), " +
			"        C)",
	},
})}

var RankDef = rankDefThm{family.Define(registry.DefEntry{
	Name:  "RankDef",
	Key:   "prop_1506734aca18ddaa",
	Deps:  []registry.EntryLike{VirtualBundleData.Fields[0], VirtualBundleData.Fields[1]},
	Const: "k_rank",
	Type:  "set(virtual_bundle(A)) → A → int",
	Equations: []string{
		"∀C:set(virtual_bundle(A)). ∀x:A. " +
			"    k_rank(C, x) = " +
			"    induced_map(λv:virtual_bundle(A). " +
			"            int_of_num(projection_rank(v.pos, x)) - int_of_num(projection_rank(v.neg, x)), " +
			"        C)",
	},
})}
