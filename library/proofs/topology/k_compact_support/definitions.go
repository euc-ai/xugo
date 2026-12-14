package k_compact_support

import (
	"github.com/euc-ai/xugo/library/registry"
)

var InvertibleAtDef = invertibleAtDefThm{family.Define(registry.DefEntry{
	Name:  "InvertibleAtDef",
	Key:   "prop_b73fbb6cad3f7aa",
	Const: "projection_invertible_at",
	Type: "projection_bundle_ops(A) → " +
		"projection_bundle_ops(A) → " +
		"(A → num → num → complex) → " +
		"A → " +
		"bool",
	Equations: []string{
		"∀P Q:projection_bundle_ops(A). ∀U:(A → num → num → complex). ∀x:A. " +
			"    projection_invertible_at(P, Q, U, x) ⇔ " +
			"    ∃V:(A → num → num → complex). projection_inverse_on({x}, P, Q, U, V)",
	},
})}

var TripleDef = tripleDefThm{family.Define(registry.DefEntry{
	Name: "TripleDef",
	Key:  "prop_db7e9130005725ea",
	Deps: []registry.EntryLike{
		InvertibleAtDef,
		RelativeTripleData.Fields[0],
		RelativeTripleData.Fields[1],
		RelativeTripleData.Fields[2],
	},
	Const: "kc_triple",
	Type:  "set(set(A)) → relative_triple(A) → bool",
	Equations: []string{
		"∀T:set(set(A)). ∀a:relative_triple(A). " +
			"    kc_triple(T, a) ⇔ " +
			"    continuous_projection_map(T, a.source, a.target, a.map) ∧ " +
			"    ∃K:set(A). " +
			"        compact_in(T, K) ∧ " +
			"        (∀x:A. x ∈ ⋃T ∧ x ∉ K ⇒ projection_invertible_at(a.source, a.target, a.map, x))",
	},
})}

var degenerateDef = degenerateDefThm{family.Define(registry.DefEntry{
	Name: "degenerateDef",
	Key:  "prop_93d539ac769352be",
	Deps: []registry.EntryLike{
		InvertibleAtDef,
		RelativeTripleData.Fields[0],
		RelativeTripleData.Fields[1],
		RelativeTripleData.Fields[2],
	},
	Const: "kc_degenerate",
	Type:  "set(set(A)) → relative_triple(A) → bool",
	Equations: []string{
		"∀T:set(set(A)). ∀a:relative_triple(A). " +
			"    kc_degenerate(T, a) ⇔ " +
			"    continuous_projection_map(T, a.source, a.target, a.map) ∧ " +
			"    (∀x:A. x ∈ ⋃T ⇒ projection_invertible_at(a.source, a.target, a.map, x))",
	},
})}

var zeroDef = zeroDefThm{family.Define(registry.DefEntry{
	Name:  "zeroDef",
	Key:   "prop_39edf5868e50e409",
	Deps:  []registry.EntryLike{RelativeTripleData.Inj},
	Const: "kc_zero_triple",
	Type:  "set(set(A)) → relative_triple(A)",
	Equations: []string{
		"∀T:set(set(A)). " +
			"    kc_zero_triple(T) = " +
			"    mk_kc_triple(projection_trivial(T, 0), " +
			"        projection_trivial(T, 0), " +
			"        λx:A. λi:num. λj:num. complex_of_real(&0))",
	},
})}

var sumDef = sumDefThm{family.Define(registry.DefEntry{
	Name: "sumDef",
	Key:  "prop_686f7b4d721737f9",
	Deps: []registry.EntryLike{
		RelativeTripleData.Inj,
		RelativeTripleData.Fields[0],
		RelativeTripleData.Fields[1],
		RelativeTripleData.Fields[2],
	},
	Const: "kc_triple_sum",
	Type:  "relative_triple(A) → relative_triple(A) → relative_triple(A)",
	Equations: []string{
		"∀a b:relative_triple(A). " +
			"    kc_triple_sum(a, b) = " +
			"    mk_kc_triple(projection_sum(a.source, b.source), " +
			"        projection_sum(a.target, b.target), " +
			"        λx:A. λi:num. λj:num. " +
			"            COND(i < a.target.size ∧ j < a.source.size, " +
			"                a.map(x, i, j), " +
			"                COND(a.target.size ≤ i ∧ " +
			"                    a.source.size ≤ j ∧ " +
			"                    i < a.target.size + b.target.size ∧ " +
			"                    j < a.source.size + b.source.size, " +
			"                    b.map(x, i - a.target.size, j - a.source.size), " +
			"                    complex_of_real(&0))))",
	},
})}

var PullbackTripleDef = pullbackTripleDefThm{family.Define(registry.DefEntry{
	Name: "PullbackTripleDef",
	Key:  "prop_cf70c0bb6533d775",
	Deps: []registry.EntryLike{
		RelativeTripleData.Inj,
		RelativeTripleData.Fields[0],
		RelativeTripleData.Fields[1],
		RelativeTripleData.Fields[2],
	},
	Const: "kc_triple_pullback",
	Type:  "set(set(A)) → (A → B) → relative_triple(B) → relative_triple(A)",
	Equations: []string{
		"∀T:set(set(A)). ∀f:(A → B). ∀a:relative_triple(B). " +
			"    kc_triple_pullback(T, f, a) = " +
			"    mk_kc_triple(projection_pullback(T, f, a.source), " +
			"        projection_pullback(T, f, a.target), " +
			"        λx:A. λi:num. λj:num. COND(x ∈ ⋃T, a.map(f(x), i, j), complex_of_real(&0)))",
	},
})}

var HomotopyDef = homotopyDefThm{family.Define(registry.DefEntry{
	Name:  "HomotopyDef",
	Key:   "prop_82d4258daa6258a2",
	Deps:  []registry.EntryLike{TripleDef, PullbackTripleDef},
	Const: "kc_triple_homotopic",
	Type:  "set(set(A)) → relative_triple(A) → relative_triple(A) → bool",
	Equations: []string{
		"∀T:set(set(A)). ∀a b:relative_triple(A). " +
			"    kc_triple_homotopic(T, a, b) ⇔ " +
			"    ∃h:relative_triple(prod(A, real)). " +
			"        kc_triple(product_topology(T, subtopology(real_topology, ⟦&0, &1⟧)), h) ∧ " +
			"        kc_triple_pullback(T, λx:A. (x, &0), h) = a ∧ " +
			"        kc_triple_pullback(T, λx:A. (x, &1), h) = b",
	},
})}

var RelationDef = relationDefThm{family.Define(registry.DefEntry{
	Name: "RelationDef",
	Key:  "prop_60b6eda9e603f7f9",
	Reading: "The universal quantifier takes the intersection of every equivalence congruence " +
		"containing the three generating relations; it assumes no index or cohomology invariant.",
	Deps:  []registry.EntryLike{TripleDef, degenerateDef, zeroDef, sumDef, HomotopyDef},
	Const: "kc_equivalent",
	Type:  "set(set(A)) → relative_triple(A) → relative_triple(A) → bool",
	Equations: []string{
		"∀T:set(set(A)). ∀a b:relative_triple(A). " +
			"    kc_equivalent(T, a, b) ⇔ " +
			"    kc_triple(T, a) ∧ " +
			"    kc_triple(T, b) ∧ " +
			"    ∀R:(relative_triple(A) → relative_triple(A) → bool). " +
			"        equivalence_on({u:relative_triple(A) | kc_triple(T, u)}, R) ∧ " +
			"        (∀u:relative_triple(A). kc_degenerate(T, u) ⇒ R(u, kc_zero_triple(T))) ∧ " +
			"        (∀u v:relative_triple(A). kc_triple_homotopic(T, u, v) ⇒ R(u, v)) ∧ " +
			"        (∀u v w:relative_triple(A). " +
			"            R(u, v) ∧ kc_triple(T, u) ∧ kc_triple(T, v) ∧ kc_triple(T, w) ⇒ " +
			"            R(kc_triple_sum(u, w), kc_triple_sum(v, w)) ∧ " +
			"            R(kc_triple_sum(w, u), kc_triple_sum(w, v))) ⇒ " +
			"        R(a, b)",
	},
})}

var ClassDef = classDefThm{family.Define(registry.DefEntry{
	Name:  "ClassDef",
	Key:   "prop_780e8a2b18fc258b",
	Deps:  []registry.EntryLike{RelationDef},
	Const: "kc_class",
	Type:  "set(set(A)) → relative_triple(A) → set(relative_triple(A))",
	Equations: []string{
		"∀T:set(set(A)). ∀a:relative_triple(A). " +
			"    kc_class(T, a) = {b:relative_triple(A) | kc_equivalent(T, a, b)}",
	},
})}

var AddDef = addDefThm{family.Define(registry.DefEntry{
	Name:  "AddDef",
	Key:   "prop_37a7b0aae2e4d90c",
	Deps:  []registry.EntryLike{sumDef, ClassDef},
	Const: "kc_add",
	Type: "set(set(A)) → " +
		"set(relative_triple(A)) → " +
		"set(relative_triple(A)) → " +
		"set(relative_triple(A))",
	Equations: []string{
		"∀T:set(set(A)). ∀C D:set(relative_triple(A)). " +
			"    kc_add(T, C, D) = " +
			"    induced_map(λa:relative_triple(A). " +
			"            induced_map(λb:relative_triple(A). kc_class(T, kc_triple_sum(a, b)), D), " +
			"        C)",
	},
})}

var inverseTripleDef = inverseTripleDefThm{family.Define(registry.DefEntry{
	Name: "inverseTripleDef",
	Key:  "prop_2aee221dfa12ac32",
	Deps: []registry.EntryLike{
		RelativeTripleData.Inj,
		RelativeTripleData.Fields[0],
		RelativeTripleData.Fields[1],
		RelativeTripleData.Fields[2],
	},
	Const: "kc_inverse_triple",
	Type:  "relative_triple(A) → relative_triple(A)",
	Equations: []string{
		"∀a:relative_triple(A). " +
			"    kc_inverse_triple(a) = " +
			"    mk_kc_triple(a.target, a.source, λx:A. λi:num. λj:num. complex_conj(a.map(x, j, i)))",
	},
})}

var NegateDef = negateDefThm{family.Define(registry.DefEntry{
	Name:  "NegateDef",
	Key:   "prop_32901aaae363d972",
	Deps:  []registry.EntryLike{ClassDef, inverseTripleDef},
	Const: "kc_negate",
	Type:  "set(set(A)) → set(relative_triple(A)) → set(relative_triple(A))",
	Equations: []string{
		"∀T:set(set(A)). ∀C:set(relative_triple(A)). " +
			"    kc_negate(T, C) = induced_map(λa:relative_triple(A). kc_class(T, kc_inverse_triple(a)), C)",
	},
})}

var GroupDef = groupDefThm{family.Define(registry.DefEntry{
	Name:  "GroupDef",
	Key:   "prop_4dfc1337553a9804",
	Deps:  []registry.EntryLike{TripleDef, zeroDef, RelationDef, ClassDef, AddDef, NegateDef},
	Const: "kc_group",
	Type:  "set(set(A)) → group_ops(set(relative_triple(A)))",
	Equations: []string{
		"∀T:set(set(A)). " +
			"    kc_group(T) = " +
			"    mk_group(kc_add(T), " +
			"        kc_class(T, kc_zero_triple(T)), " +
			"        kc_negate(T), " +
			"        quotient_on({a:relative_triple(A) | kc_triple(T, a)}, kc_equivalent(T)))",
	},
})}

var PullbackDef = pullbackDefThm{family.Define(registry.DefEntry{
	Name:  "PullbackDef",
	Key:   "prop_67497e5455f91b3",
	Deps:  []registry.EntryLike{PullbackTripleDef, ClassDef},
	Const: "kc_pullback",
	Type:  "set(set(A)) → (A → B) → set(relative_triple(B)) → set(relative_triple(A))",
	Equations: []string{
		"∀T:set(set(A)). ∀f:(A → B). ∀C:set(relative_triple(B)). " +
			"    kc_pullback(T, f, C) = " +
			"    induced_map(λa:relative_triple(B). kc_class(T, kc_triple_pullback(T, f, a)), C)",
	},
})}

var ProperDef = properDefThm{family.Define(registry.DefEntry{
	Name:  "ProperDef",
	Key:   "prop_c7689d2073cfac20",
	Const: "kc_proper_map",
	Type:  "set(set(A)) → set(set(B)) → (A → B) → bool",
	Equations: []string{
		"∀T:set(set(A)). ∀S:set(set(B)). ∀f:(A → B). " +
			"    kc_proper_map(T, S, f) ⇔ " +
			"    continuous_map(T, S, f) ∧ " +
			"    (∀K:set(B). compact_in(S, K) ⇒ compact_in(T, {x:A | x ∈ ⋃T ∧ f(x) ∈ K}))",
	},
})}

var CompactComparisonDef = compactComparisonDefThm{family.Define(registry.DefEntry{
	Name:  "CompactComparisonDef",
	Key:   "prop_904777b6aa0beaa0",
	Deps:  []registry.EntryLike{RelativeTripleData.Fields[0], RelativeTripleData.Fields[1]},
	Const: "kc_to_k",
	Type:  "set(set(A)) → set(relative_triple(A)) → set(virtual_bundle(A))",
	Equations: []string{
		"∀T:set(set(A)). ∀C:set(relative_triple(A)). " +
			"    kc_to_k(T, C) = " +
			"    induced_map(λa:relative_triple(A). k_class(T, mk_virtual(a.source, a.target)), C)",
	},
})}

var SupportedDef = supportedDefThm{family.Define(registry.DefEntry{
	Name: "SupportedDef",
	Key:  "prop_c36a0e38d456a06d",
	Deps: []registry.EntryLike{
		InvertibleAtDef,
		TripleDef,
		RelativeTripleData.Fields[0],
		RelativeTripleData.Fields[1],
		RelativeTripleData.Fields[2],
	},
	Const: "kc_supported_in",
	Type:  "set(set(A)) → set(A) → relative_triple(A) → bool",
	Equations: []string{
		"∀T:set(set(A)). ∀K:set(A). ∀a:relative_triple(A). " +
			"    kc_supported_in(T, K, a) ⇔ " +
			"    kc_triple(T, a) ∧ " +
			"    compact_in(T, K) ∧ " +
			"    (∀x:A. x ∈ ⋃T ∧ x ∉ K ⇒ projection_invertible_at(a.source, a.target, a.map, x))",
	},
})}

var ExtensionDef = extensionDefThm{family.Define(registry.DefEntry{
	Name: "ExtensionDef",
	Key:  "prop_ededaec10b40f8f0",
	Reading: "The choice asks for a global relative triple supported in the open subspace " +
		"and whose restricted compact-support class is the prescribed one. Excision proves " +
		"existence and uniqueness of the global class; the definition itself asserts neither.",
	Deps:  []registry.EntryLike{PullbackTripleDef, ClassDef, SupportedDef},
	Const: "kc_open_extension",
	Type:  "set(set(A)) → set(A) → set(relative_triple(A)) → set(relative_triple(A))",
	Equations: []string{
		"∀T:set(set(A)). ∀U:set(A). ∀a:set(relative_triple(A)). " +
			"    kc_open_extension(T, U, a) = " +
			"    εC:set(relative_triple(A)). ∃b:relative_triple(A). ∃K:set(A). " +
			"        K ⊆ U ∧ " +
			"        kc_supported_in(T, K, b) ∧ " +
			"        C = kc_class(T, b) ∧ " +
			"        kc_class(subtopology(T, U), kc_triple_pullback(subtopology(T, U), λx:A. x, b)) = a",
	},
})}

var tensorMapDef = tensorMapDefThm{family.Define(registry.DefEntry{
	Name:  "tensorMapDef",
	Key:   "prop_1cf69adcadb88095",
	Const: "kc_tensor_matrix",
	Type: "num → " +
		"num → " +
		"num → " +
		"num → " +
		"(A → num → num → complex) → " +
		"(A → num → num → complex) → " +
		"A → " +
		"num → " +
		"num → " +
		"complex",
	Equations: []string{
		"∀p q r s:num. ∀U V:(A → num → num → complex). ∀x:A. ∀i j:num. " +
			"    kc_tensor_matrix(p, q, r, s, U, V, x, i, j) = " +
			"    COND(i < p * r ∧ j < q * s, " +
			"        U(x, nat_div(i, r), nat_div(j, s)) * V(x, nat_mod(i, r), nat_mod(j, s)), " +
			"        complex_of_real(&0))",
	},
})}

var blockMapDef = blockMapDefThm{family.Define(registry.DefEntry{
	Name:  "blockMapDef",
	Key:   "prop_8ee03a2c35c275da",
	Const: "kc_block_matrix",
	Type: "num → " +
		"num → " +
		"num → " +
		"num → " +
		"(A → num → num → complex) → " +
		"(A → num → num → complex) → " +
		"(A → num → num → complex) → " +
		"(A → num → num → complex) → " +
		"A → " +
		"num → " +
		"num → " +
		"complex",
	Equations: []string{
		"∀p q r s:num. ∀A B C D:(A → num → num → complex). ∀x:A. ∀i j:num. " +
			"    kc_block_matrix(p, q, r, s, A, B, C, D, x, i, j) = " +
			"    COND(i < p ∧ j < r, " +
			"        A(x, i, j), " +
			"        COND(i < p ∧ r ≤ j ∧ j < r + s, " +
			"            B(x, i, j - r), " +
			"            COND(p ≤ i ∧ i < p + q ∧ j < r, " +
			"                C(x, i - p, j), " +
			"                COND(p ≤ i ∧ i < p + q ∧ r ≤ j ∧ j < r + s, " +
			"                    D(x, i - p, j - r), " +
			"                    complex_of_real(&0)))))",
	},
})}

var ProductTripleDef = productTripleDefThm{family.Define(registry.DefEntry{
	Name: "ProductTripleDef",
	Key:  "prop_9011c319459b34c4",
	Deps: []registry.EntryLike{
		RelativeTripleData.Inj,
		RelativeTripleData.Fields[0],
		RelativeTripleData.Fields[1],
		RelativeTripleData.Fields[2],
		tensorMapDef,
		blockMapDef,
	},
	Const: "kc_triple_product",
	Type:  "relative_triple(A) → relative_triple(A) → relative_triple(A)",
	Equations: []string{
		"∀a b:relative_triple(A). " +
			"    kc_triple_product(a, b) = " +
			"    mk_kc_triple(projection_sum(projection_tensor(a.source, b.source), " +
			"            projection_tensor(a.target, b.target)), " +
			"        projection_sum(projection_tensor(a.target, b.source), " +
			"            projection_tensor(a.source, b.target)), " +
			"        kc_block_matrix(a.target.size * b.source.size, " +
			"            a.source.size * b.target.size, " +
			"            a.source.size * b.source.size, " +
			"            a.target.size * b.target.size, " +
			"            kc_tensor_matrix(a.target.size, " +
			"                a.source.size, " +
			"                b.source.size, " +
			"                b.source.size, " +
			"                a.map, " +
			"                b.source.projection), " +
			"            kc_tensor_matrix(a.target.size, " +
			"                a.target.size, " +
			"                b.source.size, " +
			"                b.target.size, " +
			"                a.target.projection, " +
			"                λx:A. λi:num. λj:num. -complex_conj(b.map(x, j, i))), " +
			"            kc_tensor_matrix(a.source.size, " +
			"                a.source.size, " +
			"                b.target.size, " +
			"                b.source.size, " +
			"                a.source.projection, " +
			"                b.map), " +
			"            kc_tensor_matrix(a.source.size, " +
			"                a.target.size, " +
			"                b.target.size, " +
			"                b.target.size, " +
			"                λx:A. λi:num. λj:num. complex_conj(a.map(x, j, i)), " +
			"                b.target.projection)))",
	},
})}

var externalTripleDef = externalTripleDefThm{family.Define(registry.DefEntry{
	Name:  "externalTripleDef",
	Key:   "prop_6bb6701c30ece41",
	Deps:  []registry.EntryLike{PullbackTripleDef, ProductTripleDef},
	Const: "kc_triple_external",
	Type: "set(set(A)) → " +
		"set(set(B)) → " +
		"relative_triple(A) → " +
		"relative_triple(B) → " +
		"relative_triple(prod(A, B))",
	Equations: []string{
		"∀T:set(set(A)). ∀S:set(set(B)). ∀a:relative_triple(A). ∀b:relative_triple(B). " +
			"    kc_triple_external(T, S, a, b) = " +
			"    kc_triple_product(kc_triple_pullback(product_topology(T, S), λz:prod(A, B). fst(z), a), " +
			"        kc_triple_pullback(product_topology(T, S), λz:prod(A, B). snd(z), b))",
	},
})}

var ExternalDef = externalDefThm{family.Define(registry.DefEntry{
	Name:  "ExternalDef",
	Key:   "prop_3f2a6e9aab839749",
	Deps:  []registry.EntryLike{ClassDef, externalTripleDef},
	Const: "kc_external",
	Type: "set(set(A)) → " +
		"set(set(B)) → " +
		"set(relative_triple(A)) → " +
		"set(relative_triple(B)) → " +
		"set(relative_triple(prod(A, B)))",
	Equations: []string{
		"∀T:set(set(A)). ∀S:set(set(B)). ∀C:set(relative_triple(A)). ∀D:set(relative_triple(B)). " +
			"    kc_external(T, S, C, D) = " +
			"    induced_map(λa:relative_triple(A). " +
			"            induced_map(λb:relative_triple(B). " +
			"                    kc_class(product_topology(T, S), kc_triple_external(T, S, a, b)), " +
			"                D), " +
			"        C)",
	},
})}
