package topological_index

import (
	"github.com/euc-ai/xugo/library/registry"
)

var TangentNormalDef = tangentNormalDefThm{family.Define(registry.DefEntry{
	Name:  "TangentNormalDef",
	Key:   "prop_f407bc31e5e9758d",
	Const: "index_tangent_normal",
	Type: "manifold_ops(A) → " +
		"num → " +
		"(A → num → real) → " +
		"projection_bundle_ops(prod(A, prod(set(A), A → num → real) → num → real))",
	Equations: []string{
		"∀M:manifold_ops(A). ∀N:num. ∀f:(A → num → real). " +
			"    index_tangent_normal(M, N, f) = " +
			"    projection_pullback(tangent_manifold(M).topology, " +
			"        λp:prod(A, prod(set(A), A → num → real) → num → real). fst(p), " +
			"        embedding_normal_bundle(M, N, f))",
	},
})}

var tangentEmbeddingDef = tangentEmbeddingDefThm{family.Define(registry.DefEntry{
	Name:  "tangentEmbeddingDef",
	Key:   "prop_9a1d5fbfa74a6ab4",
	Const: "index_tangent_embedding",
	Type: "manifold_ops(A) → " +
		"num → " +
		"(A → num → real) → " +
		"prod(A, prod(set(A), A → num → real) → num → real) → " +
		"num → " +
		"complex",
	Equations: []string{
		"∀M:manifold_ops(A). " +
			"∀N:num. " +
			"∀f:(A → num → real). " +
			"∀p:prod(A, prod(set(A), A → num → real) → num → real). " +
			"∀i:num. " +
			"    index_tangent_embedding(M, N, f, p, i) = " +
			"    COND(i < N, " +
			"        complex_of_real(f(fst(p), i)) + " +
			"        complex_i * " +
			"        complex_of_real(manifold_euclidean_differential(M, N, f, fst(p), snd(p), i)), " +
			"        complex_of_real(&0))",
	},
})}

var normalDerivativeDef = normalDerivativeDefThm{family.Define(registry.DefEntry{
	Name:  "normalDerivativeDef",
	Key:   "prop_21fe2a6c47b57bc0",
	Const: "index_normal_derivative",
	Type: "manifold_ops(A) → " +
		"num → " +
		"(A → num → real) → " +
		"prod(A, prod(set(A), A → num → real) → num → real) → " +
		"num → " +
		"num → " +
		"real",
	Equations: []string{
		"∀M:manifold_ops(A). " +
			"∀N:num. " +
			"∀f:(A → num → real). " +
			"∀p:prod(A, prod(set(A), A → num → real) → num → real). " +
			"∀i j:num. " +
			"    index_normal_derivative(M, N, f, p, i, j) = " +
			"    manifold_euclidean_differential(M, " +
			"        1, " +
			"        λx:A. λk:num. COND(k = 0, embedding_normal_projection(M, N, f, x, i, j), &0), " +
			"        fst(p), " +
			"        snd(p), " +
			"        0)",
	},
})}

var tangentGermDef = tangentGermDefThm{family.Define(registry.DefEntry{
	Name:  "tangentGermDef",
	Key:   "prop_dd67e43c2e18b356",
	Deps:  []registry.EntryLike{normalDerivativeDef},
	Const: "index_tubular_germ",
	Type: "manifold_ops(A) → " +
		"num → " +
		"(A → num → real) → " +
		"prod(prod(A, prod(set(A), A → num → real) → num → real), num → complex) → " +
		"num → " +
		"complex",
	Equations: []string{
		"∀M:manifold_ops(A). " +
			"∀N:num. " +
			"∀f:(A → num → real). " +
			"∀z:prod(prod(A, prod(set(A), A → num → real) → num → real), num → complex). " +
			"∀i:num. " +
			"    index_tubular_germ(M, N, f, z, i) = " +
			"    COND(i < N, " +
			"        complex_of_real(f(fst(fst(z)), i) + re(snd(z)(i))) + " +
			"        complex_i * " +
			"        complex_of_real(manifold_euclidean_differential(M, N, f, fst(fst(z)), snd(fst(z)), i) + " +
			"            im(snd(z)(i)) + " +
			"            real_sum({j:num | j < N}, " +
			"                λj:num. index_normal_derivative(M, N, f, fst(z), i, j) * re(snd(z)(j)))), " +
			"        complex_of_real(&0))",
	},
})}

var TangentTubeDef = tangentTubeDefThm{family.Define(registry.DefEntry{
	Name:  "TangentTubeDef",
	Key:   "prop_e6efad31ba3d9dd8",
	Deps:  []registry.EntryLike{TangentNormalDef, tangentEmbeddingDef, tangentGermDef},
	Const: "index_tangent_tube",
	Type: "manifold_ops(A) → " +
		"num → " +
		"(A → num → real) → " +
		"(prod(prod(A, prod(set(A), A → num → real) → num → real), num → complex) → num → complex) → " +
		"bool",
	Equations: []string{
		"∀M:manifold_ops(A). " +
			"∀N:num. " +
			"∀f:(A → num → real). " +
			"∀h:(prod(prod(A, prod(set(A), A → num → real) → num → real), num → complex) → num → complex). " +
			"    index_tangent_tube(M, N, f, h) ⇔ " +
			"    k_tubular_presentation(tangent_manifold(M).topology, " +
			"        complex_coordinate_topology(N), " +
			"        index_tangent_normal(M, N, f), " +
			"        index_tangent_embedding(M, N, f), " +
			"        h) ∧ " +
			"    ∃ε:real. " +
			"        &0 < ε ∧ " +
			"        (∀z:prod(prod(A, prod(set(A), A → num → real) → num → real), num → complex). " +
			"            z ∈ " +
			"            projection_total_space(tangent_manifold(M).topology, " +
			"                index_tangent_normal(M, N, f)) ∧ " +
			"            real_sum({j:num | j < N}, λj:num. real_pow(|snd(z)(j)|, 2)) < real_pow(ε, 2) ⇒ " +
			"            h(z) = index_tubular_germ(M, N, f, z))",
	},
})}

var EuclideanBottTripleDef = euclideanBottTripleDefThm{family.Define(registry.DefEntry{
	Name:  "EuclideanBottTripleDef",
	Key:   "prop_9d297f1d54acb665",
	Const: "index_bott_triple",
	Type:  "num → relative_triple(num → complex)",
	Equations: []string{
		"∀N:num. " +
			"    index_bott_triple(N) = " +
			"    mk_kc_triple(mk_projection_bundle(nat_pow(2, N), " +
			"            λz:(num → complex). λa:num. λb:num. " +
			"                COND(z ∈ ⋃complex_coordinate_topology(N) ∧ " +
			"                    a < nat_pow(2, N) ∧ " +
			"                    a = b ∧ " +
			"                    nat_mod(card(exterior_mask(N, a)), 2) = 0, " +
			"                    complex_of_real(&1), " +
			"                    complex_of_real(&0))), " +
			"        mk_projection_bundle(nat_pow(2, N), " +
			"            λz:(num → complex). λa:num. λb:num. " +
			"                COND(z ∈ ⋃complex_coordinate_topology(N) ∧ " +
			"                    a < nat_pow(2, N) ∧ " +
			"                    a = b ∧ " +
			"                    nat_mod(card(exterior_mask(N, a)), 2) = 1, " +
			"                    complex_of_real(&1), " +
			"                    complex_of_real(&0))), " +
			"        λz:(num → complex). λa:num. λb:num. " +
			"            COND(z ∈ ⋃complex_coordinate_topology(N) ∧ " +
			"                nat_mod(card(exterior_mask(N, b)), 2) = 0, " +
			"                koszul_ambient_matrix(N, z, a, b), " +
			"                complex_of_real(&0)))",
	},
})}

// GroupZpowDef — integer power of an element in a group record.
var GroupZpowDef = groupZpowDefThm{family.Define(registry.DefEntry{
	Name:  "GroupZpowDef",
	Key:   "prop_3004bc7ec821c437",
	Const: "group_zpow",
	Type:  "group_ops(A) → A → int → A",
	Equations: []string{
		"∀G:group_ops(A). ∀x:A. ∀k:int. " +
			"    group_zpow(G, x, k) = " +
			"    COND(int_of_num(0) ≤ k, " +
			"        monoid_pow(G.mul, G.one, x, num_of_int(k)), " +
			"        G.inv(monoid_pow(G.mul, G.one, x, num_of_int(-k))))",
	},
})}

var EmbeddingIndexDef = embeddingIndexDefThm{family.Define(registry.DefEntry{
	Name:  "EmbeddingIndexDef",
	Key:   "prop_977a79bde63180b0",
	Deps:  []registry.EntryLike{TangentNormalDef, EuclideanBottTripleDef, GroupZpowDef},
	Const: "embedding_topological_index",
	Type: "manifold_ops(A) → " +
		"num → " +
		"(A → num → real) → " +
		"(prod(prod(A, prod(set(A), A → num → real) → num → real), num → complex) → num → complex) → " +
		"set(relative_triple(prod(A, prod(set(A), A → num → real) → num → real))) → " +
		"int",
	Equations: []string{
		"∀M:manifold_ops(A). " +
			"∀N:num. " +
			"∀f:(A → num → real). " +
			"∀h:(prod(prod(A, prod(set(A), A → num → real) → num → real), num → complex) → num → complex). " +
			"∀a:set(relative_triple(prod(A, prod(set(A), A → num → real) → num → real))). " +
			"    embedding_topological_index(M, N, f, h, a) = " +
			"    εk:int. " +
			"        group_zpow(kc_group(complex_coordinate_topology(N)), " +
			"            kc_class(complex_coordinate_topology(N), index_bott_triple(N)), " +
			"            k) = " +
			"        kc_tubular_pushforward(tangent_manifold(M).topology, " +
			"            complex_coordinate_topology(N), " +
			"            index_tangent_normal(M, N, f), " +
			"            h, " +
			"            a)",
	},
})}

var IndexDef = indexDefThm{family.Define(registry.DefEntry{
	Name:  "IndexDef",
	Key:   "prop_9554919bcb2f00f2",
	Deps:  []registry.EntryLike{TangentTubeDef, EmbeddingIndexDef},
	Const: "topological_index",
	Type: "manifold_ops(A) → " +
		"set(relative_triple(prod(A, prod(set(A), A → num → real) → num → real))) → " +
		"int",
	Equations: []string{
		"∀M:manifold_ops(A). " +
			"∀a:set(relative_triple(prod(A, prod(set(A), A → num → real) → num → real))). " +
			"    topological_index(M, a) = " +
			"    εk:int. " +
			"    ∃N:num. " +
			"    ∃f:(A → num → real). " +
			"    ∃g:(prod(set(A), A → num → real) → (num → real) → num → num → real). " +
			"    ∃h:(prod(prod(A, prod(set(A), A → num → real) → num → real), num → complex) → " +
			"            num → " +
			"            complex). " +
			"        smooth_manifold_embedding(M, euclidean_manifold(N), f) ∧ " +
			"        riemannian_metric_on(M, g) ∧ " +
			"        index_tangent_tube(M, N, f, h) ∧ " +
			"        k = " +
			"        embedding_topological_index(M, " +
			"            N, " +
			"            f, " +
			"            h, " +
			"            kc_pullback(tangent_manifold(M).topology, cotangent_metric_flat(M, g), a))",
	},
})}
