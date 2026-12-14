package cohomological_index

import (
	"github.com/euc-ai/xugo/library/registry"
)

var symplecticManifoldDef = symplecticManifoldDefThm{family.Define(registry.DefEntry{
	Name:  "symplecticManifoldDef",
	Key:   "prop_9a479028eb5283b8",
	Const: "cotangent_symplectic_manifold",
	Type:  "manifold_ops(A) → manifold_ops(prod(A, prod(set(A), A → num → real) → num → real))",
	Equations: []string{
		"∀M:manifold_ops(A). " +
			"    cotangent_symplectic_manifold(M) = " +
			"    mk_manifold(2 * M.dim, " +
			"        cotangent_manifold(M).topology, " +
			"        image(λc:prod(set(prod(A, prod(set(A), A → num → real) → num → real)), " +
			"                    prod(A, prod(set(A), A → num → real) → num → real) → num → real). " +
			"                (fst(c), " +
			"                    λp:prod(A, prod(set(A), A → num → real) → num → real). λi:num. " +
			"                        COND(i < 2 * M.dim, " +
			"                            snd(c)(p, " +
			"                                COND(nat_mod(i, 2) = 0, nat_div(i, 2), M.dim + nat_div(i, 2))), " +
			"                            &0)), " +
			"            cotangent_manifold(M).atlas))",
	},
})}

var TangentToddDef = tangentToddDefThm{family.Define(registry.DefEntry{
	Name:  "TangentToddDef",
	Key:   "prop_1ccd89c3c65061a0",
	Const: "tangent_todd_class",
	Type: "manifold_ops(A) → " +
		"num → " +
		"set(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real)",
	Equations: []string{
		"∀M:manifold_ops(A). ∀k:num. " +
			"    tangent_todd_class(M, k) = " +
			"    εa:set(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real). " +
			"    ∃N:num. " +
			"    ∃f:(A → num → real). " +
			"        smooth_manifold_embedding(M, euclidean_manifold(N), f) ∧ " +
			"        a = todd_class(M, embedding_complex_tangent(M, N, f), k)",
	},
})}

var IntegrandDef = integrandDefThm{family.Define(registry.DefEntry{
	Name:  "IntegrandDef",
	Key:   "prop_abe472f07e5831a4",
	Deps:  []registry.EntryLike{TangentToddDef},
	Const: "index_character_class",
	Type: "manifold_ops(A) → " +
		"set(relative_triple(prod(A, prod(set(A), A → num → real) → num → real))) → " +
		"set(prod(set(prod(A, prod(set(A), A → num → real) → num → real)), " +
		"        prod(A, prod(set(A), A → num → real) → num → real) → num → real) → " +
		"    (num → real) → " +
		"    (num → num → real) → " +
		"    real)",
	Equations: []string{
		"∀M:manifold_ops(A). " +
			"∀a:set(relative_triple(prod(A, prod(set(A), A → num → real) → num → real))). " +
			"    index_character_class(M, a) = " +
			"    module_sum(compact_de_rham_module(cotangent_manifold(M), 2 * M.dim).add, " +
			"        compact_de_rham_module(cotangent_manifold(M), 2 * M.dim).zero, " +
			"        {j:num | j ≤ M.dim}, " +
			"        λj:num. " +
			"            compact_de_rham_product(cotangent_manifold(M), " +
			"                2 * j, " +
			"                2 * (M.dim - j), " +
			"                compact_chern_character(cotangent_manifold(M), a, j), " +
			"                de_rham_pullback(cotangent_manifold(M), " +
			"                    M, " +
			"                    2 * (M.dim - j), " +
			"                    λp:prod(A, prod(set(A), A → num → real) → num → real). fst(p))( " +
			"                    tangent_todd_class(M, M.dim - j))))",
	},
})}

var CohomologicalIndexDef = cohomologicalIndexDefThm{family.Define(registry.DefEntry{
	Name:  "CohomologicalIndexDef",
	Key:   "prop_3bf4d6dc7b089ef",
	Deps:  []registry.EntryLike{symplecticManifoldDef, IntegrandDef},
	Const: "cohomological_index",
	Type: "manifold_ops(A) → " +
		"set(relative_triple(prod(A, prod(set(A), A → num → real) → num → real))) → " +
		"real",
	Equations: []string{
		"∀M:manifold_ops(A). " +
			"∀a:set(relative_triple(prod(A, prod(set(A), A → num → real) → num → real))). " +
			"    cohomological_index(M, a) = " +
			"    real_pow(-&1, M.dim) * " +
			"    compact_de_rham_integral(cotangent_symplectic_manifold(M), index_character_class(M, a))",
	},
})}
