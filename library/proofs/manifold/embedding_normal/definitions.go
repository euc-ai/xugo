package embedding_normal

import (
	_ "github.com/euc-ai/xugo/library/proofs/manifold/smooth_manifold"
	_ "github.com/euc-ai/xugo/library/proofs/manifold/tangent"
	_ "github.com/euc-ai/xugo/library/proofs/topology/projection_bundle"
	"github.com/euc-ai/xugo/library/registry"
)

var NormalProjectionDef = normalProjectionDefThm{family.Define(registry.DefEntry{
	Name:  "NormalProjectionDef",
	Key:   "prop_d3fadde3849891f7",
	Const: "embedding_normal_projection",
	Type:  "manifold_ops(A) → num → (A → num → real) → A → num → num → real",
	Equations: []string{
		"∀M:manifold_ops(A). ∀N:num. ∀f:(A → num → real). ∀x:A. " +
			"    embedding_normal_projection(M, N, f, x) = " +
			"    COND(x ∈ ⋃M.topology, " +
			"        εR:(num → num → real). " +
			"            (∀i j:num. N ≤ i ∨ N ≤ j ⇒ R(i, j) = &0) ∧ " +
			"            (∀i j:num. R(i, j) = R(j, i)) ∧ " +
			"            (∀i j:num. " +
			"                i < N ∧ j < N ⇒ " +
			"                real_sum({k:num | k < N}, λk:num. R(i, k) * R(k, j)) = R(i, j)) ∧ " +
			"            image(λu:(num → real). λi:num. " +
			"                    COND(i < N, real_sum({j:num | j < N}, λj:num. R(i, j) * u(j)), &0), " +
			"                {u:(num → real) | vec⟨N⟩(&0, u)}) = " +
			"            {u:(num → real) | " +
			"                vec⟨N⟩(&0, u) ∧ " +
			"                (∀v:(prod(set(A), A → num → real) → num → real). " +
			"                    tangent_vector_on(M, x, v) ⇒ " +
			"                    real_sum({i:num | i < N}, " +
			"                        λi:num. u(i) * manifold_euclidean_differential(M, N, f, x, v, i)) = " +
			"                    &0)}, " +
			"        λi:num. λj:num. &0)",
	},
})}

var NormalBundleDef = normalBundleDefThm{family.Define(registry.DefEntry{
	Name:  "NormalBundleDef",
	Key:   "prop_f9e71b90608c63b6",
	Deps:  []registry.EntryLike{NormalProjectionDef},
	Const: "embedding_normal_bundle",
	Type:  "manifold_ops(A) → num → (A → num → real) → projection_bundle_ops(A)",
	Equations: []string{
		"∀M:manifold_ops(A). ∀N:num. ∀f:(A → num → real). " +
			"    embedding_normal_bundle(M, N, f) = " +
			"    mk_projection_bundle(N, " +
			"        λx:A. λi:num. λj:num. complex_of_real(embedding_normal_projection(M, N, f)(x, i, j)))",
	},
})}

var ComplexTangentDef = complexTangentDefThm{family.Define(registry.DefEntry{
	Name:  "ComplexTangentDef",
	Key:   "prop_34920e4ed602cbe7",
	Deps:  []registry.EntryLike{NormalBundleDef},
	Const: "embedding_complex_tangent",
	Type:  "manifold_ops(A) → num → (A → num → real) → projection_bundle_ops(A)",
	Equations: []string{
		"∀M:manifold_ops(A). ∀N:num. ∀f:(A → num → real). " +
			"    embedding_complex_tangent(M, N, f) = " +
			"    mk_projection_bundle(N, " +
			"        λx:A. λi:num. λj:num. " +
			"            COND(x ∈ ⋃M.topology ∧ i < N ∧ j < N, " +
			"                COND(i = j, complex_of_real(&1), complex_of_real(&0)) - " +
			"                embedding_normal_bundle(M, N, f).projection(x, i, j), " +
			"                complex_of_real(&0)))",
	},
})}
