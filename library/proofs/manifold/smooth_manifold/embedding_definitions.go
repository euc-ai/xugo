// Immersions have injective coordinate differentials; embeddings also carry the image topology.

package smooth_manifold

import (
	"github.com/euc-ai/xugo/library/registry"
)

var ImmersionDef = immersionDefThm{family.Define(registry.DefEntry{
	Name:  "ImmersionDef",
	Key:   "prop_7f037fcb84e2bc01",
	Const: "smooth_manifold_immersion",
	Type:  "manifold_ops(A) → manifold_ops(B) → (A → B) → bool",
	Reading: "An immersion is a smooth map whose coordinate Jacobian acts injectively on the " +
		"normalized source vectors at every active chart pair. Both manifold structures and carrier " +
		"continuity are included; no condition is imposed on Jacobians outside an active chart domain.",
	Deps: []registry.EntryLike{
		SmoothMapDef,
		CompatibleChartDef,
		ManifoldOpsData.Fields[0],
	},
	Equations: []string{
		"∀M:manifold_ops(A). ∀N:manifold_ops(B). ∀f:(A → B). " +
			"    smooth_manifold_immersion(M, N, f) ⇔ " +
			"    smooth_manifold_map(M, N, f) ∧ " +
			"    (∀c:prod(set(A), A → num → real). ∀d:prod(set(B), B → num → real). ∀x:A. " +
			"        compatible_chart(M, c) ∧ compatible_chart(N, d) ∧ x ∈ fst(c) ∧ f(x) ∈ fst(d) ⇒ " +
			"        injective_on({y:num → real | vec⟨M.dim⟩(y)}, " +
			"            matrix_act⟨M.dim⟩( " +
			"                vec_jacobian_matrix⟨M.dim, N.dim⟩(«coordinate map»(c, d, f), snd(c)(x)))))",
	},
})}

var EmbeddingDef = embeddingDefThm{family.Define(registry.DefEntry{
	Name:  "EmbeddingDef",
	Key:   "prop_ddb61af7440976a2",
	Const: "smooth_manifold_embedding",
	Type:  "manifold_ops(A) → manifold_ops(B) → (A → B) → bool",
	Reading: "The topological condition is a homeomorphism from the source " +
		"carrier to its image with the subspace topology. A smooth injective map " +
		"need not be an immersion or an embedding; both requirements are retained.",
	Deps: []registry.EntryLike{
		ImmersionDef,
		ManifoldOpsData.Fields[1],
	},
	Equations: []string{
		"∀M:manifold_ops(A). ∀N:manifold_ops(B). ∀f:(A → B). " +
			"    smooth_manifold_embedding(M, N, f) ⇔ " +
			"    smooth_manifold_immersion(M, N, f) ∧ embedding_map(M.topology, N.topology, f)",
	},
})}
