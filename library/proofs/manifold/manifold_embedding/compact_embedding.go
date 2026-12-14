// Compact manifolds embed in finite Euclidean space, admit the weak Whitney
// dimension bounds, and any two embeddings become smoothly isotopic after stabilization.

package manifold_embedding

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/manifold/smooth_manifold"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_null"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_smooth"
	"github.com/euc-ai/xugo/library/registry"
)

var CompactSmoothEmbedding = compactSmoothEmbeddingThm{family.Add(registry.ProofEntry{
	Name: "CompactSmoothEmbedding",
	Key:  "prop_294cc0e301d17315",
	Reading: "The target dimension is only required to be finite. The partition " +
		"supports lie inside chart domains, so the coordinate products extend smoothly by " +
		"zero across the chart boundaries. Empty and zero-dimensional manifolds are included.",
	Deps: []registry.EntryLike{
		smooth_manifold.PartitionOfUnity,
		smooth_manifold.FunctionExtendZero,
		smooth_manifold.ImmersionAtlasCriterion,
		smooth_manifold.CompactInjectiveImmersion,
		smooth_manifold.SmoothMapCompatibleCharts,
		vec_smooth.SmoothMul,
		vec_smooth.SmoothCoordinate,
		vec_smooth.SmoothLocal,
	},
	Build: family.Card(Statement{
		Binders: "∀M:smooth_manifold_on(A).",
		Hypotheses: []string{
			"compact_in(M.topology, ⋃M.topology)",
		},
		Conclusion: "∃N:num. ∃i:(A → num → real). smooth_manifold_embedding(M, euclidean_manifold(N), i)",
	},
		"Take a finite chart cover and a subordinate finite partition of unity, and form "+
			"the blocks ρ and ρ times each chart coordinate, extended by zero. At a point with "+
			"ρ>0 the block ratios recover its coordinates, separating points, while the "+
			"differential of the ρ block together with the ρ-coordinate blocks forces a killed "+
			"tangent vector to vanish. The resulting injective immersion is an embedding by "+
			"CompactInjectiveImmersion; the empty manifold is handled by the map to zero-space."),
})}

var PointEmbedding = pointEmbeddingThm{family.Add(registry.ProofEntry{
	Name: "PointEmbedding",
	Key:  "prop_56d5b07b64cd5337",
	Deps: []registry.EntryLike{
		smooth_manifold.EuclideanOpenManifold,
		smooth_manifold.SmoothMapConstant,
		smooth_manifold.CompactInjectiveImmersion,
	},
	Build: family.Card(
		"∀N:num. "+
			"    smooth_manifold_on(euclidean_manifold(0)) ∧ "+
			"    compact_in(euclidean_manifold(0).topology, ⋃euclidean_manifold(0).topology) ∧ "+
			"    smooth_manifold_embedding(euclidean_manifold(0), "+
			"        euclidean_manifold(N), "+
			"        λy:(num → real). λi:num. &0)",
		"Zero-dimensional Euclidean space is the single zero vector, a compact manifold with its "+
			"global chart. The constant map at the origin is smooth and injective, its differential on "+
			"the zero tangent space is injective, and a compact injective immersion is an embedding."),
})}

var EmbeddingProjectionStep = embeddingProjectionStepThm{family.Add(registry.ProofEntry{
	Name: "EmbeddingProjectionStep",
	Key:  "prop_e258f21f5ab42ec5",
	Reading: "The dimension inequality makes N positive, so the punctured Euclidean carrier is " +
		"a nonempty open set from which to choose the direction. This also handles an empty source, " +
		"whose bad cones are empty; it does not rely on zero belonging to a cone. The resulting map " +
		"is linear on the whole host and sends normalized N-vectors to normalized (N−1)-vectors.",
	Deps: []registry.EntryLike{
		smooth_manifold.EmbeddingDef,
		smooth_manifold.ImmersionAtlasCriterion,
		smooth_manifold.CompactInjectiveImmersion,
		vec_null.LowerDimensionalImageNull,
		vec_null.NullCountableUnion,
		vec_null.OpenNonemptyNotNull,
		vec_smooth.SmoothPartial,
		vec_smooth.SmoothMul,
		vec_smooth.ContinuouslyDifferentiableLocallyLipschitz,
		vec_smooth.LinearSmoothMap,
		vec_smooth.JacobianChain,
	},
	Build: family.Card(Statement{
		Binders: "∀M:manifold_ops(A). ∀N:num. ∀i:(A → num → real).",
		Hypotheses: []string{
			"smooth_manifold_embedding(M, euclidean_manifold(N), i)",
			"compact_in(M.topology, ⋃M.topology)",
			"2 * M.dim + 1 < N",
		},
		Conclusion: "∃L:((num → real) → num → real). " +
			"    vec_linear(L) ∧ " +
			"    (∀u:(num → real). vec⟨N⟩(u) ⇒ vec⟨N - 1⟩(L(u))) ∧ " +
			"    smooth_manifold_embedding(M, euclidean_manifold(N - 1), L ∘ i)",
	},
		"In finitely many chart pairs, the secant cone t(i(x)−i(y)) has parameter dimension 2*M.dim+1; "+
			"in each chart the tangent cone Di(x)v has dimension 2*M.dim. Their images are null by "+
			"LowerDimensionalImageNull and local Lipschitz regularity. Choose a nonzero direction outside "+
			"their union, project along it, identify its perpendicular hyperplane linearly with normalized "+
			"(N−1)-space, and use CompactInjectiveImmersion for the resulting injective immersion."),
})}

var ImmersionProjectionStep = immersionProjectionStepThm{family.Add(registry.ProofEntry{
	Name: "ImmersionProjectionStep",
	Key:  "prop_b02858430d9bc07b",
	Reading: "The dimension inequality makes N positive, so the punctured Euclidean carrier " +
		"is a nonempty open set from which to choose the direction. This also handles an empty " +
		"source, whose bad cones are empty; it does not rely on zero belonging to a cone. The " +
		"resulting map is linear on the whole host and sends normalized N-vectors to normalized " +
		"(N−1)-vectors. No compactness is read: a countable atlas gives countably many cones.",
	Deps: []registry.EntryLike{
		smooth_manifold.ImmersionAtlasCriterion,
		smooth_manifold.CountableAtlas,
		vec_null.LowerDimensionalImageNull,
		vec_null.NullCountableUnion,
		vec_null.OpenNonemptyNotNull,
		vec_smooth.SmoothPartial,
		vec_smooth.SmoothMul,
		vec_smooth.ContinuouslyDifferentiableLocallyLipschitz,
		vec_smooth.LinearSmoothMap,
		vec_smooth.JacobianChain,
	},
	Build: family.Card(Statement{
		Binders: "∀M:manifold_ops(A). ∀N:num. ∀i:(A → num → real).",
		Hypotheses: []string{
			"smooth_manifold_immersion(M, euclidean_manifold(N), i)",
			"2 * M.dim < N",
		},
		Conclusion: "∃L:((num → real) → num → real). " +
			"    vec_linear(L) ∧ " +
			"    (∀u:(num → real). vec⟨N⟩(u) ⇒ vec⟨N - 1⟩(L(u))) ∧ " +
			"    smooth_manifold_immersion(M, euclidean_manifold(N - 1), L ∘ i)",
	},
		"The chartwise tangent cone Di(x)v is the image of a smooth map on an open subset of "+
			"normalized 2*M.dim-space, hence is null in N-space by LowerDimensionalImageNull. A nonzero "+
			"direction outside the countable union of these cones gives a linear projection with "+
			"injective coordinate differentials; identify the perpendicular hyperplane with normalized "+
			"(N−1)-space. No avoidance of secants or injectivity of the point map is required."),
})}

var WhitneyEmbedding = whitneyEmbeddingThm{family.Add(registry.ProofEntry{
	Name: "WhitneyEmbedding",
	Key:  "prop_e5b3919b9483fb64",
	Reading: "This is the compact weak Whitney bound 2*M.dim+1, including M.dim=0 and " +
		"the empty manifold. No proper embedding theorem for noncompact manifolds is asserted.",
	Deps: []registry.EntryLike{
		CompactSmoothEmbedding,
		EmbeddingProjectionStep,
		smooth_manifold.CompactInjectiveImmersion,
		smooth_manifold.ImmersionCompose,
		vec_smooth.LinearSmoothMap,
	},
	Build: family.Card(Statement{
		Binders: "∀M:smooth_manifold_on(A).",
		Hypotheses: []string{
			"compact_in(M.topology, ⋃M.topology)",
		},
		Conclusion: "∃i:(A → num → real). " +
			"    smooth_manifold_embedding(M, euclidean_manifold(2 * M.dim + 1), i)",
	},
		"Start with CompactSmoothEmbedding. If its dimension exceeds 2*M.dim+1, repeatedly apply "+
			"EmbeddingProjectionStep; if it is smaller, include it by zero padding, which is an injective "+
			"linear immersion. CompactInjectiveImmersion supplies the image topology after padding."),
})}

var WhitneyImmersion = whitneyImmersionThm{family.Add(registry.ProofEntry{
	Name: "WhitneyImmersion",
	Key:  "prop_d4c4a56b943b97a7",
	Reading: "The point map need not be injective. In dimension zero this " +
		"distinction allows any compact zero-manifold to immerse in zero-space.",
	Deps: []registry.EntryLike{
		CompactSmoothEmbedding,
		smooth_manifold.EmbeddingDef,
		ImmersionProjectionStep,
		smooth_manifold.ImmersionCompose,
		vec_smooth.LinearSmoothMap,
	},
	Build: family.Card(Statement{
		Binders: "∀M:smooth_manifold_on(A).",
		Hypotheses: []string{
			"compact_in(M.topology, ⋃M.topology)",
		},
		Conclusion: "∃i:(A → num → real). smooth_manifold_immersion(M, euclidean_manifold(2 * M.dim), i)",
	},
		"Discard the topological clause of CompactSmoothEmbedding and lower the target dimension "+
			"with ImmersionProjectionStep until it is 2*M.dim. If necessary, zero padding reaches "+
			"that dimension from below. For M.dim=0 the result may identify all points in the "+
			"singleton zero-space, which still has injective maps between the zero tangent spaces."),
})}

// EmbeddingStabilizationIsotopy — any two smooth Euclidean embeddings of a
// compact manifold become smoothly isotopic through embeddings once placed in
// orthogonal coordinate blocks of their sum dimension.
var EmbeddingStabilizationIsotopy = embeddingStabilizationIsotopyThm{family.Add(registry.ProofEntry{
	Name: "EmbeddingStabilizationIsotopy",
	Key:  "prop_15a22ac38dc1e64d",
	Reading: "The isotopy runs on the entire real time line via the linear homotopy " +
		"H((x, t)) = ((1 − t(0)) f₁(x), t(0) f₂(x)) in ℝ^(N₁ + N₂). At every real time t at " +
		"least one of 1 − t(0) and t(0) is nonzero, so injectivity and the immersion " +
		"condition hold at every time, including empty manifolds, M.dim = 0 and N₁ or N₂ = 0.",
	Deps: []registry.EntryLike{
		smooth_manifold.EmbeddingDef,
		smooth_manifold.ImmersionDef,
		smooth_manifold.ProductManifold,
		smooth_manifold.EuclideanOpenManifold,
		smooth_manifold.SmoothMapCompatibleCharts,
		smooth_manifold.SmoothMapIdentity,
		smooth_manifold.SmoothMapConstant,
		smooth_manifold.SmoothMapCompose,
		smooth_manifold.SmoothProductPair,
		smooth_manifold.CompactInjectiveImmersion,
		vec_smooth.SmoothMul,
		vec_smooth.SmoothSub,
		vec_smooth.SmoothConst,
		vec_smooth.SmoothCoordinate,
		vec_smooth.PartialDerivativeMul,
		vec_smooth.JacobianMatrixDef,
	},
	Build: family.Card(Statement{
		Binders: "∀M:manifold_ops(A). ∀N₁ N₂:num. ∀f₁ f₂:(A → num → real).",
		Hypotheses: []string{
			"compact_in(M.topology, ⋃M.topology)",
			"smooth_manifold_embedding(M, euclidean_manifold(N₁), f₁)",
			"smooth_manifold_embedding(M, euclidean_manifold(N₂), f₂)",
		},
		Conclusion: "∃H:(prod(A, num → real) → num → real). " +
			"    smooth_manifold_map(product_manifold(M, euclidean_manifold(1)), " +
			"        euclidean_manifold(N₁ + N₂), " +
			"        H) ∧ " +
			"    (∀t:(num → real). " +
			"        vec⟨1⟩(t) ⇒ " +
			"        smooth_manifold_embedding(M, euclidean_manifold(N₁ + N₂), λx:A. H((x, t)))) ∧ " +
			"    (∀x:A. " +
			"        x ∈ ⋃M.topology ⇒ " +
			"        H((x, (λj:num. &0))) = f₁(x) ∧ " +
			"        H((x, (λj:num. COND(j = 0, &1, &0)))) = " +
			"        (λj:num. COND(j < N₁, &0, COND(j < N₁ + N₂, f₂(x, j - N₁), &0))))",
	},
		"Set H((x, t), j) = (1 − t(0)) f₁(x, j) for j < N₁, t(0) f₂(x, j − N₁) for N₁ ≤ j < N₁ + N₂, and "+
			"0 otherwise. In product charts of M × ℝ each coordinate is smooth (SmoothMapCompatibleCharts, "+
			"SmoothMul, SmoothSub, SmoothConst, SmoothCoordinate), so H is a smooth manifold map. At t = 0 "+
			"this gives f₁(x) (padded past N₁) and at t = 1 it gives the shifted block (0, f₂(x)). For any "+
			"fixed t with vec⟨1⟩(t), x ↦ H((x, t)) is smooth (SmoothProductPair, SmoothMapCompose); since 1 "+
			"− t(0) and t(0) cannot both vanish, the nonvanishing block inherits injectivity and injective "+
			"coordinate Jacobians (PartialDerivativeMul, JacobianMatrixDef) from f₁ or f₂, and "+
			"CompactInjectiveImmersion makes it a smooth embedding."),
})}
