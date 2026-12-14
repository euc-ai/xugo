package embedding_normal

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/manifold/smooth_manifold"
	"github.com/euc-ai/xugo/library/proofs/manifold/tangent"
	"github.com/euc-ai/xugo/library/proofs/vector/determinant"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_smooth"
	"github.com/euc-ai/xugo/library/registry"
)

// NormalProjectionSpec — at a carrier point the selected normal projection is a padded
// symmetric idempotent whose image is the normal space.
var NormalProjectionSpec = normalProjectionSpecThm{family.Add(registry.ProofEntry{
	Name: "NormalProjectionSpec",
	Key:  "prop_e54967f632893788",
	Reading: "Only x ∈ ⋃M.topology is assumed. The normal space is the orthogonal complement " +
		"of a set of vectors in ℝ^N whatever f is; at a point with no tangent vectors it is all " +
		"of ℝ^N and the projection is the identity. Off the carrier the definition is zero.",
	Deps: []registry.EntryLike{
		NormalProjectionDef,
		euclidean.SubspaceComplementProjection,
		euclidean.DotIsSum,
	},
	Build: family.Card(Statement{
		Binders:    "∀M:manifold_ops(A). ∀N:num. ∀f:(A → num → real). ∀x:A.",
		Hypotheses: []string{"x ∈ ⋃M.topology"},
		Conclusion: "(∀i j:num. N ≤ i ∨ N ≤ j ⇒ «normal projection»(i, j) = &0) ∧ " +
			"(∀i j:num. «normal projection»(i, j) = «normal projection»(j, i)) ∧ " +
			"(∀i j:num. " +
			"    i < N ∧ j < N ⇒ " +
			"    real_sum({k:num | k < N}, λk:num. «normal projection»(i, k) * «normal projection»(k, j)) = " +
			"    «normal projection»(i, j)) ∧ " +
			"image(λu:(num → real). λi:num. " +
			"        COND(i < N, real_sum({j:num | j < N}, λj:num. «normal projection»(i, j) * u(j)), &0), " +
			"    {u:(num → real) | vec⟨N⟩(&0, u)}) = " +
			"«normal space»",
		Abbrev: Abbrev{
			{Name: "normal projection", Text: "embedding_normal_projection(M, N, f, x)"},
			{Name: "normal space", Text: "{u:(num → real) | " +
				"    vec⟨N⟩(&0, u) ∧ " +
				"    (∀v:(prod(set(A), A → num → real) → num → real). " +
				"        tangent_vector_on(M, x, v) ⇒ " +
				"        real_sum({i:num | i < N}, " +
				"            λi:num. u(i) * manifold_euclidean_differential(M, N, f, x, v, i)) = " +
				"        &0)}"},
		},
	},
		"Apply euclidean.SubspaceComplementProjection at dimension N to the set of differential "+
			"images {manifold_euclidean_differential(M, N, f, x, v) | tangent_vector_on(M, x, v)}. "+
			"By euclidean.DotIsSum its orthogonal complement matches the normal space, so the "+
			"resulting padded symmetric idempotent matrix witnesses the ε in NormalProjectionDef."),
})}

// NormalProjectionChart — in a compatible chart at x the normal projection of an immersion
// is I − J(JᵀJ)⁻¹Jᵀ, with J the Jacobian of f in that chart.
var NormalProjectionChart = normalProjectionChartThm{family.Add(registry.ProofEntry{
	Name: "NormalProjectionChart",
	Key:  "prop_9ae931691cae3133",
	Deps: []registry.EntryLike{
		NormalProjectionSpec,
		tangent.EuclideanDifferentialCoordinate,
		tangent.TangentFromChart,
		smooth_manifold.ImmersionDef,
		determinant.DeterminantZeroIffDependent,
		determinant.MatrixInverse,
	},
	Build: family.Card(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀N:num. " +
			"∀f:(A → num → real). " +
			"∀c:prod(set(A), A → num → real). " +
			"∀x:A. " +
			"∀i j:num.",
		Hypotheses: []string{
			"smooth_manifold_immersion(M, euclidean_manifold(N), f)",
			"compatible_chart(M, c)",
			"x ∈ fst(c)",
			"i < N",
			"j < N",
		},
		Conclusion: "embedding_normal_projection(M, N, f, x, i, j) = " +
			"COND(i = j, &1, &0) - " +
			"real_sum({a:num | a < M.dim}, " +
			"    λa:num. " +
			"        real_sum({b:num | b < M.dim}, " +
			"            λb:num. «J»(i, a) * matrix_inverse(real_field_ops, M.dim, «Gram», a, b) * «J»(j, b)))",
		Abbrev: Abbrev{
			{Name: "J", Text: "vec_jacobian_matrix⟨M.dim, N⟩(f ∘ inverse_on(fst(c), snd(c)), snd(c)(x))"},
			{Name: "Gram", Text: "λa:num. λb:num. real_sum({k:num | k < N}, λk:num. «J»(k, a) * «J»(k, b))"},
		},
	},
		"In c the differential's values are the vectors J·u for padded u ∈ ℝ^(M.dim) "+
			"(tangent.EuclideanDifferentialCoordinate, with tangent.TangentFromChart reaching every "+
			"u), so NormalProjectionSpec's image is the orthogonal complement of the column space of "+
			"J. Injectivity of J (smooth_manifold.ImmersionDef) makes JᵀJ invertible "+
			"(determinant.DeterminantZeroIffDependent, MatrixInverse), and I − J(JᵀJ)⁻¹Jᵀ is a "+
			"symmetric idempotent with that image; two symmetric idempotents with one image are equal."),
	Reading: "The immersion is what makes JᵀJ invertible: its injectivity at the " +
		"codomain's identity chart is injectivity of exactly this J. At M.dim = 0 every " +
		"sum is empty and the projection is the identity, the normal space being all of ℝ^N.",
})}

// NormalProjectionRealSmooth — each real entry of the normal projection of an
// immersion into ℝ^N is a smooth manifold function on M.
var NormalProjectionRealSmooth = normalProjectionRealSmoothThm{family.Add(registry.ProofEntry{
	Name: "NormalProjectionRealSmooth",
	Key:  "prop_105c8e5de5edfd28",
	Reading: "Off the carrier the projection vanishes by NormalProjectionDef, and for N ≤ i " +
		"or N ≤ j it vanishes identically by NormalProjectionSpec, so no index bound is required " +
		"in the hypotheses. At M.dim = 0 the chart formula reduces to the Kronecker delta.",
	Deps: []registry.EntryLike{
		NormalProjectionDef,
		NormalProjectionSpec,
		NormalProjectionChart,
		smooth_manifold.SmoothFunctionDef,
		smooth_manifold.SmoothMapCompatibleCharts,
		smooth_manifold.FunctionConstant,
		vec_smooth.SmoothPartial,
		vec_smooth.SmoothMatrixInverse,
		vec_smooth.SmoothMul,
		vec_smooth.SmoothSum,
		vec_smooth.SmoothSub,
		determinant.DeterminantZeroIffDependent,
	},
	Build: family.Card(Statement{
		Binders: "∀M:manifold_ops(A). ∀N:num. ∀f:(A → num → real). ∀i j:num.",
		Hypotheses: []string{
			"smooth_manifold_immersion(M, euclidean_manifold(N), f)",
		},
		Conclusion: "smooth_manifold_function(M, λx:A. embedding_normal_projection(M, N, f, x, i, j))",
	},
		"Off ⋃M.topology the entry vanishes by NormalProjectionDef, matching SmoothFunctionDef. "+
			"When N ≤ i or N ≤ j it is identically zero by NormalProjectionSpec (FunctionConstant). For "+
			"i < N and j < N, in any compatible chart c of M, NormalProjectionChart writes the "+
			"coordinate entry as δ_{ij} − (J(JᵀJ)⁻¹Jᵀ)_{ij} with J the Jacobian of f ∘ φ_c⁻¹. "+
			"SmoothMapCompatibleCharts and SmoothPartial make the entries of J and JᵀJ smooth; "+
			"injectivity of J makes det(JᵀJ) ≠ 0 (DeterminantZeroIffDependent), so SmoothMatrixInverse, "+
			"SmoothMul, SmoothSum and SmoothSub yield smoothness on the chart image."),
})}
