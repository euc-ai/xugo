// Euclidean-target differentials are linear on fibers and smooth on the total tangent bundle.

package tangent

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/manifold/smooth_manifold"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_smooth"
	"github.com/euc-ai/xugo/library/registry"
)

var EuclideanDifferentialCoordinate = euclideanDifferentialCoordinateThm{family.Add(registry.ProofEntry{
	Name: "EuclideanDifferentialCoordinate",
	Key:  "prop_e6325a878e6133c9",
	Deps: []registry.EntryLike{
		EuclideanDifferentialDef,
		DifferentialCoordinate,
		smooth_manifold.EuclideanOpenManifold,
		smooth_manifold.AtlasMemberCompatible,
	},
	Build: family.Card(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀N:num. " +
			"∀i:(A → num → real). " +
			"∀x:A. " +
			"∀v:(prod(set(A), A → num → real) → num → real). " +
			"∀c:prod(set(A), A → num → real).",
		Hypotheses: []string{
			"smooth_manifold_map(M, euclidean_manifold(N), i)",
			"tangent_vector_on(M, x, v)",
			"compatible_chart(M, c)",
			"x ∈ fst(c)",
		},
		Conclusion: "manifold_euclidean_differential(M, N, i)(x, v) = " +
			"matrix_act⟨M.dim⟩(vec_jacobian_matrix⟨M.dim, N⟩(i ∘ inverse_on(fst(c), snd(c)), snd(c)(x)), v(c))",
	},
		"Apply DifferentialCoordinate with the target global identity chart. Its coordinate "+
			"function is identity, so the coordinate map reduces to i after the inverse source chart."),
})}

var EuclideanDifferentialLinear = euclideanDifferentialLinearThm{family.Add(registry.ProofEntry{
	Name: "EuclideanDifferentialLinear",
	Key:  "prop_7884a366850ba73c",
	Reading: "The source carrier consists of normalized tangent families and the target " +
		"carrier of normalized N-vectors. Linearity is not asserted on arbitrary chart families.",
	Deps: []registry.EntryLike{
		EuclideanDifferentialDef,
		DifferentialLinear,
		TangentChartIsomorphism,
		module_homomorphism.HomCompose,
	},
	Build: family.Card(Statement{
		Binders: "∀M:manifold_ops(A). ∀N:num. ∀i:(A → num → real). ∀x:A.",
		Hypotheses: []string{
			"smooth_manifold_map(M, euclidean_manifold(N), i)",
			"x ∈ ⋃M.topology",
		},
		Conclusion: "module_homomorphism(real_ring, " +
			"    tangent_module(M, x), " +
			"    function_module(regular_module(real_ring), {j:num | j < N}), " +
			"    manifold_euclidean_differential(M, N, i)(x))",
	},
		"Compose DifferentialLinear with evaluation in the global identity "+
			"chart of Euclidean space. TangentChartIsomorphism identifies this "+
			"evaluation with an isomorphism to the normalized N-vector module."),
})}

var EuclideanDifferentialInjective = euclideanDifferentialInjectiveThm{family.Add(registry.ProofEntry{
	Name: "EuclideanDifferentialInjective",
	Key:  "prop_77f4f88e89ee68f5",
	Reading: "The immersion hypothesis is required: a constant map can kill " +
		"every nonzero tangent vector. Zero-dimensional source fibers are singletons.",
	Deps: []registry.EntryLike{
		EuclideanDifferentialDef,
		ImmersionDifferentialIff,
		TangentChartIsomorphism,
	},
	Build: family.Card(Statement{
		Binders: "∀M:manifold_ops(A). ∀N:num. ∀i:(A → num → real). ∀x:A.",
		Hypotheses: []string{
			"smooth_manifold_immersion(M, euclidean_manifold(N), i)",
			"x ∈ ⋃M.topology",
		},
		Conclusion: "injective_on(tangent_module(M, x).carrier, " +
			"    manifold_euclidean_differential(M, N, i)(x))",
	},
		"ImmersionDifferentialIff gives injectivity of the intrinsic differential. Compose "+
			"it with the injective evaluation isomorphism in the global Euclidean chart."),
})}

var EuclideanDifferentialBundleSmooth = euclideanDifferentialBundleSmoothThm{family.Add(registry.ProofEntry{
	Name: "EuclideanDifferentialBundleSmooth",
	Key:  "prop_1a739abab2fb3bb1",
	Deps: []registry.EntryLike{
		EuclideanDifferentialDef,
		TangentMapSmooth,
		TangentManifold,
		TangentChartImage,
		TangentChartInverse,
		smooth_manifold.SmoothMapCompose,
		smooth_manifold.SmoothMapEuclidean,
		vec_smooth.LinearSmoothMap,
	},
	Build: family.Card(Statement{
		Binders: "∀M:manifold_ops(A). ∀N:num. ∀i:(A → num → real).",
		Hypotheses: []string{
			"smooth_manifold_map(M, euclidean_manifold(N), i)",
		},
		Conclusion: "smooth_manifold_map(tangent_manifold(M), " +
			"    euclidean_manifold(N), " +
			"    (λp:prod(A, prod(set(A), A → num → real) → num → real). " +
			"        manifold_euclidean_differential(M, N, i)(fst(p), snd(p))))",
	},
		"TangentMapSmooth gives a smooth map to the Euclidean tangent bundle. Its "+
			"global lifted identity chart identifies the fiber evaluation with projection "+
			"onto the second coordinate block, a linear smooth map; compose these maps."),
})}
