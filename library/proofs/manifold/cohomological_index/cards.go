package cohomological_index

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_dimension"
	"github.com/euc-ai/xugo/library/proofs/manifold/chern_thom"
	"github.com/euc-ai/xugo/library/proofs/manifold/chern_weil"
	"github.com/euc-ai/xugo/library/proofs/manifold/compact_chern"
	"github.com/euc-ai/xugo/library/proofs/manifold/compact_de_rham"
	"github.com/euc-ai/xugo/library/proofs/manifold/de_rham"
	"github.com/euc-ai/xugo/library/proofs/manifold/de_rham_product"
	"github.com/euc-ai/xugo/library/proofs/manifold/embedding_normal"
	"github.com/euc-ai/xugo/library/proofs/manifold/index_comparison"
	"github.com/euc-ai/xugo/library/proofs/manifold/manifold_cotangent"
	"github.com/euc-ai/xugo/library/proofs/manifold/manifold_embedding"
	"github.com/euc-ai/xugo/library/proofs/manifold/riemannian"
	"github.com/euc-ai/xugo/library/proofs/manifold/tangent"
	"github.com/euc-ai/xugo/library/proofs/manifold/topological_index"
	"github.com/euc-ai/xugo/library/registry"
)

var CotangentOrientation = cotangentOrientationThm{family.Add(registry.ProofEntry{
	Name: "CotangentOrientation",
	Key:  "prop_253d415d74dc3b0b",
	Reading: "The block and interleaved cotangent manifolds have exactly the same " +
		"compatible smooth charts, so their normalized form spaces and compact cohomology " +
		"carriers coincide. The chosen orientations can differ by the displayed permutation sign.",
	Deps: []registry.EntryLike{manifold_cotangent.CotangentManifold, symplecticManifoldDef},
	Build: family.Card(Statement{
		Binders: "∀M:smooth_manifold_on(A).",
		Conclusion: "oriented_manifold_on(cotangent_manifold(M)) ∧ " +
			"oriented_manifold_on(cotangent_symplectic_manifold(M))",
	},
		"The cotangent transition has diagonal Jacobian blocks J and "+
			"inverse-transpose J, so their determinant product is positive. The "+
			"fixed coordinate permutation gives the symplectic oriented atlas."),
})}

var ComplexTangent = complexTangentThm{family.Add(registry.ProofEntry{
	Name: "ComplexTangent",
	Key:  "prop_846eba691617a47e",
	Deps: []registry.EntryLike{
		topological_index.NormalProjectionSmooth,
		embedding_normal.NormalProjectionSpec,
		module_dimension.IdempotentTraceIsRank,
		module_dimension.AnnihilatorDimension,
		module_dimension.TraceFromBasis,
		tangent.EuclideanDifferentialLinear,
		tangent.EuclideanDifferentialInjective,
		tangent.TangentChartIsomorphism,
		module_dimension.IsomorphismDim,
		module_dimension.FreeModuleDim,
	},
	Build: family.Card(Statement{
		Binders: "∀M:manifold_ops(A). ∀N:num. ∀f:(A → num → real).",
		Hypotheses: []string{
			"smooth_manifold_embedding(M, euclidean_manifold(N), f)",
		},
		Conclusion: "smooth_projection_bundle(M, embedding_complex_tangent(M, N, f)) ∧ " +
			"(∀x:A. x ∈ ⋃M.topology ⇒ projection_rank(embedding_complex_tangent(M, N, f), x) = M.dim) ∧ " +
			"projection_isomorphic(M.topology, " +
			"    projection_sum(embedding_complex_tangent(M, N, f), embedding_normal_bundle(M, N, f)), " +
			"    projection_trivial(M.topology, N))",
	},
		"The differential identifies the real tangent bundle with the orthogonal tangent image. "+
			"Complexification gives the displayed projection, orthogonal to the complexified normal "+
			"projection. Its trace at the point, that of the real projection read in the coordinate basis "+
			"of ℝ^N (TraceFromBasis), is the dimension of its image (IdempotentTraceIsRank), the complement "+
			"of the normal image (NormalProjectionSpec): the tangent image, of dimension M.dim, the "+
			"differential being linear and injective (EuclideanDifferentialLinear, "+
			"EuclideanDifferentialInjective) on the tangent module, isomorphic to ℝ^(M.dim) "+
			"(TangentChartIsomorphism, IsomorphismDim, FreeModuleDim), while the normal image has dimension "+
			"N less that (AnnihilatorDimension); the choice in projection_rank picks the trace M.dim."),
})}

var EmbeddedTangentIsomorphic = embeddedTangentIsomorphicThm{family.Add(registry.ProofEntry{
	Name: "EmbeddedTangentIsomorphic",
	Key:  "prop_c787fb25f88a2c02",
	Deps: []registry.EntryLike{
		ComplexTangent,
		topological_index.NormalProjectionSmooth,
		embedding_normal.NormalProjectionSpec,
	},
	Build: family.Card(Statement{
		Binders: "∀M:manifold_ops(A). ∀N₁ N₂:num. ∀f g:(A → num → real).",
		Hypotheses: []string{
			"smooth_manifold_embedding(M, euclidean_manifold(N₁), f)",
			"smooth_manifold_embedding(M, euclidean_manifold(N₂), g)",
		},
		Conclusion: "projection_isomorphic(M.topology, " +
			"    embedding_complex_tangent(M, N₁, f), " +
			"    embedding_complex_tangent(M, N₂, g))",
	},
		"At each point the differential of f is injective with image the range of its tangent "+
			"projection. The differential of g composed with the left inverse of the differential of "+
			"f that vanishes on the normal space carries one tangent image onto the other; in charts "+
			"both are smooth matrix formulas, so it and its reverse are continuous. Complexify both."),
})}

var TangentToddOnEmbedding = tangentToddOnEmbeddingThm{family.Add(registry.ProofEntry{
	Name: "TangentToddOnEmbedding",
	Key:  "prop_177a01212bc4e19d",
	Deps: []registry.EntryLike{ComplexTangent, EmbeddedTangentIsomorphic, chern_weil.ToddIsomorphism},
	Build: family.Card(Statement{
		Binders: "∀M:manifold_ops(A). ∀N k:num. ∀f:(A → num → real).",
		Hypotheses: []string{
			"smooth_manifold_embedding(M, euclidean_manifold(N), f)",
		},
		Conclusion: "tangent_todd_class(M, k) = todd_class(M, embedding_complex_tangent(M, N, f), k)",
	},
		"The given embedding witnesses the choice in the definition. Any "+
			"two embedded tangent projections are smooth and isomorphic, and "+
			"isomorphic smooth projections have equal Todd classes."),
})}

var NormalToddCorrection = normalToddCorrectionThm{family.Add(registry.ProofEntry{
	Name: "NormalToddCorrection",
	Key:  "prop_2f0d02390e3a229a",
	Deps: []registry.EntryLike{
		ComplexTangent,
		TangentToddOnEmbedding,
		topological_index.NormalProjectionSmooth,
		chern_weil.ToddDirectSum,
		chern_weil.ToddIsomorphism,
		chern_weil.ToddTrivial,
		chern_thom.InverseTodd,
		de_rham_product.WedgeClass,
		de_rham_product.WedgeBilinear,
		de_rham_product.WedgeAssociative,
		de_rham_product.WedgeGradedCommutative,
		de_rham_product.WedgeUnit,
	},
	Build: family.Card(Statement{
		Binders: "∀M:manifold_ops(A). ∀N k:num. ∀f:(A → num → real).",
		Hypotheses: []string{
			"smooth_manifold_embedding(M, euclidean_manifold(N), f)",
		},
		Conclusion: "inverse_todd_class(M, projection_dual(embedding_normal_bundle(M, N, f)), k) = " +
			"tangent_todd_class(M, k)",
	},
		"The normal projection has real entries, so it is its own dual. Tangent and normal sum to the "+
			"trivial projection, whose Todd class is the unit, so by multiplicativity the tangent Todd "+
			"class inverts the normal one; inverses are unique in the commutative even-degree de Rham ring."),
})}

var IntegrandCarrier = integrandCarrierThm{family.Add(registry.ProofEntry{
	Name: "IntegrandCarrier",
	Key:  "prop_6bcc9c54fd7c43a",
	Deps: []registry.EntryLike{
		TangentToddOnEmbedding,
		ComplexTangent,
		manifold_embedding.CompactSmoothEmbedding,
		chern_weil.GrassmannConnection,
		chern_weil.ToddClosed,
		de_rham.Complex,
		de_rham.DeRhamCocyclesCoboundaries,
		de_rham.PullbackCochain,
		cochain_complex.CohomologyClassCarrier,
		cochain_complex.CohomologyMapHom,
		cochain_complex.CohomologyModuleOn,
		manifold_cotangent.ProjectionSmooth,
		compact_chern.CharacterCarrier,
		compact_de_rham.Complex,
		compact_de_rham.ProductClass,
	},
	Build: family.Card(Statement{
		Binders: "∀M:smooth_manifold_on(A). " +
			"∀a:set(relative_triple(prod(A, prod(set(A), A → num → real) → num → real))).",
		Hypotheses: []string{
			"compact_in(M.topology, ⋃M.topology)",
			"a ∈ kc_group(cotangent_manifold(M).topology).carrier",
		},
		Conclusion: "index_character_class(M, a) ∈ " +
			"compact_de_rham_module(cotangent_manifold(M), 2 * M.dim).carrier",
	},
		"Compactness gives a Euclidean embedding, so each tangent Todd component is the class of a "+
			"closed Todd form of an embedded tangent projection, lying in the de Rham cohomology carrier via "+
			"DeRhamCocyclesCoboundaries and CohomologyClassCarrier. Pulling back along the smooth projection "+
			"(PullbackCochain, CohomologyMapHom) and multiplying with compact_chern_character "+
			"(CharacterCarrier, ProductClass) gives a finite sum in the top-degree compact cohomology module."),
})}

var AtiyahSingerCohomological = atiyahSingerCohomologicalThm{family.Add(registry.ProofEntry{
	Name: "AtiyahSingerCohomological",
	Key:  "prop_607908947b48a379",
	Deps: []registry.EntryLike{
		index_comparison.EmbeddingIndexComparison,
		NormalToddCorrection,
		CotangentOrientation,
		IntegrandCarrier,
		chern_thom.ChernThom,
		manifold_embedding.CompactSmoothEmbedding,
		riemannian.RiemannianMetricExists,
		topological_index.TangentTubeExists,
		topological_index.EmbeddingIndexDefined,
		topological_index.EuclideanBottNormalization,
		compact_de_rham.IntegralClass,
	},
	Build: family.Card(Statement{
		Binders: "∀M:smooth_manifold_on(A). " +
			"∀a:set(relative_triple(prod(A, prod(set(A), A → num → real) → num → real))).",
		Hypotheses: []string{
			"compact_in(M.topology, ⋃M.topology)",
			"a ∈ kc_group(cotangent_manifold(M).topology).carrier",
		},
		Conclusion: "real_of_int(analytic_index(M, a)) = cohomological_index(M, a)",
	},
		"Choose a Euclidean embedding (CompactSmoothEmbedding), Riemannian metric "+
			"(RiemannianMetricExists) and tangent tube (TangentTubeExists). EmbeddingIndexComparison "+
			"identifies analytic_index(M, a) with embedding_topological_index on that embedding data, and "+
			"EmbeddingIndexDefined with EuclideanBottNormalization equates the pushforward to the "+
			"corresponding Bott power. Evaluate its compact Chern character by chern_thom.ChernThom, "+
			"integrated through the oriented tubular identification and open extension: the Euclidean Bott "+
			"character contributes (-1)^N and the complex normal rank (-1)^(N-M.dim), and "+
			"NormalToddCorrection identifies the inverse dual-normal Todd factor with the tangent Todd class."),
})}
