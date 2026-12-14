package topological_index

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_dimension"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_topology"
	"github.com/euc-ai/xugo/library/proofs/manifold/embedding_normal"
	"github.com/euc-ai/xugo/library/proofs/manifold/manifold_cotangent"
	"github.com/euc-ai/xugo/library/proofs/manifold/manifold_diagonal"
	"github.com/euc-ai/xugo/library/proofs/manifold/manifold_embedding"
	"github.com/euc-ai/xugo/library/proofs/manifold/riemannian"
	"github.com/euc-ai/xugo/library/proofs/manifold/smooth_manifold"
	"github.com/euc-ai/xugo/library/proofs/manifold/smooth_projection_bundle"
	"github.com/euc-ai/xugo/library/proofs/manifold/tangent"
	"github.com/euc-ai/xugo/library/proofs/topology/compact"
	"github.com/euc-ai/xugo/library/proofs/topology/continuous"
	"github.com/euc-ai/xugo/library/proofs/topology/k_compact_support"
	"github.com/euc-ai/xugo/library/proofs/topology/k_pushforward"
	"github.com/euc-ai/xugo/library/proofs/topology/k_theory"
	"github.com/euc-ai/xugo/library/proofs/topology/k_thom"
	"github.com/euc-ai/xugo/library/proofs/topology/product_topology"
	"github.com/euc-ai/xugo/library/proofs/topology/projection_bundle"
	"github.com/euc-ai/xugo/library/registry"
)

var NormalProjectionSmooth = normalProjectionSmoothThm{family.Add(registry.ProofEntry{
	Name: "NormalProjectionSmooth",
	Key:  "prop_1d158b021d7d552b",
	Deps: []registry.EntryLike{
		embedding_normal.NormalBundleDef,
		embedding_normal.NormalProjectionDef,
		embedding_normal.NormalProjectionSpec,
		embedding_normal.NormalProjectionRealSmooth,
		smooth_manifold.ImmersionDef,
		smooth_manifold.SmoothMapDef,
		smooth_manifold.FunctionConstant,
		smooth_projection_bundle.SmoothProjectionDef,
		smooth_projection_bundle.SmoothBundleContinuous,
	},
	Build: family.Card(Statement{
		Binders: "∀M:manifold_ops(A). ∀N:num. ∀f:(A → num → real).",
		Hypotheses: []string{
			"smooth_manifold_immersion(M, euclidean_manifold(N), f)",
		},
		Conclusion: "smooth_projection_bundle(M, embedding_normal_bundle(M, N, f)) ∧ " +
			"continuous_projection_bundle(M.topology, embedding_normal_bundle(M, N, f))",
	},
		"The immersion hypothesis supplies smooth_manifold_on(M) (ImmersionDef, SmoothMapDef). By "+
			"embedding_normal.NormalBundleDef, the complex normal bundle has size N, real parts "+
			"embedding_normal_projection(M, N, f, x, i, j) which are smooth on M "+
			"(embedding_normal.NormalProjectionRealSmooth), and identically zero imaginary parts "+
			"(FunctionConstant). Vanishing off ⋃M.topology and outside N × N, together with real symmetry "+
			"and idempotence (NormalProjectionDef, NormalProjectionSpec), satisfy SmoothProjectionDef; "+
			"smooth_projection_bundle.SmoothBundleContinuous yields the continuous projection bundle."),
	Reading: "An immersion is enough: smoothness needs only that df has constant " +
		"rank M.dim, and that f be a homeomorphism onto its image is never used.",
})}

var TangentEmbeddingProper = tangentEmbeddingProperThm{family.Add(registry.ProofEntry{
	Name: "TangentEmbeddingProper",
	Key:  "prop_f078c4e4c92659ce",
	Deps: []registry.EntryLike{
		tangent.TangentManifold,
		tangent.TangentProjection,
		tangent.EuclideanDifferentialBundleSmooth,
		product_topology.IndexedContinuousIff,
		product_topology.IndexedProjectionContinuous,
		product_topology.IndexedHausdorff,
		complex_topology.ContinuousIffParts,
		complex_topology.ComplexHausdorff,
		complex_topology.ComplexCompactIff,
		complex_topology.CoordinateLocallyCompact,
		manifold_diagonal.CompactEmbeddedTangentDisk,
		compact.CompactClosed,
		compact.ClosedSubsetCompact,
		continuous.ImageCompact,
	},
	Build: family.Card(Statement{
		Binders: "∀M:manifold_ops(A). ∀N:num. ∀f:(A → num → real).",
		Hypotheses: []string{
			"compact_in(M.topology, ⋃M.topology)",
			"smooth_manifold_immersion(M, euclidean_manifold(N), f)",
		},
		Conclusion: "kc_proper_map(tangent_manifold(M).topology, " +
			"    complex_coordinate_topology(N), " +
			"    index_tangent_embedding(M, N, f)) ∧ " +
			"closed_in(complex_coordinate_topology(N), " +
			"    image(index_tangent_embedding(M, N, f), tangent_bundle(M)))",
	},
		"The map is continuous coordinatewise (IndexedContinuousIff, ContinuousIffParts), its "+
			"parts being f after the projection (TangentProjection) and the coordinates of df "+
			"(EuclideanDifferentialBundleSmooth). A compact K of complex N-space is closed "+
			"(IndexedHausdorff, CompactClosed) with bounded coordinates (IndexedProjectionContinuous, "+
			"ImageCompact, ComplexCompactIff), so its preimage is a closed subset of a disk {‖df‖ ≤ "+
			"δ}, compact by manifold_diagonal.CompactEmbeddedTangentDisk. A point of the image's "+
			"closure has a compact neighbourhood K (CoordinateLocallyCompact) meeting the image in "+
			"the compact, hence closed, image of the preimage of K."),
	Reading: "Compactness of the base is load-bearing: for the inclusion of (0, 1) in ℝ the " +
		"preimage of [0, 1] + i[−1, 1] is (0, 1) × [−1, 1], not compact. Injectivity of f is never " +
		"used; the closed image follows from properness into the locally compact Hausdorff ℂᴺ.",
})}

var TangentNormalComplexOrientation = tangentNormalComplexOrientationThm{family.Add(registry.ProofEntry{
	Name: "TangentNormalComplexOrientation",
	Key:  "prop_80373a75f5346199",
	Deps: []registry.EntryLike{
		TangentNormalDef,
		NormalProjectionSmooth,
		projection_bundle.PullbackBundle,
		tangent.TangentProjection,
		embedding_normal.NormalProjectionChart,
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
		Conclusion: "continuous_projection_bundle(tangent_manifold(M).topology, " +
			"    index_tangent_normal(M, N, f)) ∧ " +
			"(∀p:prod(A, prod(set(A), A → num → real) → num → real). " +
			"    p ∈ tangent_bundle(M) ⇒ projection_rank(index_tangent_normal(M, N, f), p) + M.dim = N)",
	},
		"Differentiate the real tubular map. Its normal quotient is the pullback of ν⊕ν "+
			"(PullbackBundle, TangentProjection, NormalProjectionSmooth); pairing its two real "+
			"summands gives the stated complexification, with rank N − M.dim: its trace at the point, "+
			"that of the real projection ν read in the coordinate basis of ℝ^N (TraceFromBasis), is "+
			"the dimension of its image (IdempotentTraceIsRank), the orthogonal complement of the "+
			"tangent image (NormalProjectionSpec), of dimension N less that of the image "+
			"(AnnihilatorDimension). The tangent image has dimension M.dim: the differential is "+
			"linear and injective (EuclideanDifferentialLinear, EuclideanDifferentialInjective) on "+
			"the tangent module, isomorphic to ℝ^(M.dim) (TangentChartIsomorphism, IsomorphismDim, "+
			"FreeModuleDim); so the trace is N − M.dim, and the choice in projection_rank picks it."),
})}

var TangentTubeExists = tangentTubeExistsThm{family.Add(registry.ProofEntry{
	Name: "TangentTubeExists",
	Key:  "prop_cd24b0c80bffab77",
	Deps: []registry.EntryLike{
		TangentTubeDef,
		TangentNormalDef,
		tangentEmbeddingDef,
		normalDerivativeDef,
		tangentGermDef,
		NormalProjectionSmooth,
		TangentEmbeddingProper,
		TangentNormalComplexOrientation,
		manifold_embedding.CompactTubularRetraction,
		embedding_normal.NormalProjectionSpec,
		embedding_normal.NormalProjectionChart,
		embedding_normal.NormalProjectionRealSmooth,
	},
	Build: family.Card(Statement{
		Binders: "∀M:manifold_ops(A). ∀N:num. ∀f:(A → num → real).",
		Hypotheses: []string{
			"compact_in(M.topology, ⋃M.topology)",
			"smooth_manifold_embedding(M, euclidean_manifold(N), f)",
		},
		Conclusion: "∃h:(prod(prod(A, prod(set(A), A → num → real) → num → real), num → complex) → " +
			"        num → " +
			"        complex). " +
			"    index_tangent_tube(M, N, f, h)",
	},
		"By manifold_embedding.CompactTubularRetraction, the real normal endpoint map (x, u) ↦ "+
			"f(x) + u embeds the open ε-normal tube diffeomorphically onto an open neighbourhood U ⊆ "+
			"ℝᴺ with smooth retraction r. Differentiating yields the germ index_tubular_germ(M, N, "+
			"f), including the dPν(v)u term (index_normal_derivative, NormalProjectionRealSmooth): "+
			"it is injective and open on the real ε-normal tube over TM, with explicit inverse on U "+
			"× ℝᴺ recovering x = r(y), u = y − f(x), v = dr_y(w) and the imaginary normal component "+
			"w − df_x(v) − dPν_x(v)u. Radially compressing the complex normal fibre into that ε-disk "+
			"while fixing a smaller disk produces a global tubular homeomorphism h onto an open set "+
			"in ℂᴺ agreeing with the germ near the zero section."),
})}

var EuclideanBottNormalization = euclideanBottNormalizationThm{family.Add(registry.ProofEntry{
	Name: "EuclideanBottNormalization",
	Key:  "prop_4755b1d90e917f1e",
	Deps: []registry.EntryLike{
		EuclideanBottTripleDef,
		k_thom.CompactThomIsomorphism,
		k_theory.PointNormalization,
		projection_bundle.TrivialBundle,
		product_topology.IndexedProductCarrier,
		compact.FiniteCompact,
		compact.CompactImpLocallyCompact,
		k_compact_support.HomeomorphismPullbackIsomorphism,
		k_compact_support.CompactComparison,
		k_compact_support.CompactToKDescends,
		k_compact_support.PullbackDescends,
		k_thom.ThomMapDescends,
		k_thom.TrivialExterior,
		k_compact_support.AbelianGroup,
		GroupZpowDef,
		group_homomorphism.MapPow,
		group_homomorphism.MapInv,
	},
	Build: family.Card(
		"∀N:num. "+
			"    group_isomorphism(additive_group(int_ring), "+
			"        kc_group(complex_coordinate_topology(N)), "+
			"        λk:int. "+
			"            group_zpow(kc_group(complex_coordinate_topology(N)), "+
			"                kc_class(complex_coordinate_topology(N), index_bott_triple(N)), "+
			"                k))",
		"The Thom isomorphism over a point. complex_coordinate_topology(0) is one point "+
			"(IndexedProductCarrier, FiniteCompact, CompactImpLocallyCompact), compact and "+
			"Hausdorff, so kc_group(pt) ≅ K(pt) (k_compact_support.CompactComparison) ≅ ℤ by rank "+
			"(k_theory.PointNormalization), and over pt the trivial rank-N bundle gives "+
			"kc_group(pt) ≅ kc_group(E) (k_thom.CompactThomIsomorphism). Each of these maps is "+
			"read on a class through a triple of it (CompactToKDescends, ThomMapDescends, "+
			"PullbackDescends): 1 is the class of u = (trivial line, rank-0 bundle, 0), and its "+
			"Thom product is the Koszul triple exactly. z ↦ (pt, z) is a homeomorphism of complex "+
			"N-space onto E, whose pullback is an isomorphism (HomeomorphismPullbackIsomorphism) "+
			"carrying the Koszul triple to index_bott_triple(N) term for term (TrivialExterior); "+
			"the composite sends 1 to the Bott class, so splitting on 0 ≤ k with MapPow and MapInv "+
			"(GroupZpowDef) identifies it with k ↦ group_zpow(kc_group(ℂᴺ), β, k), N = 0 included."),
})}

var EmbeddingIndexDefined = embeddingIndexDefinedThm{family.Add(registry.ProofEntry{
	Name: "EmbeddingIndexDefined",
	Key:  "prop_8e3b99b66dac65f0",
	Deps: []registry.EntryLike{
		EmbeddingIndexDef,
		EuclideanBottNormalization,
		k_pushforward.PushforwardHomomorphism,
		complex_topology.CoordinateLocallyCompact,
	},
	Build: family.Card(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀N:num. " +
			"∀f:(A → num → real). " +
			"∀h:(prod(prod(A, prod(set(A), A → num → real) → num → real), num → complex) → num → complex). " +
			"∀a:set(relative_triple(prod(A, prod(set(A), A → num → real) → num → real))).",
		Hypotheses: []string{
			"smooth_manifold_embedding(M, euclidean_manifold(N), f)",
			"index_tangent_tube(M, N, f, h)",
			"a ∈ (kc_group(tangent_manifold(M).topology)).carrier",
		},
		Conclusion: "group_zpow(kc_group(complex_coordinate_topology(N)), " +
			"    kc_class(complex_coordinate_topology(N), index_bott_triple(N)), " +
			"    embedding_topological_index(M, N, f, h, a)) = " +
			"kc_tubular_pushforward(tangent_manifold(M).topology, " +
			"    complex_coordinate_topology(N), " +
			"    index_tangent_normal(M, N, f), " +
			"    h, " +
			"    a)",
	},
		"The pushforward lies in the Euclidean compact-support group "+
			"(k_pushforward.PushforwardHomomorphism, complex N-space being locally compact by "+
			"CoordinateLocallyCompact), and the Bott power map is bijective (EuclideanBottNormalization)."),
})}

var PointPushforward = pointPushforwardThm{family.Add(registry.ProofEntry{
	Name: "PointPushforward",
	Key:  "prop_e7b6bf59382feeb",
	Deps: []registry.EntryLike{
		EmbeddingIndexDefined,
		embedding_normal.NormalProjectionChart,
		k_thom.TrivialExterior,
		k_pushforward.TubeRestrictionIndependent,
		k_compact_support.Excision,
		complex_topology.CoordinateLocallyCompact,
	},
	Build: family.Card(Statement{
		Binders: "∀N:num. " +
			"∀h:(prod(prod((num → real), prod(set(num → real), (num → real) → num → real) → num → real), " +
			"            num → complex) → " +
			"        num → " +
			"        complex).",
		Hypotheses: []string{
			"index_tangent_tube(euclidean_manifold(0), N, λy:(num → real). λi:num. &0, h)",
		},
		Conclusion: "kc_tubular_pushforward(tangent_manifold(euclidean_manifold(0)).topology, " +
			"    complex_coordinate_topology(N), " +
			"    index_tangent_normal(euclidean_manifold(0), N, λy:(num → real). λi:num. &0), " +
			"    h, " +
			"    kc_class(tangent_manifold(euclidean_manifold(0)).topology, " +
			"        mk_kc_triple(projection_trivial(tangent_manifold(euclidean_manifold(0)).topology, 1), " +
			"            projection_trivial(tangent_manifold(euclidean_manifold(0)).topology, 0), " +
			"            λp:prod((num → real), " +
			"                    prod(set(num → real), (num → real) → num → real) → num → real). " +
			"            λi:num. " +
			"            λj:num. " +
			"                complex_of_real(&0)))) = " +
			"kc_class(complex_coordinate_topology(N), index_bott_triple(N))",
	},
		"The normal projection of the origin is the identity (embedding_normal.NormalProjectionChart "+
			"at M.dim = 0), so the Koszul triple over the point is the Bott triple (TrivialExterior), "+
			"and the trivial line is the unit of the product. Near the zero section the tube is the "+
			"germ, which at a point is the identity of complex N-space; shrinking the Thom support "+
			"(TubeRestrictionIndependent, complex N-space locally compact by CoordinateLocallyCompact) "+
			"and excision identify the open extension with the Bott class."),
})}

var TubularChoiceIndependent = tubularChoiceIndependentThm{family.Add(registry.ProofEntry{
	Name: "TubularChoiceIndependent",
	Key:  "prop_367bce06706e4115",
	Deps: []registry.EntryLike{
		EmbeddingIndexDefined,
		EuclideanBottNormalization,
		k_pushforward.TubeRestrictionIndependent,
		complex_topology.CoordinateLocallyCompact,
	},
	Build: family.Card(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀N:num. " +
			"∀f:(A → num → real). " +
			"∀h k:(prod(prod(A, prod(set(A), A → num → real) → num → real), num → complex) → num → complex). " +
			"∀a:set(relative_triple(prod(A, prod(set(A), A → num → real) → num → real))).",
		Hypotheses: []string{
			"smooth_manifold_embedding(M, euclidean_manifold(N), f)",
			"index_tangent_tube(M, N, f, h)",
			"index_tangent_tube(M, N, f, k)",
			"a ∈ (kc_group(tangent_manifold(M).topology)).carrier",
		},
		Conclusion: "embedding_topological_index(M, N, f, h, a) = " +
			"embedding_topological_index(M, N, f, k, a)",
	},
		"Both tubular maps agree with the same tangent germ near the zero section; shrinking "+
			"the Thom support and excision (TubeRestrictionIndependent, CoordinateLocallyCompact) "+
			"equate their pushforwards, and injectivity of the Bott isomorphism "+
			"(EmbeddingIndexDefined, EuclideanBottNormalization) equates the resulting integers."),
})}

var TopologicalIndexOnEmbedding = topologicalIndexOnEmbeddingThm{family.Add(registry.ProofEntry{
	Name: "TopologicalIndexOnEmbedding",
	Key:  "prop_6d5eb9dd354ad946",
	Deps: []registry.EntryLike{
		IndexDef,
		TubularChoiceIndependent,
		TangentTubeExists,
		EmbeddingIndexDefined,
		EuclideanBottNormalization,
		manifold_embedding.EmbeddingStabilizationIsotopy,
		k_thom.ThomDirectSum,
		manifold_cotangent.MetricIdentification,
	},
	Build: family.Card(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀N:num. " +
			"∀f:(A → num → real). " +
			"∀g:(prod(set(A), A → num → real) → (num → real) → num → num → real). " +
			"∀h:(prod(prod(A, prod(set(A), A → num → real) → num → real), num → complex) → num → complex). " +
			"∀a:set(relative_triple(prod(A, prod(set(A), A → num → real) → num → real))).",
		Hypotheses: []string{
			"compact_in(M.topology, ⋃M.topology)",
			"smooth_manifold_embedding(M, euclidean_manifold(N), f)",
			"riemannian_metric_on(M, g)",
			"index_tangent_tube(M, N, f, h)",
			"a ∈ (kc_group(cotangent_manifold(M).topology)).carrier",
		},
		Conclusion: "topological_index(M, a) = " +
			"embedding_topological_index(M, " +
			"    N, " +
			"    f, " +
			"    h, " +
			"    kc_pullback(tangent_manifold(M).topology, cotangent_metric_flat(M, g), a))",
	},
		"Stabilize any two embeddings f₁ into ℝ^(N₁) and f₂ into ℝ^(N₂) into ℝ^(N₁ + N₂): adding "+
			"trivial normal summands multiplies the Thom pushforward by the Bott factor in the added "+
			"coordinates via k_thom.ThomDirectSum, preserving the integer coefficient against the Bott "+
			"generator (EmbeddingIndexDefined, EuclideanBottNormalization). In ℝ^(N₁ + N₂), "+
			"manifold_embedding.EmbeddingStabilizationIsotopy joins the stabilized embeddings by a "+
			"smooth isotopy of embeddings, giving a compactly supported homotopy of their pushforwards, "+
			"while TangentTubeExists and TubularChoiceIndependent remove dependence on the tube choice. "+
			"Convex combination of any two Riemannian metrics gives a smooth family of metrics whose "+
			"flat maps (manifold_cotangent.MetricIdentification) yield a uniformly proper bundle "+
			"homotopy on compact supports, so every witness of IndexDef gives the same integer."),
})}

var TopologicalIndexHomomorphism = topologicalIndexHomomorphismThm{family.Add(registry.ProofEntry{
	Name: "TopologicalIndexHomomorphism",
	Key:  "prop_58e226592b8833c",
	Deps: []registry.EntryLike{
		TopologicalIndexOnEmbedding,
		EuclideanBottNormalization,
		TangentTubeExists,
		manifold_embedding.CompactSmoothEmbedding,
		riemannian.RiemannianMetricExists,
		manifold_cotangent.MetricIdentification,
		k_pushforward.PushforwardHomomorphism,
		k_compact_support.ProperPullback,
		complex_topology.CoordinateLocallyCompact,
	},
	Build: family.Card(Statement{
		Binders:    "∀M:smooth_manifold_on(A).",
		Hypotheses: []string{"compact_in(M.topology, ⋃M.topology)"},
		Conclusion: "group_homomorphism(kc_group(cotangent_manifold(M).topology), " +
			"    additive_group(int_ring), " +
			"    topological_index(M))",
	},
		"Fix one Euclidean embedding (CompactSmoothEmbedding), Riemannian metric "+
			"(RiemannianMetricExists) and tube (TangentTubeExists). By TopologicalIndexOnEmbedding, the "+
			"defining map is a composite of group homomorphisms (ProperPullback via MetricIdentification, "+
			"PushforwardHomomorphism) and the inverse Bott isomorphism (EuclideanBottNormalization)."),
})}
