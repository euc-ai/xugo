package index_comparison

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/analysis/bott_operator"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_topology"
	"github.com/euc-ai/xugo/library/proofs/manifold/analytic_index"
	"github.com/euc-ai/xugo/library/proofs/manifold/manifold_cotangent"
	"github.com/euc-ai/xugo/library/proofs/manifold/manifold_embedding"
	"github.com/euc-ai/xugo/library/proofs/manifold/riemannian"
	"github.com/euc-ai/xugo/library/proofs/manifold/smooth_manifold"
	"github.com/euc-ai/xugo/library/proofs/manifold/sobolev_section"
	"github.com/euc-ai/xugo/library/proofs/manifold/tangent"
	"github.com/euc-ai/xugo/library/proofs/manifold/topological_index"
	"github.com/euc-ai/xugo/library/proofs/manifold/torus_manifold"
	"github.com/euc-ai/xugo/library/proofs/topology/continuous"
	"github.com/euc-ai/xugo/library/proofs/topology/k_compact_support"
	"github.com/euc-ai/xugo/library/proofs/topology/product_topology"
	"github.com/euc-ai/xugo/library/registry"
)

var OpenTangentTransport = openTangentTransportThm{family.Add(registry.ProofEntry{
	Name: "OpenTangentTransport",
	Key:  "prop_64df398c49751486",
	Deps: []registry.EntryLike{
		k_compact_support.OpenExtensionHomomorphism,
		k_compact_support.ProperPullback,
	},
	Build: family.Card(Statement{
		Binders: "∀M:manifold_ops(A). ∀N:manifold_ops(B). ∀f:(A → B).",
		Hypotheses: []string{
			"smooth_manifold_embedding(M, N, f)",
			"M.dim = N.dim",
			"image(f, ⋃M.topology) ∈ N.topology",
		},
		Conclusion: "image(tangent_map(M, N, f), tangent_bundle(M)) ∈ tangent_manifold(N).topology ∧ " +
			"homeomorphic_map(tangent_manifold(M).topology, " +
			"    subtopology(tangent_manifold(N).topology, image(tangent_map(M, N, f), tangent_bundle(M))), " +
			"    tangent_map(M, N, f)) ∧ " +
			"group_homomorphism(kc_group(tangent_manifold(M).topology), " +
			"    kc_group(tangent_manifold(N).topology), " +
			"    tangent_open_push(M, N, f))",
	},
		"An equal-dimensional smooth open embedding is a local diffeomorphism; its "+
			"differential is a bundle isomorphism onto the open tangent image. "+
			"Transport through its proper inverse and open extension give the group map."),
})}

var EuclideanTangentCoordinates = euclideanTangentCoordinatesThm{family.Add(registry.ProofEntry{
	Name: "EuclideanTangentCoordinates",
	Key:  "prop_a6bcc9f96de3e575",
	Deps: []registry.EntryLike{
		smooth_manifold.EuclideanOpenManifold,
		smooth_manifold.AtlasMemberCompatible,
		tangent.TangentManifold,
		tangent.TangentChartImage,
		tangent.TangentChartInverse,
		tangent.TangentChartReconstruct,
		tangent.TangentFromChart,
		product_topology.IndexedProductCarrier,
		complex_topology.CoordinateRealHomeomorphism,
		continuous.HomeomorphismCompose,
		continuous.HomeomorphismInverse,
		continuous.ImageCompact,
	},
	Build: family.Card(
		"∀n:num. "+
			"    homeomorphic_map(tangent_manifold(euclidean_manifold(n)).topology, "+
			"        complex_coordinate_topology(n), "+
			"        euclidean_tangent_coordinates(n)) ∧ "+
			"    kc_proper_map(tangent_manifold(euclidean_manifold(n)).topology, "+
			"        complex_coordinate_topology(n), "+
			"        euclidean_tangent_coordinates(n))",
		"The identity chart is compatible (EuclideanOpenManifold, AtlasMemberCompatible) and "+
			"defined everywhere, so its tangent chart is a homeomorphism of the whole tangent bundle "+
			"onto ℝ²ⁿ (TangentManifold, TangentChartImage, TangentChartInverse), a tangent vector "+
			"being its identity-chart component (TangentChartReconstruct, TangentFromChart). The "+
			"hard step is ℝ²ⁿ ≅ ℂⁿ, complex_topology.CoordinateRealHomeomorphism; the map is the "+
			"composite (HomeomorphismCompose). Properness is a corollary: the preimage of a compact "+
			"set is its image under the continuous inverse (HomeomorphismInverse, ImageCompact)."),
})}

var TangentIndexMetricIndependent = tangentIndexMetricIndependentThm{family.Add(registry.ProofEntry{
	Name: "TangentIndexMetricIndependent",
	Key:  "prop_6a9e9914dbbb4777",
	Deps: []registry.EntryLike{
		manifold_cotangent.MetricIdentification,
		analytic_index.IndexClassIndependent,
	},
	Build: family.Card(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀g:(prod(set(A), A → num → real) → (num → real) → num → num → real). " +
			"∀a:set(relative_triple(prod(A, prod(set(A), A → num → real) → num → real))).",
		Hypotheses: []string{
			"compact_in(M.topology, ⋃M.topology)",
			"riemannian_metric_on(M, g)",
			"a ∈ kc_group(tangent_manifold(M).topology).carrier",
		},
		Conclusion: "tangent_analytic_index(M, a) = " +
			"analytic_index(M, " +
			"    kc_pullback(cotangent_manifold(M).topology, " +
			"        inverse_on(tangent_bundle(M), cotangent_metric_flat(M, g)), " +
			"        a))",
	},
		"Convex interpolation between positive metrics gives inverse bundle maps with "+
			"uniform bounds over the compact base and parameter interval. Their pullbacks of "+
			"a fixed compact support form one compact homotopy, so the symbol classes agree."),
})}

var AmbientIndexHomomorphism = ambientIndexHomomorphismThm{family.Add(registry.ProofEntry{
	Name: "AmbientIndexHomomorphism",
	Key:  "prop_37547c395a53e1fd",
	Deps: []registry.EntryLike{
		OpenTangentTransport,
		EuclideanTangentCoordinates,
		TangentIndexMetricIndependent,
		analytic_index.AnalyticIndexHomomorphism,
		torus_manifold.ClosedTorus,
		torus_manifold.EuclideanOpenEmbedding,
		riemannian.RiemannianMetricExists,
	},
	Build: family.Card(
		"∀n:num. "+
			"    group_homomorphism(kc_group(complex_coordinate_topology(n)), "+
			"        additive_group(int_ring), "+
			"        euclidean_analytic_index(n))",
		"Transport to the open tangent chart of the closed "+
			"torus and use additivity of the analytic index."),
})}

var BottEmbeddingIndex = bottEmbeddingIndexThm{family.Add(registry.ProofEntry{
	Name: "BottEmbeddingIndex",
	Key:  "prop_78325807321c43f8",
	Deps: []registry.EntryLike{
		TangentIndexMetricIndependent,
		analytic_index.SymbolClassRealization,
		analytic_index.AnalyticIndexOnOperators,
		analytic_index.OrderReduction,
		bott_operator.BottFredholmIndex,
		bott_operator.HermiteCorrespondence,
		bott_operator.HermiteIntertwining,
		bott_operator.GaussianPoincare,
		bott_operator.OrthogonalDomain,
		bott_operator.OrthogonalOperatorCommutes,
		bott_operator.GroundFrameIndependent,
		riemannian.RiemannianMetricExists,
		sobolev_section.LocalizationExists,
	},
	Build: family.Card(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀N:num. " +
			"∀f:(A → num → real). " +
			"∀h:(prod(prod(A, prod(set(A), A → num → real) → num → real), num → complex) → num → complex). " +
			"∀a:set(relative_triple(prod(A, prod(set(A), A → num → real) → num → real))).",
		Hypotheses: []string{
			"compact_in(M.topology, ⋃M.topology)",
			"smooth_manifold_embedding(M, euclidean_manifold(N), f)",
			"index_tangent_tube(M, N, f, h)",
			"a ∈ kc_group(tangent_manifold(M).topology).carrier",
		},
		Conclusion: "euclidean_analytic_index(N, " +
			"    kc_tubular_pushforward(tangent_manifold(M).topology, " +
			"        complex_coordinate_topology(N), " +
			"        index_tangent_normal(M, N, f), " +
			"        h, " +
			"        a)) = " +
			"tangent_analytic_index(M, a)",
	},
		"Use orthogonal normal frames to descend the full Bott graph-domain operator, whose "+
			"Gaussian kernel line is fixed. Lift the base operator with the induced normal "+
			"connection and form the graded product. Unify orders before clutching along the "+
			"annulus, where the position term is invertible, and extend by identity on the torus. "+
			"The Gaussian spectral gap controls the curvature and cutoff errors for large scaling; "+
			"the resulting index is the base index. Its symbol is the Koszul Thom pushforward with "+
			"the chosen z convention; analytic excision identifies the tubular realization."),
})}

var PointAnalyticIndex = pointAnalyticIndexThm{family.Add(registry.ProofEntry{
	Name: "PointAnalyticIndex",
	Key:  "prop_faa5557e64e17179",
	Deps: []registry.EntryLike{
		TangentIndexMetricIndependent,
		analytic_index.AnalyticIndexOnOperators,
		manifold_embedding.PointEmbedding,
		riemannian.RiemannianMetricExists,
		sobolev_section.LocalizationExists,
	},
	Build: family.Card(
		"tangent_analytic_index(euclidean_manifold(0), "+
			"    kc_class(tangent_manifold(euclidean_manifold(0)).topology, "+
			"        mk_kc_triple(projection_trivial(tangent_manifold(euclidean_manifold(0)).topology, 1), "+
			"            projection_trivial(tangent_manifold(euclidean_manifold(0)).topology, 0), "+
			"            λp:prod((num → real), "+
			"                    prod(set(num → real), (num → real) → num → real) → num → real). "+
			"            λi:num. "+
			"            λj:num. "+
			"                complex_of_real(&0)))) = "+
			"int_of_num(1)",
		"A point has one-dimensional sections of the trivial line and an empty punctured "+
			"cotangent space, so every symbol is elliptic. The zero operator from the trivial line to "+
			"the zero bundle realizes this class, whatever the metric, and its Fredholm index is one."),
})}

var AmbientBottNormalization = ambientBottNormalizationThm{family.Add(registry.ProofEntry{
	Name: "AmbientBottNormalization",
	Key:  "prop_5c568b3bd100009",
	Deps: []registry.EntryLike{
		BottEmbeddingIndex,
		PointAnalyticIndex,
		manifold_embedding.PointEmbedding,
		topological_index.TangentTubeExists,
		topological_index.PointPushforward,
	},
	Build: family.Card(
		"∀n:num. "+
			"    euclidean_analytic_index(n, "+
			"        kc_class(complex_coordinate_topology(n), index_bott_triple(n))) = "+
			"    int_of_num(1)",
		"Embed a point at the origin and choose a tube. The Bott embedding index equates "+
			"the ambient index of the pushed unit class with the index of the unit class on "+
			"the point, which is one, and the pushed unit class is the Bott generator."),
})}

var EmbeddingIndexComparison = embeddingIndexComparisonThm{family.Add(registry.ProofEntry{
	Name: "EmbeddingIndexComparison",
	Key:  "prop_5161ecdabca5e948",
	Deps: []registry.EntryLike{
		BottEmbeddingIndex,
		AmbientBottNormalization,
		AmbientIndexHomomorphism,
		TangentIndexMetricIndependent,
		topological_index.EmbeddingIndexDefined,
		manifold_cotangent.MetricIdentification,
		k_compact_support.ProperPullback,
		k_compact_support.HomeomorphismPullbackIsomorphism,
		topological_index.GroupZpowDef,
		group_homomorphism.MapPow,
		group_homomorphism.MapInv,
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
			"a ∈ kc_group(cotangent_manifold(M).topology).carrier",
		},
		Conclusion: "analytic_index(M, a) = " +
			"embedding_topological_index(M, " +
			"    N, " +
			"    f, " +
			"    h, " +
			"    kc_pullback(tangent_manifold(M).topology, cotangent_metric_flat(M, g), a))",
	},
		"Let b be the pullback of a along cotangent_metric_flat(M, g). MetricIdentification, "+
			"ProperPullback and HomeomorphismPullbackIsomorphism place b in the tangent "+
			"compact-support group and invert the pullback, so TangentIndexMetricIndependent "+
			"identifies analytic_index(M, a) with tangent_analytic_index(M, b). BottEmbeddingIndex "+
			"equates this with euclidean_analytic_index of the tubular pushforward of b, which "+
			"EmbeddingIndexDefined expresses as the Bott power at embedding_topological_index(M, "+
			"N, f, h, b). AmbientIndexHomomorphism, GroupZpowDef with MapPow, MapInv and "+
			"AmbientBottNormalization evaluate that power to the same integer."),
})}

var AtiyahSingerIndex = atiyahSingerIndexThm{family.Add(registry.ProofEntry{
	Name: "AtiyahSingerIndex",
	Key:  "prop_9461eb7903c98ccf",
	Deps: []registry.EntryLike{
		EmbeddingIndexComparison,
		topological_index.IndexDef,
		manifold_embedding.CompactSmoothEmbedding,
		riemannian.RiemannianMetricExists,
		topological_index.TangentTubeExists,
	},
	Build: family.Card(Statement{
		Binders: "∀M:smooth_manifold_on(A). " +
			"∀a:set(relative_triple(prod(A, prod(set(A), A → num → real) → num → real))).",
		Hypotheses: []string{
			"compact_in(M.topology, ⋃M.topology)",
			"a ∈ kc_group(cotangent_manifold(M).topology).carrier",
		},
		Conclusion: "analytic_index(M, a) = topological_index(M, a)",
	},
		"CompactSmoothEmbedding, RiemannianMetricExists and TangentTubeExists supply a "+
			"witness (N, f, g, h) for the choice in topological_index.IndexDef. The chosen value "+
			"topological_index(M, a) therefore equals embedding_topological_index on some valid "+
			"embedding data, which EmbeddingIndexComparison equates with analytic_index(M, a)."),
})}
