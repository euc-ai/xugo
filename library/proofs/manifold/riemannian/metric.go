// Coordinate compatibility gives a positive tangent pairing and metrics induced by immersions.

package riemannian

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/manifold/smooth_manifold"
	"github.com/euc-ai/xugo/library/proofs/manifold/tangent"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_smooth"
	"github.com/euc-ai/xugo/library/registry"
)

var PairingChart = pairingChartThm{family.Add(registry.ProofEntry{
	Name: "PairingChart",
	Key:  "prop_fe705660ef41785d",
	Deps: []registry.EntryLike{
		PairingDef,
		MetricDef,
		tangent.TangentVectorDef,
		smooth_manifold.AtlasSubcover,
	},
	Reading: "The chart must contain x and both vectors must be tangent " +
		"at x. These guards remove the choice and the totalization branch; " +
		"arbitrary component functions do not satisfy this coordinate formula.",
	Build: family.Card(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀g:(prod(set(A), A → num → real) → (num → real) → num → num → real). " +
			"∀x:A. " +
			"∀c:prod(set(A), A → num → real). " +
			"∀v w:(prod(set(A), A → num → real) → num → real).",
		Hypotheses: []string{
			"riemannian_metric_on(M, g)",
			"compatible_chart(M, c)",
			"x ∈ fst(c)",
			"tangent_vector_on(M, x, v)",
			"tangent_vector_on(M, x, w)",
		},
		Conclusion: "riemannian_pairing(M, g, x, v, w) = " +
			"⟪v(c), matrix_act⟨M.dim⟩(g(c, snd(c)(x)), w(c))⟫_(M.dim)",
	},
		"Choose the chart used in PairingDef and compare it with c on their overlap. "+
			"The metric transforms by Jacobian congruence and both tangent components "+
			"transform by the same Jacobian, so the scalar contractions agree."),
})}

var PairingBilinearSymmetric = pairingBilinearSymmetricThm{family.Add(registry.ProofEntry{
	Name: "PairingBilinearSymmetric",
	Key:  "prop_14687134acf3c9ac",
	Reading: "No membership of x in the manifold is asked: off the carrier the " +
		"tangent module at x has an empty carrier, and both claims are vacuous there.",
	Deps: []registry.EntryLike{
		PairingChart,
		MetricDef,
		tangent.TangentModule,
		tangent.TangentChartIsomorphism,
	},
	Build: family.Card(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀g:(prod(set(A), A → num → real) → (num → real) → num → num → real). " +
			"∀x:A.",
		Hypotheses: []string{"riemannian_metric_on(M, g)"},
		Conclusion: "bilinear_map(real_ring, " +
			"    tangent_module(M, x), " +
			"    tangent_module(M, x), " +
			"    regular_module(real_ring), " +
			"    riemannian_pairing(M, g, x)) ∧ " +
			"(∀v w:(prod(set(A), A → num → real) → num → real). " +
			"    tangent_vector_on(M, x, v) ∧ tangent_vector_on(M, x, w) ⇒ " +
			"    riemannian_pairing(M, g, x, v, w) = riemannian_pairing(M, g, x, w, v))",
	},
		"Evaluate all tangent vectors in one active chart. Matrix contraction is bilinear with the fiber "+
			"pointwise operations, and symmetry of the coordinate metric interchanges the two arguments."),
})}

var PairingPositive = pairingPositiveThm{family.Add(registry.ProofEntry{
	Name: "PairingPositive",
	Key:  "prop_650d27dbcc711d35",
	Deps: []registry.EntryLike{PairingChart, MetricDef, tangent.TangentChartReconstruct},
	Reading: "At dimension zero the fiber contains only its zero vector. A " +
		"base point outside the manifold carrier cannot satisfy the tangent premise.",
	Build: family.Card(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀g:(prod(set(A), A → num → real) → (num → real) → num → num → real). " +
			"∀x:A. " +
			"∀v:(prod(set(A), A → num → real) → num → real).",
		Hypotheses: []string{"riemannian_metric_on(M, g)", "tangent_vector_on(M, x, v)"},
		Conclusion: "&0 ≤ riemannian_pairing(M, g, x, v, v) ∧ " +
			"(riemannian_pairing(M, g, x, v, v) = &0 ⇔ v = «zero tangent»)",
	},
		"In any active chart the quadratic form is strictly positive on a nonzero "+
			"coordinate vector. Reconstruction makes that coordinate vector zero exactly "+
			"when the whole tangent family is zero; the zero vector has pairing zero."),
})}

var MetricConvexCombination = metricConvexCombinationThm{family.Add(registry.ProofEntry{
	Name: "MetricConvexCombination",
	Key:  "prop_29e9917b589e641f",
	Deps: []registry.EntryLike{
		MetricDef,
		vec_smooth.SmoothConst,
		vec_smooth.SmoothAdd,
		vec_smooth.SmoothMul,
	},
	Reading: "The interpolation parameter in this statement is a fixed real number. " +
		"Positivity of the two endpoint metrics is needed even when the manifold is not compact.",
	Build: family.Card(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀g h:(prod(set(A), A → num → real) → (num → real) → num → num → real). " +
			"∀t:real.",
		Hypotheses: []string{
			"riemannian_metric_on(M, g)",
			"riemannian_metric_on(M, h)",
			"&0 ≤ t",
			"t ≤ &1",
		},
		Conclusion: "riemannian_metric_on(M, " +
			"    (λc:prod(set(A), A → num → real). λy:(num → real). λi:num. λj:num. " +
			"        (&1 - t) * g(c, y, i, j) + t * h(c, y, i, j)))",
	},
		"Normalization, smoothness, symmetry and the Jacobian compatibility law are preserved "+
			"by the weighted sum. On a nonzero vector both quadratic values are positive and the "+
			"nonnegative coefficients sum to one, including the endpoint parameters."),
})}

var ImmersionMetric = immersionMetricThm{family.Add(registry.ProofEntry{
	Name: "ImmersionMetric",
	Key:  "prop_bb366d8dbb6db1f8",
	Deps: []registry.EntryLike{
		InducedMetricDef,
		MetricDef,
		smooth_manifold.ImmersionDef,
		smooth_manifold.SmoothMapEuclidean,
		vec_smooth.SmoothPartial,
		vec_smooth.SmoothSum,
		vec_smooth.SmoothMul,
		vec_smooth.JacobianChain,
	},
	Reading: "An injective map alone is insufficient; injectivity of its differential is the " +
		"positive-definiteness hypothesis. Source dimension zero and empty manifolds are included.",
	Build: family.Card(Statement{
		Binders:    "∀M:manifold_ops(A). ∀N:num. ∀f:(A → num → real).",
		Hypotheses: []string{"smooth_manifold_immersion(M, euclidean_manifold(N), f)"},
		Conclusion: "riemannian_metric_on(M, riemannian_induced_metric(M, N, f))",
	},
		"Smooth coordinate partials make the Gram entries smooth, and the chain rule gives "+
			"covariant compatibility. The quadratic value is the squared Euclidean norm of the "+
			"coordinate differential applied to v, which is positive for nonzero v by immersion."),
})}

var RiemannianMetricExists = riemannianMetricExistsThm{family.Add(registry.ProofEntry{
	Name: "RiemannianMetricExists",
	Key:  "prop_6587e1cb3693b7a1",
	Deps: []registry.EntryLike{
		smooth_manifold.LocallyFiniteSmoothPartition,
		MetricConvexCombination,
		MetricDef,
	},
	Build: family.Card(Statement{
		Binders: "∀M:smooth_manifold_on(A).",
		Conclusion: "∃g:(prod(set(A), A → num → real) → (num → real) → num → num → real). " +
			"    riemannian_metric_on(M, g)",
	},
		"Weight the coordinate Euclidean metrics by a partition of unity subordinate to the atlas: "+
			"LocallyFiniteSmoothPartition on the chart domains gives a weight for each domain, locally "+
			"finitely many nonzero, and a chart of M.atlas is chosen on each. In a compatible chart c "+
			"the matrix is the weighted sum of the Gram matrices of the transitions from c to the chosen "+
			"charts: near each point a finite sum of smooth, symmetric, compatible terms (MetricDef), "+
			"positive definite because the weights are nonnegative and one of them is positive there, "+
			"the two-term case being MetricConvexCombination. Every frame and connection law applies to "+
			"an arbitrary supplied metric; only this existence argument reads the partition."),
	Reading: "No compactness is asked. Positive definiteness at a point comes from one weight " +
		"being positive there and the transition Jacobian being invertible, which compatible_chart's " +
		"smoothness both ways gives. On the empty manifold any family is a metric, and for M.dim = 0 " +
		"the positivity clause is vacuous, the zero vector being the only vector of dimension 0.",
})}

var MetricAtlasInvariant = metricAtlasInvariantThm{family.Add(registry.ProofEntry{
	Name: "MetricAtlasInvariant",
	Key:  "prop_45fb549b2245a315",
	Deps: []registry.EntryLike{MetricDef},
	Reading: "Equality of compatible-chart predicates alone does not assert that the " +
		"second atlas covers the manifold. Both smooth manifold hypotheses are retained.",
	Build: family.Card(Statement{
		Binders: "∀M:smooth_manifold_on(A). " +
			"∀g:(prod(set(A), A → num → real) → (num → real) → num → num → real). " +
			"∀ℬ:set(prod(set(A), A → num → real)).",
		Hypotheses: []string{
			"smooth_manifold_on(mk_manifold(M.dim, M.topology, ℬ))",
			"∀c:prod(set(A), A → num → real). " +
				"    compatible_chart(M, c) ⇔ compatible_chart(mk_manifold(M.dim, M.topology, ℬ), c)",
		},
		Conclusion: "riemannian_metric_on(M, g) ⇔ " +
			"riemannian_metric_on(mk_manifold(M.dim, M.topology, ℬ), g)",
	},
		"The two atlases test the same normalized chart family, coordinate smoothness, "+
			"positivity and Jacobian congruence equations. Both underlying manifold "+
			"hypotheses are supplied, so unfolding the metric predicate gives the equivalence."),
})}
