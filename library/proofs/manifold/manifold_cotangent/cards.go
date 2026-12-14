package manifold_cotangent

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/manifold/riemannian"
	"github.com/euc-ai/xugo/library/proofs/manifold/tangent"
	"github.com/euc-ai/xugo/library/registry"
)

var CoordinateCovector = coordinateCovectorThm{family.Add(registry.ProofEntry{
	Name: "CoordinateCovector",
	Key:  "prop_705df3792fddbdbd",
	Deps: []registry.EntryLike{
		CovectorDef,
		FromChartDef,
		tangent.TangentVectorDef,
		tangent.TangentFromChart,
	},
	Build: family.Card(Statement{
		Binders: "∀M:smooth_manifold_on(A). ∀c:prod(set(A), A → num → real). ∀x:A. ∀u:(num → real).",
		Hypotheses: []string{
			"compatible_chart(M, c) ∧ x ∈ fst(c)",
			"vec⟨M.dim⟩(&0, u)",
		},
		Conclusion: "cotangent_covector(M, x, cotangent_from_chart(M, c, x, u)) ∧ " +
			"cotangent_from_chart(M, c, x, u, c) = u",
	},
		"The component in an active chart d is the transpose of the Jacobian of c∘d⁻¹ at d(x) "+
			"applied to u; no inverse enters. Paired with a tangent vector v it is Σ_j u_j v(c, j), by "+
			"the tangent law from d to c (tangent.TangentVectorDef), so the pairing is the same in every "+
			"chart. The component in c is u because the self-transition's Jacobian acts as the identity "+
			"on padded vectors: tangent.TangentFromChart on the basis vectors gives its entries δ_ji."),
})}

var CoordinateReconstruction = coordinateReconstructionThm{family.Add(registry.ProofEntry{
	Name: "CoordinateReconstruction",
	Key:  "prop_78136810bdef82e8",
	Deps: []registry.EntryLike{CoordinateCovector},
	Build: family.Card(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀c:prod(set(A), A → num → real). " +
			"∀x:A. " +
			"∀ξ:(prod(set(A), A → num → real) → num → real).",
		Hypotheses: []string{
			"cotangent_covector(M, x, ξ)",
			"compatible_chart(M, c) ∧ x ∈ fst(c)",
		},
		Conclusion: "cotangent_from_chart(M, c, x, ξ(c)) = ξ",
	}, "Every chart value is determined by pairing with the coordinate basis tangent vectors."),
})}

var CotangentManifold = cotangentManifoldThm{family.Add(registry.ProofEntry{
	Name: "CotangentManifold",
	Key:  "prop_6906da4f4fd9d85a",
	Deps: []registry.EntryLike{CotangentManifoldDef, CoordinateCovector, CoordinateReconstruction},
	Build: family.Card(Statement{
		Binders: "∀M:smooth_manifold_on(A).",
		Conclusion: "smooth_manifold_on(cotangent_manifold(M)) ∧ " +
			"⋃cotangent_manifold(M).topology = cotangent_bundle(M)",
	},
		"The induced charts have open cylinder images and smooth inverse-transpose "+
			"transitions. A countable base subatlas gives second countability; base "+
			"points or a common fibre chart separate distinct points."),
})}

var ProjectionSmooth = projectionSmoothThm{family.Add(registry.ProofEntry{
	Name: "ProjectionSmooth",
	Key:  "prop_359ed205fb12df2c",
	Deps: []registry.EntryLike{CotangentManifold},
	Build: family.Card(Statement{
		Binders: "∀M:smooth_manifold_on(A).",
		Conclusion: "smooth_manifold_map(cotangent_manifold(M), " +
			"    M, " +
			"    λp:prod(A, prod(set(A), A → num → real) → num → real). fst(p))",
	}, "In induced coordinates the bundle projection is the linear first-block map."),
})}

var MetricIdentification = metricIdentificationThm{family.Add(registry.ProofEntry{
	Name: "MetricIdentification",
	Key:  "prop_fee645cbc0e8ea01",
	Deps: []registry.EntryLike{
		CotangentManifold,
		MetricFlatDef,
		riemannian.MetricDef,
		tangent.TangentManifold,
	},
	Build: family.Card(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀g:(prod(set(A), A → num → real) → (num → real) → num → num → real).",
		Hypotheses: []string{"riemannian_metric_on(M, g)"},
		Conclusion: "smooth_manifold_map(tangent_manifold(M), " +
			"    cotangent_manifold(M), " +
			"    cotangent_metric_flat(M, g)) ∧ " +
			"homeomorphic_map(tangent_manifold(M).topology, " +
			"    cotangent_manifold(M).topology, " +
			"    cotangent_metric_flat(M, g)) ∧ " +
			"kc_proper_map(tangent_manifold(M).topology, " +
			"    cotangent_manifold(M).topology, " +
			"    cotangent_metric_flat(M, g))",
	},
		"Positive definite metric matrices have smooth inverses. They give inverse bundle "+
			"maps and hence a homeomorphism, whose compact inverse images prove properness."),
})}
