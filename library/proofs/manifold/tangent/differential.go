// The coordinate formula removes the source-chart choice from every
// use of the differential and gives its fiberwise linear chain rule.

package tangent

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/manifold/smooth_manifold"
	"github.com/euc-ai/xugo/library/proofs/vector/matrix"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_smooth"
	"github.com/euc-ai/xugo/library/registry"
)

var DifferentialCoordinate = differentialCoordinateThm{family.Add(registry.ProofEntry{
	Name: "DifferentialCoordinate",
	Key:  "prop_7365372636291886",
	Reading: "The target chart only needs to contain f(x), not the image of the " +
		"whole source chart. The coordinate map is smooth on its open chart-preimage " +
		"domain, which is a neighbourhood of the source coordinate of x.",
	Deps: []registry.EntryLike{
		DifferentialDef,
		TangentVectorDef,
		smooth_manifold.SmoothMapCompatibleCharts,
		smooth_manifold.CompatibleTransition,
		vec_smooth.JacobianChain,
		vec_smooth.PartialDerivativeLocal,
		matrix.MatrixActAssoc,
	},
	Build: family.Card(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀N:manifold_ops(B). " +
			"∀f:(A → B). " +
			"∀x:A. " +
			"∀v:(prod(set(A), A → num → real) → num → real). " +
			"∀c:prod(set(A), A → num → real). " +
			"∀d:prod(set(B), B → num → real).",
		Hypotheses: []string{
			"smooth_manifold_map(M, N, f)",
			"tangent_vector_on(M, x, v)",
			"«active»(M, x, c)",
			"compatible_chart(N, d)",
			"f(x) ∈ fst(d)",
		},
		Conclusion: "manifold_differential(M, N, f, x, v, d) = " +
			"matrix_act⟨M.dim⟩(vec_jacobian_matrix⟨M.dim, N.dim⟩(«coordinate map»(c, d, f), snd(c)(x)), v(c))",
	},
		"The chosen source chart and c both contain x. On an open neighbourhood their coordinate "+
			"expressions differ by the source transition; JacobianChain and the tangent "+
			"compatibility equation cancel that change of coordinates. Local derivative agreement "+
			"handles the restricted chosen inverses, giving the formula in every active source chart."),
})}

var DifferentialTangent = differentialTangentThm{family.Add(registry.ProofEntry{
	Name: "DifferentialTangent",
	Key:  "prop_db49585213ba4ff2",
	Deps: []registry.EntryLike{
		DifferentialDef,
		DifferentialCoordinate,
		smooth_manifold.SmoothMapCompatibleCharts,
		vec_smooth.JacobianChain,
		vec_smooth.PartialDerivativeLocal,
		matrix.MatrixActAssoc,
		matrix.MatrixActVec,
	},
	Build: family.Card(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀N:manifold_ops(B). " +
			"∀f:(A → B). " +
			"∀x:A. " +
			"∀v:(prod(set(A), A → num → real) → num → real).",
		Hypotheses: []string{
			"smooth_manifold_map(M, N, f)",
			"tangent_vector_on(M, x, v)",
		},
		Conclusion: "tangent_vector_on(N, f(x), manifold_differential(M, N, f, x, v))",
	},
		"The map sends the base point into the target carrier, and its Jacobian sends "+
			"padded M.dim-vectors to padded N.dim-vectors. Comparing two active target "+
			"charts in DifferentialCoordinate and applying the chain rule gives the "+
			"target transition equation. Inactive target components vanish by definition."),
})}

var DifferentialLinear = differentialLinearThm{family.Add(registry.ProofEntry{
	Name: "DifferentialLinear",
	Key:  "prop_30ae4116d9fe42fe",
	Reading: "The carrier-point hypothesis makes both fiber carriers " +
		"modules. The source-chart choice depends on the base point and " +
		"source atlas alone, so addition and scaling use the same Jacobian.",
	Deps: []registry.EntryLike{
		DifferentialTangent,
		DifferentialDef,
		TangentModule,
		TangentModuleDef,
		matrix.MatrixActLinear,
	},
	Build: family.Card(Statement{
		Binders:    "∀M:manifold_ops(A). ∀N:manifold_ops(B). ∀f:(A → B). ∀x:A.",
		Hypotheses: []string{"smooth_manifold_map(M, N, f)", "x ∈ ⋃M.topology"},
		Conclusion: "module_homomorphism(real_ring, " +
			"    tangent_module(M, x), " +
			"    tangent_module(N, f(x)), " +
			"    manifold_differential(M, N, f, x))",
	},
		"DifferentialTangent supplies preservation of the fiber carriers. The source-chart "+
			"choice depends on x and the atlas, not on the tangent vector, so each active target "+
			"component is a fixed linear Jacobian action after evaluation; inactive components "+
			"are zero. The pointwise module operations therefore commute with the differential."),
})}

var DifferentialIdentity = differentialIdentityThm{family.Add(registry.ProofEntry{
	Name: "DifferentialIdentity",
	Key:  "prop_cd0706ba9b959dcf",
	Deps: []registry.EntryLike{
		DifferentialCoordinate,
		DifferentialTangent,
		TangentChartReconstruct,
		smooth_manifold.SmoothMapIdentity,
		vec_smooth.LinearSmoothMap,
		vec_smooth.PartialDerivativeLocal,
	},
	Build: family.Card(Statement{
		Binders:    "∀M:manifold_ops(A). ∀x:A. ∀v:(prod(set(A), A → num → real) → num → real).",
		Hypotheses: []string{"tangent_vector_on(M, x, v)"},
		Conclusion: "manifold_differential(M, M, identity_map, x, v) = v",
	},
		"Use the same active chart on both sides of the identity map. Its coordinate "+
			"expression agrees locally with the Euclidean identity, whose Jacobian fixes "+
			"the chart component. Both sides are tangent vectors, so reconstruction from "+
			"that component gives equality of the full normalized families."),
})}

var DifferentialCompose = differentialComposeThm{family.Add(registry.ProofEntry{
	Name: "DifferentialCompose",
	Key:  "prop_3c9ec177bf3cc9a6",
	Deps: []registry.EntryLike{
		DifferentialCoordinate,
		DifferentialTangent,
		TangentChartReconstruct,
		smooth_manifold.SmoothMapCompose,
		vec_smooth.JacobianChain,
		vec_smooth.PartialDerivativeLocal,
		matrix.MatrixActAssoc,
	},
	Build: family.Card(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀N:manifold_ops(B). " +
			"∀P:manifold_ops(C). " +
			"∀f:(A → B). " +
			"∀g:(B → C). " +
			"∀x:A. " +
			"∀v:(prod(set(A), A → num → real) → num → real).",
		Hypotheses: []string{
			"smooth_manifold_map(M, N, f)",
			"smooth_manifold_map(N, P, g)",
			"tangent_vector_on(M, x, v)",
		},
		Conclusion: "manifold_differential(M, P, g ∘ f, x, v) = " +
			"manifold_differential(N, P, g, f(x), manifold_differential(M, N, f, x, v))",
	},
		"Choose charts at x, f(x) and g(f(x)), restricting to the common open "+
			"chart-preimage neighbourhoods. DifferentialCoordinate expresses both sides "+
			"there, and the Euclidean Jacobian chain rule followed by MatrixActAssoc "+
			"identifies their final-chart components. DifferentialTangent and "+
			"TangentChartReconstruct give equality as normalized target tangent vectors."),
})}
