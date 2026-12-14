// Evaluation in one active chart identifies the tangent fiber with R^n.
// Compatible data on the original atlas extend to the normalized family.

package tangent

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/function_module"
	"github.com/euc-ai/xugo/library/proofs/manifold/smooth_manifold"
	"github.com/euc-ai/xugo/library/proofs/vector/matrix"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_smooth"
	"github.com/euc-ai/xugo/library/registry"
)

var TangentModule = tangentModuleThm{family.Add(registry.ProofEntry{
	Name: "TangentModule",
	Key:  "prop_f2811798dc1b94fb",
	Reading: "The hypothesis x∈⋃M.topology is necessary: at a point outside " +
		"the carrier the defined fiber is empty and cannot be a module. Inside " +
		"the carrier its zero is the same component function at every base point.",
	Deps: []registry.EntryLike{
		TangentModuleDef,
		TangentVectorDef,
		function_module.FunctionModuleDef,
		matrix.MatrixActLinear,
	},
	Build: family.Card(Statement{
		Binders:    "∀M:smooth_manifold_on(A). ∀x:A.",
		Hypotheses: []string{"x ∈ ⋃M.topology"},
		Conclusion: "module_on(real_ring, tangent_module(M, x))",
	},
		"Padded vectors form the inner function module, and chart families form its "+
			"function module. Each transition Jacobian acts linearly, so pointwise addition "+
			"and real scaling preserve the compatibility equations and the zero components "+
			"on inactive charts. The normalized tangent carrier is therefore a submodule."),
})}

var TangentFromChart = tangentFromChartThm{family.Add(registry.ProofEntry{
	Name: "TangentFromChart",
	Key:  "prop_d3538eef291939cf",
	Reading: "The padded-vector hypothesis is necessary for the source component " +
		"to equal u: the Jacobian action cannot preserve an arbitrary nonzero tail.",
	Deps: []registry.EntryLike{
		TangentFromChartDef,
		TangentVectorDef,
		smooth_manifold.CompatibleTransition,
		vec_smooth.JacobianChain,
		vec_smooth.PartialDerivativeLocal,
		vec_smooth.LinearSmoothMap,
		matrix.MatrixActAssoc,
		matrix.MatrixActVec,
	},
	Build: family.Card(Statement{
		Binders:    "∀M:smooth_manifold_on(A). ∀c:prod(set(A), A → num → real). ∀x:A. ∀u:(num → real).",
		Hypotheses: []string{"«active»(M, x, c)", "vec⟨M.dim⟩(u)"},
		Conclusion: "tangent_vector_on(M, x, tangent_from_chart(M, c, x, u)) ∧ " +
			"tangent_from_chart(M, c, x, u, c) = u",
	},
		"The transition cocycle holds on open triple overlaps; JacobianChain and local agreement "+
			"turn it into the linear compatibility equation for the propagated components. The "+
			"self-transition agrees with the identity near the base coordinate, so its Jacobian acts "+
			"as the identity on padded M.dim-vectors. All inactive components vanish by definition."),
})}

var TangentChartReconstruct = tangentChartReconstructThm{family.Add(registry.ProofEntry{
	Name: "TangentChartReconstruct",
	Key:  "prop_b2551b9a8efb4b10",
	Deps: []registry.EntryLike{TangentVectorDef, TangentFromChartDef},
	Build: family.Card(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀c:prod(set(A), A → num → real). " +
			"∀x:A. " +
			"∀v:(prod(set(A), A → num → real) → num → real).",
		Hypotheses: []string{"tangent_vector_on(M, x, v)", "«active»(M, x, c)"},
		Conclusion: "tangent_from_chart(M, c, x, v(c)) = v",
	},
		"At every active output chart the equality is the tangent compatibility "+
			"equation with source c. At every inactive chart both component families "+
			"are zero. Function extensionality gives equality on all chart indices."),
})}

var TangentChartIsomorphism = tangentChartIsomorphismThm{family.Add(registry.ProofEntry{
	Name: "TangentChartIsomorphism",
	Key:  "prop_82e65ebc8d7567eb",
	Deps: []registry.EntryLike{
		TangentModule,
		TangentFromChart,
		TangentChartReconstruct,
		TangentModuleDef,
	},
	Build: family.Card(Statement{
		Binders:    "∀M:smooth_manifold_on(A). ∀c:prod(set(A), A → num → real). ∀x:A.",
		Hypotheses: []string{"«active»(M, x, c)"},
		Conclusion: "module_isomorphism(real_ring, " +
			"    tangent_module(M, x), " +
			"    «Euclidean module»(M.dim), " +
			"    λv:(prod(set(A), A → num → real) → num → real). v(c))",
	},
		"Evaluation respects the pointwise module operations. TangentFromChart supplies a preimage "+
			"of every padded M.dim-vector, and TangentChartReconstruct makes evaluation injective on "+
			"the tangent carrier. These give the module isomorphism, including dimension zero."),
})}

var TangentAtlasExtension = tangentAtlasExtensionThm{family.Add(registry.ProofEntry{
	Name: "TangentAtlasExtension",
	Key:  "prop_d476cfeb1e1ddeb8",
	Reading: "Only components on original charts containing x are prescribed. " +
		"Values of h on other charts are arbitrary and need not be zero; the unique " +
		"extended tangent vector itself is normalized on every inactive chart.",
	Deps: []registry.EntryLike{
		TangentFromChart,
		TangentChartReconstruct,
		smooth_manifold.AtlasMemberCompatible,
		smooth_manifold.AtlasDef,
	},
	Build: family.Card(Statement{
		Binders: "∀M:smooth_manifold_on(A). ∀x:A. ∀h:(prod(set(A), A → num → real) → num → real).",
		Hypotheses: []string{
			"x ∈ ⋃M.topology",
			"∀c:prod(set(A), A → num → real). c ∈ M.atlas ∧ x ∈ fst(c) ⇒ vec⟨M.dim⟩(h(c))",
			"∀c d:prod(set(A), A → num → real). " +
				"    c ∈ M.atlas ∧ d ∈ M.atlas ∧ x ∈ fst(c) ∧ x ∈ fst(d) ⇒ " +
				"    h(d) = " +
				"    matrix_act⟨M.dim⟩(vec_jacobian_matrix⟨M.dim, M.dim⟩(«transition»(c, d), snd(c)(x)), h(c))",
		},
		Conclusion: "∃v:(prod(set(A), A → num → real) → num → real). " +
			"    tangent_vector_on(M, x, v) ∧ " +
			"    (∀c:prod(set(A), A → num → real). c ∈ M.atlas ∧ x ∈ fst(c) ⇒ v(c) = h(c)) ∧ " +
			"    (∀w:(prod(set(A), A → num → real) → num → real). " +
			"        tangent_vector_on(M, x, w) ∧ " +
			"        (∀c:prod(set(A), A → num → real). c ∈ M.atlas ∧ x ∈ fst(c) ⇒ w(c) = h(c)) ⇒ " +
			"        w = v)",
	},
		"Choose one original chart containing x and propagate h's component there by "+
			"TangentFromChart. The supplied transition equations recover every other prescribed "+
			"component. Any other tangent vector with the same prescribed components agrees at "+
			"the chosen chart and hence agrees everywhere by TangentChartReconstruct."),
})}
