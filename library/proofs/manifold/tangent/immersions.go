// Chartwise immersion is exactly injectivity of every tangent differential.

package tangent

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/manifold/smooth_manifold"
	"github.com/euc-ai/xugo/library/registry"
)

var ImmersionDifferentialIff = immersionDifferentialIffThm{family.Add(registry.ProofEntry{
	Name: "ImmersionDifferentialIff",
	Key:  "prop_3a55622ce1b10cb3",
	Reading: "Injectivity is on the tangent carrier, not on all " +
		"chart-indexed functions. Empty carriers make both derivative criteria " +
		"vacuous, and zero-dimensional tangent carriers are singletons.",
	Deps: []registry.EntryLike{
		smooth_manifold.ImmersionDef,
		TangentChartIsomorphism,
		DifferentialCoordinate,
		DifferentialTangent,
		TangentChartReconstruct,
	},
	Build: family.Card(Statement{
		Binders: "∀M:manifold_ops(A). ∀N:manifold_ops(B). ∀f:(A → B).",
		Hypotheses: []string{
			"smooth_manifold_map(M, N, f)",
		},
		Conclusion: "smooth_manifold_immersion(M, N, f) ⇔ " +
			"(∀x:A. " +
			"    x ∈ ⋃M.topology ⇒ " +
			"    injective_on(tangent_module(M, x).carrier, manifold_differential(M, N, f, x)))",
	},
		"At a source point and its image, TangentChartIsomorphism identifies tangent vectors with "+
			"normalized coordinate vectors. DifferentialCoordinate identifies the conjugated map with "+
			"the coordinate Jacobian, so its injectivity is equivalent in the two descriptions."),
})}
