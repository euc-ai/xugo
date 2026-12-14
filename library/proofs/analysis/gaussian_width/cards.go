package gaussian_width

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/measure/product_coordinates"
	"github.com/euc-ai/xugo/library/proofs/measure/product_measure"
	"github.com/euc-ai/xugo/library/proofs/probability/normal_distribution"
	"github.com/euc-ai/xugo/library/proofs/probability/normal_moments"
	"github.com/euc-ai/xugo/library/proofs/real/lebesgue_riemann"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_mean_width"
	"github.com/euc-ai/xugo/library/registry"
)

var GaussianPlane = gaussianPlaneThm{family.Add(registry.ProofEntry{
	Name: "GaussianPlane",
	Key:  "prop_9be8db24526ed4b0",
	Reading: "For a standard planar Gaussian g and nonempty finite S, W(S) = √(2π) E h_S(g). The " +
		"Gaussian is orthogonally invariant and the second moment of a projection equals its rank.",
	Deps: []registry.EntryLike{
		tensor_mean_width.PlaneWidth,
		product_coordinates.LinearChange,
		product_coordinates.PlanePolar,
		normal_distribution.NormalDistributionProbability,
		product_measure.ProductIntegral,
		normal_moments.NormalDistributionMoments,
		lebesgue_riemann.GaussianIntegral,
	},
	Build: family.Card(Statement{
		Binders: "∀S:set(num → real).",
		Hypotheses: []string{
			"finite(S)",
			"S ≠ ∅",
			"S ⊆ {x:num → real | vec⟨2⟩(real_of_num(0), x)}",
		},
		Conclusion: "plane_width(S) = " +
			"real_sqrt(&2 * π) * " +
			"measure_integral({x:num → real | vec⟨2⟩(real_of_num(0), x)}, " +
			"    borel_sets(euclidean_topology(2)), " +
			"    product_lebesgue(2), " +
			"    λx:(num → real). plane_support(S, x) * exp(-‖x‖_2 ^ 2 / &2) / (&2 * π)) ∧ " +
			"(∀v:(num → real). " +
			"    vec⟨2⟩(real_of_num(0), v) ⇒ " +
			"    measure_integral({x:num → real | vec⟨2⟩(real_of_num(0), x)}, " +
			"        borel_sets(euclidean_topology(2)), " +
			"        product_lebesgue(2), " +
			"        λx:(num → real). " +
			"            dot⟨2⟩(real_add, real_mul, v, x) ^ 2 * exp(-‖x‖_2 ^ 2 / &2) / (&2 * π)) = " +
			"    ‖v‖_2 ^ 2)",
	},
		"P12 · §4 · Schanuel/TensorHeight/Plane. Use polar integration and "+
			"change of variables to get a uniform angle and E‖g‖ = √(π/2). The "+
			"covariance identity gives the trace formula for projections."),
})}
