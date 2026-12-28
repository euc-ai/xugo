package tensor_functional

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/real/real_convex"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_local_price"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_mean_width"
	"github.com/euc-ai/xugo/library/registry"
)

var ResidueSlope = residueSlopeThm{family.Add(registry.ProofEntry{
	Name: "ResidueSlope",
	Key:  "prop_b2d661355b701ed2",
	Reading: "A local price with the integral, scalar, product, origin, folding, " +
		"motion and exact width-dependent direct-sum laws induces a residue-field " +
		"price Jᵥ with Jᵥ(T̄) ≤ Pᵥ(T) for every integral lift of a nonzero reduction.",
	Deps: []registry.EntryLike{
		tensor_local_price.IntegralRestriction,
		LocalJointMotion,
		tensor_mean_width.PlaneWidth,
		real_convex.ConvexChordSlopes,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(complex). " +
			"∀P:set(complex). " +
			"∀t:real. " +
			"∀p:(site_tensor(complex, num → real) → real).",
		Hypotheses: []string{
			"nf_host(K)",
			"nf_prime(K, P)",
			"&0 < t",
			"local_price(K, P, t, p)",
		},
		Conclusion: "∃J:(site_tensor(set(complex), num → real) → real). local_slope(K, P, p, J)",
	},
		"Use convexity from LocalJointMotion and take the right limit of Pₐ/a at P₀ = 0. A nonzero "+
			"difference of lifts has strictly negative origin price, giving folding error o(a). Width scales "+
			"with a, so two copies of the unit give W(S) log 2. Check products, scaling and restrictions."),
})}
