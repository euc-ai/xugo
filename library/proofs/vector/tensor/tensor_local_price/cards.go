package tensor_local_price

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/real/real_convex"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/placed_networks"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_mean_width"
	"github.com/euc-ai/xugo/library/registry"
)

var LocalJointMotion = localJointMotionThm{family.Add(registry.ProofEntry{
	Name: "LocalJointMotion",
	Key:  "prop_64a5d5e0730ce023",
	Reading: "A finite-place functional satisfying the local scalar, product, " +
		"direct-sum and integral monotonicity laws is jointly convex under motion.",
	Deps: []registry.EntryLike{
		IntegralRestriction,
		placed_networks.ExteriorTermTwoWires,
		placed_networks.ExteriorLevelWires,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(complex). " +
			"∀P:set(complex). " +
			"∀t:real. " +
			"∀p:(site_tensor(complex, num → real) → real). " +
			"∀I:set(num). " +
			"∀X:site_tensor(complex, num). " +
			"∀x y:(num → num → real). " +
			"∀a:real.",
		Hypotheses: []string{
			"nf_host(K)",
			"nf_prime(K, P)",
			"&0 < t",
			"local_price(K, P, t, p)",
			"site_tensor_on(field_ring(K), I, X)",
			"site_nonzero(complex_ring, X)",
			"&0 ≤ a",
			"a ≤ &1",
			"∀i:num. i ∈ I ⇒ vec⟨2⟩(real_of_num(0), x(i)) ∧ vec⟨2⟩(real_of_num(0), y(i))",
		},
		Conclusion: "p(site_group(complex_ring, X, λi:num. λj:num. (&1 - a) * x(i, j) + a * y(i, j))) ≤ " +
			"(&1 - a) * p(site_group(complex_ring, X, x)) + a * p(site_group(complex_ring, X, y))",
	},
		"Exhibit integral matrices for exterior products, contractions, wires and "+
			"permutations, then couple the midpoints. Work directly with the local "+
			"axioms. When one summand vanishes retain only the other exterior "+
			"contribution. Omit all zero terms and fold only when the result is nonzero."),
})}

var ResidueSlope = residueSlopeThm{family.Add(registry.ProofEntry{
	Name: "ResidueSlope",
	Key:  "prop_b2d661355b701ed2",
	Reading: "A local price with the integral, scalar, product, origin, folding, " +
		"motion and exact width-dependent direct-sum laws induces a residue-field " +
		"price Jᵥ with Jᵥ(T̄) ≤ Pᵥ(T) for every integral lift of a nonzero reduction.",
	Deps: []registry.EntryLike{
		IntegralRestriction,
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
