package smooth_average

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/measure/integral_convergence"
	"github.com/euc-ai/xugo/library/proofs/measure/product_coordinates"
	"github.com/euc-ai/xugo/library/proofs/measure/product_measure"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_smooth"
	"github.com/euc-ai/xugo/library/registry"
)

var SmoothAverage = smoothAverageThm{family.Add(registry.ProofEntry{
	Name: "SmoothAverage",
	Key:  "prop_8ddafbac0f1ad728",
	Reading: "An open box admits a smooth compactly supported probability kernel. " +
		"Convolution makes locally Lipschitz functions continuously differentiable, " +
		"with derivatives obtained by averaging translated difference quotients.",
	Deps: []registry.EntryLike{
		product_coordinates.LinearChange,
		vec_smooth.BumpFunction,
		product_measure.ProductIntegral,
		integral_convergence.DominatedConvergence,
	},
	Build: family.Card(Statement{
		Binders: "∀n:num. ∀U:set(num → real). ∀f:((num → real) → real).",
		Hypotheses: []string{
			"U ∈ euclidean_topology(n)",
			"U ≠ ∅",
			"∀a:(num → real). " +
				"    vec⟨n⟩(real_of_num(0), a) ⇒ " +
				"    ∃r L:real. " +
				"        &0 < r ∧ " +
				"        (∀x y:(num → real). " +
				"            vec⟨n⟩(real_of_num(0), x) ∧ " +
				"            vec⟨n⟩(real_of_num(0), y) ∧ " +
				"            dist⟨n⟩(x, a) < r ∧ " +
				"            dist⟨n⟩(y, a) < r ⇒ " +
				"            |f(x) - f(y)| ≤ L * dist⟨n⟩(x, y))",
		},
		Conclusion: "∃g:((num → real) → real). " +
			"    vec_compactly_supported_in⟨n⟩(U, g) ∧ " +
			"    (∀k:num. " +
			"        vec_continuously_differentiable_on⟨n⟩({x:num → real | vec⟨n⟩(real_of_num(0), x)}, " +
			"            k, " +
			"            g)) ∧ " +
			"    (∀x:(num → real). &0 ≤ g(x)) ∧ " +
			"    measure_integral({x:num → real | vec⟨n⟩(real_of_num(0), x)}, " +
			"        borel_sets(euclidean_topology(n)), " +
			"        product_lebesgue(n), " +
			"        λx:(num → real). g(x)) = " +
			"    &1 ∧ " +
			"    vec_continuously_differentiable_on⟨n⟩({x:num → real | vec⟨n⟩(real_of_num(0), x)}, " +
			"        1, " +
			"        λa:(num → real). " +
			"            measure_integral({x:num → real | vec⟨n⟩(real_of_num(0), x)}, " +
			"                borel_sets(euclidean_topology(n)), " +
			"                product_lebesgue(n), " +
			"                λx:(num → real). g(x) * f(vec_add(real_add, x, a))))",
	},
		"P10 · §11 · Activation/Gain/Variation. Normalize a nonnegative kernel supported in an inner box "+
			"using product measure. Apply P19 to transfer the difference quotient to the kernel. Bound the "+
			"function and the kernel derivatives on a common compact set and apply dominated convergence."),
})}
