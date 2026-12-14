package tensor_height

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_lattice"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/finite_spectral_geometry"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_arch_height"
	"github.com/euc-ai/xugo/library/registry"
)

var PatchAndScale = patchAndScaleThm{family.Add(registry.ProofEntry{
	Name: "PatchAndScale",
	Key:  "prop_180db6e5b470f0ba",
	Reading: "A linear combination of cheap perturbations attains the prescribed accuracies " +
		"simultaneously at finitely many finite places. Sufficient average slack gives a scalar " +
		"making the error integral and shrinking the original tensor at every infinite place.",
	Deps: []registry.EntryLike{
		number_field_places.ProductFormula,
		number_field_lattice.ConvexBody,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(complex). " +
			"∀S:set(num → real). " +
			"∀T:site_tensor(complex, num → real). " +
			"∀H:(site_tensor(complex, num → real) → real). " +
			"∀V:set(set(complex)). " +
			"∀a:(set(complex) → real). " +
			"∀d:real.",
		Hypotheses: []string{
			"nf_host(K)",
			"S ⊆ {x:num → real | vec⟨2⟩(real_of_num(0), x)}",
			"S ≠ ∅",
			"site_tensor_on(field_ring(K), S, T)",
			"site_nonzero(field_ring(K), T)",
			"complex_i ∈ K.carrier",
			"site_tensor_on(nf_integers(K), S, T)",
			"geom_price(field_ring(K), H)",
			"finite(V) ∧ (∀P:set(complex). P ∈ V ⇒ nf_prime(K, P))",
			"&0 < d",
			"tensor_affordable(K, S, T, H, V, a, d)",
			"real_sum(V, λP:set(complex). nf_weight(K, P) * a(P)) + tensor_arch_cost(K, S, T) < &0",
		},
		Conclusion: "∃n:num. ∃c:complex. ∃Z Y:site_tensor(complex, num → real). " +
			"    0 < n ∧ " +
			"    c ∈ K.carrier ∧ " +
			"    c ≠ complex_of_real(real_of_num(0)) ∧ " +
			"    tensor_split(K, S, modular_scale(c, modular_power(T, n)), Y, Z) ∧ " +
			"    site_tensor_on(nf_integers(K), S, Y) ∧ " +
			"    (∀u:(complex → complex). " +
			"        u ∈ nf_embeddings(K) ⇒ |u(c)| * tensor_arch_norm(S, modular_power(T, n), u) < &1) ∧ " +
			"    (site_nonzero(complex_ring, Z) ⇒ H(Z) < &n * H(T))",
	},
		"A10 · §4 · Price/Height/Arithmetic. Clear denominators, enforce the finite congruences by "+
			"the Chinese remainder theorem and choose a scalar in a Minkowski box. Retain an additive "+
			"cost depending only on the field. The integrality conclusion applies to c(T−Z) as a whole."),
})}

var Amplify = amplifyThm{family.Add(registry.ProofEntry{
	Name: "Amplify",
	Key:  "prop_5781e7cc9167ca6e",
	Reading: "A strictly negative weighted total of finite and archimedean costs with a uniform " +
		"saving at arbitrarily large powers yields decompositions violating the archimedean obstruction.",
	Deps: []registry.EntryLike{
		PatchAndScale,
		finite_spectral_geometry.SoftDirectSum,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(complex). " +
			"∀S:set(num → real). " +
			"∀T:site_tensor(complex, num → real). " +
			"∀H:(site_tensor(complex, num → real) → real). " +
			"∀V:set(set(complex)). " +
			"∀a:(set(complex) → real). " +
			"∀d:real.",
		Hypotheses: []string{
			"nf_host(K)",
			"S ⊆ {x:num → real | vec⟨2⟩(real_of_num(0), x)}",
			"S ≠ ∅",
			"site_tensor_on(field_ring(K), S, T)",
			"site_nonzero(field_ring(K), T)",
			"complex_i ∈ K.carrier",
			"site_tensor_on(nf_integers(K), S, T)",
			"geom_price(field_ring(K), H)",
			"finite(V) ∧ (∀P:set(complex). P ∈ V ⇒ nf_prime(K, P))",
			"&0 < d",
			"tensor_affordable(K, S, T, H, V, a, d)",
			"real_sum(V, λP:set(complex). nf_weight(K, P) * a(P)) + tensor_arch_cost(K, S, T) < &0",
		},
		Conclusion: "∃Y:site_tensor(complex, num → real). " +
			"    site_tensor_on(nf_integers(K), S, Y) ∧ " +
			"    site_nonzero(complex_ring, Y) ∧ " +
			"    tensor_arch_counterexample(K, S, Y, H)",
	},
		"A11 · §4 · Price/Height/Amp. Fix a large common affordable block for the given H. At each "+
			"place amplify the split, grouping terms with at least a small fixed fraction of cheap "+
			"factors. The strict weighted slack absorbs the finite norm loss. In the construction of A10 "+
			"choose congruence representatives of at most exponential archimedean growth. Keep linear "+
			"bounds in the block length for the price saving, the log shrinkage of the scaled original and "+
			"the log norm growth of the cheap part. The first two margins can be made arbitrarily large. "+
			"By G12 the integral difference is nonzero and its price is within a fixed additive error of "+
			"the scaled original. Expand its powers, choosing a frequency cutoff small enough for decay at "+
			"every embedding, then a block length large enough for the savings above the cutoff to cover "+
			"the direct-sum cost and the unit gap. Use one split per power for all embeddings."),
})}

var HeightComparison = heightComparisonThm{family.Add(registry.ProofEntry{
	Name: "HeightComparison",
	Key:  "prop_d3c652f72d54f0c1",
	Reading: "One geometric price over a number field containing i satisfies both the " +
		"algebraic cost bound and the height inequality. Savings of at least nδ with δ > 0 " +
		"and local errors at most exp(naᵥ) at arbitrarily large n imply Σnᵥaᵥ + arch(T) ≥ 0.",
	Deps: []registry.EntryLike{
		tensor_arch_height.ArchOnly,
		Amplify,
		number_field_places.ProductFormula,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(complex).",
		Hypotheses: []string{
			"nf_host(K)",
			"complex_i ∈ K.carrier",
		},
		Conclusion: "∃H:(site_tensor(complex, num → real) → real). " +
			"    blocked_minimal(K, H) ∧ " +
			"    height_comparison(K, H) ∧ " +
			"    (∀S:set(num → real). ∀T:site_tensor(complex, num → real). ∀b:real. " +
			"        S ⊆ {x:num → real | vec⟨2⟩(real_of_num(0), x)} ∧ " +
			"        S ≠ ∅ ∧ " +
			"        site_tensor_on(field_ring(K), S, T) ∧ " +
			"        site_nonzero(field_ring(K), T) ∧ " +
			"        algebraic_tensor_quote(S, T, b) ⇒ " +
			"        H(T) ≤ b * log(real_of_num(2)))",
	},
		"A03 · §4.3 · Price/Height/Close. Take arch(T) to be the weighted "+
			"sum of the logarithms of the Euclidean norms at infinite places. "+
			"Keep the price from A09 and use A11 to exclude a negative total."),
})}
