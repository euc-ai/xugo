package tensor_adelic

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/number_field_places"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/relative_primes"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/topology/compact"
	"github.com/euc-ai/xugo/library/proofs/topology/product_topology"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_envelope"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_height"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_local_price"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_spectrum/spectral_comparison"
	"github.com/euc-ai/xugo/library/registry"
)

var Descent = descentThm{family.Add(registry.ProofEntry{
	Name: "Descent",
	Key:  "prop_d3a7648de0302393",
	Reading: "Comparison descends from a finite extension, and the " +
		"local weights above each place sum to its base-field weight.",
	Deps: []registry.EntryLike{
		relative_primes.ProductFormula,
	},
	Build: family.Card(Statement{
		Binders: "∀K L:field_ops(complex). ∀H:(site_tensor(complex, num → real) → real).",
		Hypotheses: []string{
			"nf_extension(K, L)",
			"tensor_comparison_at(L, H)",
		},
		Conclusion: "tensor_comparison_at(K, H) ∧ " +
			"(∀P:set(complex). nf_prime(K, P) ⇒ real_sum(nf_fibre(K, L, P), nf_weight(L)) = nf_weight(K, P))",
	},
		"Include every place above the chosen finite set. In each fibre choose a sample scoring at "+
			"least the weighted average for the current test. Integral matrices remain integral after "+
			"extension, weights add in towers and complexifying a real embedding preserves norms."),
})}

var CompactTestProjection = compactTestProjectionThm{family.Add(registry.ProofEntry{
	Name: "CompactTestProjection",
	Key:  "prop_4de95906396eac62",
	Reading: "For a fixed test (K,T,S,λ), projecting the closed relation " +
		"of local witnesses onto the common price space gives a closed subset.",
	Deps: []registry.EntryLike{
		tensor_local_price.LocalJointMotion,
		compact.CompactFip,
		product_topology.Tychonoff,
		product_topology.ProjectionClosedMap,
		indexed_functions.IndexedFunctionsDef,
		product_topology.IndexedProductTopologyDef,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(complex). " +
			"∀S:set(num → real). " +
			"∀T:site_tensor(complex, num → real). " +
			"∀V:set(set(complex)). " +
			"∀t:real.",
		Hypotheses: []string{
			"nf_host(K)",
			"S ⊆ vec_plane",
			"S ≠ ∅",
			"site_tensor_on(field_ring(K), S, T)",
			"site_nonzero(field_ring(K), T)",
			"site_tensor_on(nf_integers(K), S, T)",
			"finite(V) ∧ (∀P:set(complex). P ∈ V ⇒ nf_prime(K, P))",
			"&0 < t",
		},
		Conclusion: "compact_in(tensor_price_topology, tensor_price_box) ∧ " +
			"closed_in(tensor_price_topology, " +
			"    {H:site_tensor(complex, num → real) → real | " +
			"        H ∈ tensor_price_box ∧ " +
			"        (∃p:(set(complex) → site_tensor(complex, num → real) → real). " +
			"            tensor_sample(K, S, T, H, V, t, p))})",
	},
		"Bound each nonzero coordinate in a compact interval by extracting a maximum "+
			"coefficient and decomposing by diagonal rank. Impose the guarded equalities and weak "+
			"inequalities coordinatewise. The product of local samples is compact, so projection "+
			"onto the first factor is closed. Fix all inactive coordinates in both products."),
})}

var AdelicComparison = adelicComparisonThm{family.Add(registry.ProofEntry{
	Name: "AdelicComparison",
	Key:  "prop_f1b951d538b392e8",
	Reading: "One geometric price on the algebraic numbers works for every number field K, " +
		"nonzero integral tensor T, finite set of finite places S and λ > 0. Each test admits " +
		"explicit local samples satisfying the global cost bounds and the finite product inequality.",
	Deps: []registry.EntryLike{
		Descent,
		tensor_local_price.LocalJointMotion,
		number_field_places.FieldHost,
		CompactTestProjection,
		tensor_height.HeightComparison,
		tensor_envelope.LocalSelection,
		compact.CompactFip,
		product_topology.Tychonoff,
	},
	Build: family.Card("∃H:(site_tensor(complex, num → real) → real). adelic_comparison(H)",
		"Project each fixed test by CompactTestProjection. For a finite collection place "+
			"the fields and algebraic matrices in one compositum containing i. Choose one price "+
			"there by HeightComparison and use LocalSelection for each test with that same "+
			"price. Descend by Descent, keeping all places above each base place. Intersect the "+
			"closed projections with the geometric price conditions by compactness. Select "+
			"witnesses separately for each test and fix values outside the active domains."),
})}

var ResiduePrice = residuePriceThm{family.Add(registry.ProofEntry{
	Name: "ResiduePrice",
	Key:  "prop_1930a9f971f02204",
	Reading: "For the price and local samples of AdelicComparison a nonzero locally integral " +
		"tensor T satisfies Pᵥ(T) ≤ H★(T). A nonzero reduction also satisfies Jᵥ(T̄) ≤ Pᵥ(T).",
	Deps: []registry.EntryLike{
		tensor_local_price.ResidueSlope,
		AdelicComparison,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(complex). " +
			"∀S:set(num → real). " +
			"∀T:site_tensor(complex, num → real). " +
			"∀H:(site_tensor(complex, num → real) → real). " +
			"∀V:set(set(complex)). " +
			"∀t:real. " +
			"∀p:(set(complex) → site_tensor(complex, num → real) → real). " +
			"∀P:set(complex).",
		Hypotheses: []string{
			"nf_host(K)",
			"S ⊆ vec_plane",
			"S ≠ ∅",
			"site_tensor_on(field_ring(K), S, T)",
			"site_nonzero(field_ring(K), T)",
			"site_tensor_on(nf_integers(K), S, T)",
			"finite(V) ∧ (∀P:set(complex). P ∈ V ⇒ nf_prime(K, P))",
			"&0 < t",
			"adelic_comparison(H)",
			"tensor_sample(K, S, T, H, V, t, p)",
			"P ∈ V",
		},
		Conclusion: "∃J:(site_tensor(set(complex), num → real) → real). " +
			"    local_slope(K, P, p(P), J) ∧ " +
			"    (∀I:set(num → real). ∀X:site_tensor(complex, num → real). " +
			"        I ⊆ vec_plane ∧ " +
			"        I ≠ ∅ ∧ " +
			"        site_tensor_on(tensor_valuation_ring(K, P), I, X) ∧ " +
			"        site_nonzero(complex_ring, X) ⇒ " +
			"        p(P, X) ≤ H(X))",
	},
		"Construct Jᵥ by ResidueSlope. The upper estimate follows from Fᵥ(T) ≤ "+
			"1. To fix a single residue price, choose the sample using the integral "+
			"unit tensor and transport it along the residue-field isomorphism."),
})}

var HomogeneousAdelicComparison = homogeneousAdelicComparisonThm{family.Add(registry.ProofEntry{
	Name: "HomogeneousAdelicComparison",
	Key:  "prop_3f1009aefd904bf5",
	Reading: "The adelic comparison holds for a geometric price that is homogeneous of degree " +
		"one: dilating every site of a tensor by r > 0 multiplies its price by r. The price satisfies " +
		"the comparison of AdelicComparison as stated there, so it can stand wherever that price does.",
	Deps: []registry.EntryLike{
		AdelicComparison,
		CompactTestProjection,
		tensor_local_price.LocalJointMotion,
		relative_primes.ProductFormula,
		spectral_comparison.NormalizedSpectrumCompact,
	},
	Build: family.Card(
		"∃H:(site_tensor(complex, num → real) → real). adelic_comparison(H) ∧ tensor_price_homogeneous(H)",
		"Take a price H of AdelicComparison and let f(r) be its value at a nonzero tensor with "+
			"every site dilated by r. H is a tensor functional of the trivial valuation, so its "+
			"motion along x ↦ r·x makes f convex with f(0) = 0, so f(r)/r increases to a finite "+
			"limit, which is homogeneous. The normalized spectra of H pulled back along the dilations "+
			"have a cluster point by NormalizedSpectrumCompact whose coordinates are those limits, so "+
			"the limit is a geometric price. A sample of H at the slope r·t at the dilated test, "+
			"dilated back and divided by r, is a sample at the slope t of H dilated by r and divided "+
			"by r, at the test itself, and CompactTestProjection carries the comparison to the limit."),
})}
