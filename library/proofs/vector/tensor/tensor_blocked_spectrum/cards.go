package tensor_blocked_spectrum

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_lattice"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/number_field_places"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/relative_primes"
	"github.com/euc-ai/xugo/library/proofs/sets/representative_host"
	"github.com/euc-ai/xugo/library/proofs/topology/cat_comparison"
	"github.com/euc-ai/xugo/library/proofs/topology/compact"
	"github.com/euc-ai/xugo/library/proofs/topology/product_topology"
	"github.com/euc-ai/xugo/library/proofs/topology/real_valued"
	"github.com/euc-ai/xugo/library/proofs/topology/spectral_separation"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/finite_spectral_geometry"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/placement_convexity"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/price_distance_crossing"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/strassen_preorder"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_mean_width"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_modular_plane"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_rational_modular"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_spectrum/spectral_comparison"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_spectrum/tensor_scalar_extension"
	"github.com/euc-ai/xugo/library/proofs/vector/wire_geometry"
	"github.com/euc-ai/xugo/library/registry"
)

var BlockedComparison = blockedComparisonThm{family.Add(registry.ProofEntry{
	Name: "BlockedComparison",
	Key:  "prop_b21b29d83921fe65",
	Reading: "The seeded blocked preorder over E preserves direct " +
		"sums, site mergers and trivial legs. On rational tensors blocked " +
		"comparison over E implies unblocked rational modular comparison.",
	Deps: []registry.EntryLike{
		tensor_rational_modular.RationalTwoErrors,
		spectral_comparison.SpectralComparison,
		number_field_places.Places,
		relative_primes.ProductFormula,
		number_field_lattice.MinkowskiLattice,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(complex). ∀S:set(B). ∀X Y:site_tensor(complex, B).",
		Hypotheses: []string{
			"nf_host(K)",
			"complex_i ∈ K.carrier",
			"2 ≤ card(S)",
			"site_tensor_on(field_ring(modular_base), S, X)",
			"site_tensor_on(field_ring(modular_base), S, Y)",
			"blocked_preorder(K, S, X, Y)",
		},
		Conclusion: "modular_rational(S, X, Y)",
	},
		"Respect the outer partition in every inner test and choose inner accuracy last to "+
			"absorb the outer denominators. Group direct sums by counts and expand rare "+
			"branches directly. Combine site maps before expanding in an integral basis "+
			"containing one, then project onto its first coordinate. Simultaneous dyadic "+
			"approximation by MinkowskiLattice gives scalar invariance and 1 ≼ T for nonzero T."),
})}

var ExtendModularPoint = extendModularPointThm{family.Add(registry.ProofEntry{
	Name: "ExtendModularPoint",
	Key:  "prop_885d0a2baaa7947e",
	Reading: "Blocked comparison over E is equivalent to the inequalities at all blocked " +
		"modular points. Every rational modular point extends to E, coherently on finite unions.",
	Deps: []registry.EntryLike{
		tensor_modular_plane.RationalModularPlane,
		BlockedComparison,
		strassen_preorder.StrassenPreorder,
		spectral_separation.LogLatticeSeparation,
		strassen_preorder.StrictCopies,
		real_valued.Urysohn,
		compact.CompactFip,
		product_topology.Tychonoff,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(complex). ∀S:set(B). ∀X Y:site_tensor(complex, B).",
		Hypotheses: []string{
			"nf_host(K)",
			"complex_i ∈ K.carrier",
			"2 ≤ card(S)",
			"site_tensor_on(field_ring(K), S, X)",
			"site_tensor_on(field_ring(K), S, Y)",
		},
		Conclusion: "(blocked_preorder(K, S, X, Y) ⇔ " +
			"    ∀p:(site_tensor(complex, B) → real). blocked_point(K, S, p) ⇒ p(X) ≤ p(Y)) ∧ " +
			"(∀p:(site_tensor(complex, B) → real). " +
			"    modular_point(S, p) ⇒ " +
			"    ∃q:(site_tensor(complex, B) → real). " +
			"        blocked_point(K, S, q) ∧ " +
			"        (∀Z:site_tensor(complex, B). " +
			"            site_tensor_on(field_ring(modular_base), S, Z) ⇒ q(Z) = p(Z)))",
	},
		"Use StrassenPreorder for subexponential copies. Regroup seeds, control remainders and "+
			"repeat the arbitrary-precision test to remove the copies. A missing point in the "+
			"restriction image would be separated by two rational tensors using Urysohn and "+
			"LogLatticeSeparation, contradicting descent in BlockedComparison. StrictCopies handles "+
			"strict separation with fixed copies. Weak comparison requires recovering the seeds."),
})}

var ModularMidpoints = modularMidpointsThm{family.Add(registry.ProofEntry{
	Name: "ModularMidpoints",
	Key:  "prop_8fce7430476b47e0",
	Reading: "Every finite sequence of dyadic midpoint requests admits a blocked " +
		"modular extension preserving all old prices, including repeated sites.",
	Deps: []registry.EntryLike{
		BlockedComparison,
		ExtendModularPoint,
		placement_convexity.JointMotion,
		finite_spectral_geometry.SoftDirectSum,
		price_distance_crossing.PriceDistanceCrossing,
		wire_geometry.TightSector,
		finite_spectral_geometry.ZeroDistanceQuotient,
		cat_comparison.CATComparison,
		representative_host.RepresentativeHost,
		compact.CompactFip,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(complex). " +
			"∀S:set(num). " +
			"∀p:(site_tensor(complex, num) → real). " +
			"∀i j a:num.",
		Hypotheses: []string{
			"nf_host(K)",
			"complex_i ∈ K.carrier",
			"i ∈ S",
			"j ∈ S",
			"a ∉ S",
			"finite(S)",
			"2 ≤ card(S)",
			"blocked_point(K, S, p)",
		},
		Conclusion: "∃q:(site_tensor(complex, num) → real). " +
			"    blocked_point(K, S ∪ {a}, q) ∧ " +
			"    (∀X:site_tensor(complex, num). site_tensor_on(field_ring(K), S, X) ⇒ q(X) = p(X)) ∧ " +
			"    &2 * modular_length(q, i, a) = modular_length(p, i, j) ∧ " +
			"    modular_length(q, i, a) = modular_length(q, j, a)",
	},
		"Check that merging zero-distance representatives, pulling back and adding "+
			"trivial legs preserve seeded comparisons under BlockedComparison. Apply "+
			"ZeroDistanceQuotient. Separate by ExtendModularPoint and eliminate a new site by "+
			"contracting along its leg while keeping the outer seeds, error rate and finite "+
			"table. Use TightSector and CATComparison for the square law and dyadic chords."),
})}

var MinimalModularPlane = minimalModularPlaneThm{family.Add(registry.ProofEntry{
	Name: "MinimalModularPlane",
	Key:  "prop_31cae1a2d1648d07",
	Reading: "Every number field E containing i admits a pointwise minimal homogeneous " +
		"modular plane with H_E(T) = W(S) log φ_S(T) on nondegenerate configurations.",
	Deps: []registry.EntryLike{
		ExtendModularPoint,
		placement_convexity.JointMotion,
		tensor_mean_width.FlatLaw,
		compact.CompactFip,
		product_topology.Tychonoff,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(complex).",
		Hypotheses: []string{
			"nf_host(K)",
			"complex_i ∈ K.carrier",
		},
		Conclusion: "∃H:(site_tensor(complex, num → real) → real). " +
			"    blocked_minimal(K, H) ∧ " +
			"    (∀S:set(num → real). " +
			"        S ⊆ vec_plane ∧ finite(S) ∧ 2 ≤ card(S) ⇒ " +
			"        ∃p:(site_tensor(complex, num → real) → real). " +
			"            blocked_point(K, S, p) ∧ " +
			"            (∀T:site_tensor(complex, num → real). " +
			"                site_tensor_on(field_ring(K), S, T) ∧ site_nonzero(field_ring(K), T) ⇒ " +
			"                H(T) = plane_width(S) * log(p(T)))) ∧ " +
			"    (∀I:set(num). ∀X:site_tensor(complex, num). ∀x:(num → num → real). ∀a:real. " +
			"        site_tensor_on(field_ring(K), I, X) ∧ " +
			"        site_nonzero(complex_ring, X) ∧ " +
			"        &0 < a ∧ " +
			"        (∀i:num. i ∈ I ⇒ vec⟨2⟩(real_of_num(0), x(i))) ⇒ " +
			"        H(site_group(complex_ring, X, λi:num. λj:num. a * x(i, j))) = " +
			"        a * H(site_group(complex_ring, X, x)))",
	},
		"Use ExtendModularPoint for existence. Intersect descending chains in the compact space of "+
			"coherent blocked modular prices with Euclidean wire distances. For 0 < t ≤ 1, JointMotion "+
			"from the collapsed placement gives H(t·)/t ≤ H. The rescaled price belongs to the same class, "+
			"so minimality forces equality. Use reciprocal scales above one and handle zero separately."),
})}

var AlgebraicTPUpper = algebraicTPUpperThm{family.Add(registry.ProofEntry{
	Name: "AlgebraicTPUpper",
	Key:  "prop_237a962c0fc75f6a",
	Reading: "For a nonzero tensor over E, a finite algebraic " +
		"tensor-price certificate costing p bits implies H_E(T) ≤ p log 2.",
	Deps: []registry.EntryLike{
		MinimalModularPlane,
		tensor_scalar_extension.ScalarExtension,
		tensor_scalar_extension.Degeneration,
		tensor_mean_width.FlatLaw,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(complex). " +
			"∀S:set(num → real). " +
			"∀T:site_tensor(complex, num → real). " +
			"∀H:(site_tensor(complex, num → real) → real). " +
			"∀b:real.",
		Hypotheses: []string{
			"nf_host(K)",
			"S ⊆ vec_plane",
			"S ≠ ∅",
			"site_tensor_on(field_ring(K), S, T)",
			"site_nonzero(field_ring(K), T)",
			"complex_i ∈ K.carrier",
			"blocked_plane(K, H)",
			"algebraic_tensor_quote(S, T, b)",
		},
		Conclusion: "H(T) ≤ b * log(real_of_num(2))",
	},
		"Check wires, shared labels, local restrictions, finite sums and powers. Put all "+
			"algebraic matrices and degeneration coefficients in one finite extension. Apply "+
			"ScalarExtension for invariance and Degeneration for degeneration. Use the algebraic "+
			"subfield of the complex numbers with its inclusion to keep the coefficient type fixed."),
})}
