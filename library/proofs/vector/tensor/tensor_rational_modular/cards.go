package tensor_rational_modular

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/relations/graph/port_map"
	"github.com/euc-ai/xugo/library/proofs/vector/determinant"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/strassen_preorder"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/wire_geometry"
	"github.com/euc-ai/xugo/library/registry"
)

var TwoErrorCutRank = twoErrorCutRankThm{family.Add(registry.ProofEntry{
	Name: "TwoErrorCutRank",
	Key:  "prop_42774f96d5b2ab46",
	Reading: "Every bipartite flattening rank is monotone under entrywise two-error tests " +
		"of bounded map height. In particular the natural order on diagonals is preserved.",
	Deps: []registry.EntryLike{
		determinant.DeterminantColumnMultilinear,
		determinant.DeterminantDependentColumns,
		determinant.DeterminantMultiplicative,
		determinant.DeterminantRingMap,
	},
	Build: family.Card(Statement{
		Binders: "∀S:set(B). ∀X Y:site_tensor(complex, B). ∀U:set(B). ∀r:num.",
		Hypotheses: []string{
			"2 ≤ card(S)",
			"site_tensor_on(field_ring(modular_base), S, X)",
			"site_tensor_on(field_ring(modular_base), S, Y)",
			"U ⊆ S",
			"modular_rational(S, X, Y)",
			"modular_cut(S, U, Y, r)",
		},
		Conclusion: "modular_cut(S, U, X, r)",
	},
		"A26 · §4 · Tensor/Tropical/Laws. If the target rank r exceeds the supply rank s, take "+
			"a nonsingular integral minor A and choose ε with 2^ε s < r. The integral matrix A^⊗n "+
			"+ 2^(cn)B becomes the identity modulo two after multiplication by the tensor power of "+
			"the inverse at sufficient precision. Its determinant has absolute value at least one. "+
			"Expand the low-rank part plus the small error by columns to contradict this bound."),
})}

var RationalTwoErrors = rationalTwoErrorsThm{family.Add(registry.ProofEntry{
	Name: "RationalTwoErrors",
	Key:  "prop_a8c16bf7903384df",
	Reading: "The rational two-error preorder on at least two sites " +
		"is characterized by comparison at every modular spectral point.",
	Deps: []registry.EntryLike{
		strassen_preorder.StrassenPreorder,
		TwoErrorCutRank,
	},
	Build: family.Card(Statement{
		Binders: "∀S:set(B). ∀X Y:site_tensor(complex, B).",
		Hypotheses: []string{
			"2 ≤ card(S)",
			"site_tensor_on(field_ring(modular_base), S, X)",
			"site_tensor_on(field_ring(modular_base), S, Y)",
		},
		Conclusion: "modular_rational(S, X, Y) ⇔ " +
			"∀p:(site_tensor(complex, B) → real). modular_point(S, p) ⇒ p(X) ≤ p(Y)",
	},
		"A25 · §4 · Tensor/Tropical/Simulation. Choose integral representatives. For c ≥ 1 "+
			"and ε > 0 allow up to 2^(εn) copies at linear binary height, with errors in 2^(cn)ℤ "+
			"and of size at most 2^(−cn). Fix outer accuracy before inner accuracy. Round exact "+
			"rational restrictions entrywise. Separate zero and use A26 for the natural order. "+
			"Apply G14 and batch fixed powers to absorb the subexponential copies."),
})}

var TreeCrossingRule = treeCrossingRuleThm{family.Add(registry.ProofEntry{
	Name: "TreeCrossingRule",
	Key:  "prop_c5b11379c6f3d44a",
	Reading: "If all rational modular wire distances satisfy the tree four-point condition, " +
		"crossings of width w admit at most 2^(w/D) planar terms of accuracy Aw and height C(A,D)w " +
		"for every positive A,D and sufficiently large w. The two side widths sum to at most w.",
	Deps: []registry.EntryLike{
		RationalTwoErrors,
		strassen_preorder.StrassenPreorder,
		port_map.PortContraction,
	},
	Build: family.Card(Statement{
		Hypotheses: []string{
			"∀S:set(num). ∀p:(site_tensor(complex, num) → real). " +
				"    finite(S) ∧ 2 ≤ card(S) ∧ modular_point(S, p) ⇒ " +
				"    ∀a b c d:num. " +
				"        a ∈ S ∧ b ∈ S ∧ c ∈ S ∧ d ∈ S ⇒ " +
				"        modular_length(p, a, c) + modular_length(p, b, d) ≤ " +
				"        max(modular_length(p, a, b) + modular_length(p, c, d), " +
				"            modular_length(p, a, d) + modular_length(p, b, c))",
		},
		Conclusion: "disk_crossing_rule",
	},
		"A27 · §4 · Tensor/Tropical/Crossing. Choose k with 1/k < 1/(3D). The tree bound "+
			"compares the kth power of the crossing with the direct sum of the horizontal "+
			"and vertical powers. Apply A25, expand the direct sum and handle the fewer than "+
			"k leftover bits exactly. Charge copies and remainders against the rate and "+
			"reserve accuracy. In A53 cyclic order, expand the four matrices, sum their "+
			"inner labels and verify both adjacent pairings and the entrywise errors for A88."),
})}

var RationalMidpoints = rationalMidpointsThm{family.Add(registry.ProofEntry{
	Name: "RationalMidpoints",
	Key:  "prop_27d25e1fb27e1a53",
	Reading: "Rational modular wire distances are closed under pullback, positive rescaling and " +
		"limits. Intermediate points can be inserted at any ratio while preserving all old distances.",
	Deps: []registry.EntryLike{
		RationalTwoErrors,
		strassen_preorder.StrassenPreorder,
		wire_geometry.WireMetricLaws,
	},
	Build: family.Card(Statement{
		Binders: "∀S:set(num). ∀p:(site_tensor(complex, num) → real). ∀a b u:num. ∀t:real.",
		Hypotheses: []string{
			"finite(S)",
			"2 ≤ card(S)",
			"a ∈ S",
			"b ∈ S",
			"u ∉ S",
			"&0 ≤ t",
			"t ≤ &1",
			"modular_point(S, p)",
		},
		Conclusion: "∃q:(site_tensor(complex, num) → real). ∃c:real. " +
			"    &0 < c ∧ " +
			"    modular_point(S ∪ {u}, q) ∧ " +
			"    (∀i j:num. i ∈ S ∧ j ∈ S ⇒ modular_length(q, i, j) = c * modular_length(p, i, j)) ∧ " +
			"    modular_length(q, a, u) = t * modular_length(q, a, b) ∧ " +
			"    modular_length(q, u, b) = (&1 - t) * modular_length(q, a, b)",
	},
		"A35 · §4 · Tensor/WireGeometry/Realize. Prescribe the two wire values to a new leg. If "+
			"the constraints fail, separate them, eliminate that leg and track both errors in the "+
			"unblocked preorder. Insert midpoints first and use dyadic density for general ratios."),
})}
