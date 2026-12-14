package strassen_preorder

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/analysis/cone_eigenvector"
	"github.com/euc-ai/xugo/library/proofs/analysis/finite_polyhedra"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/topology/compact"
	"github.com/euc-ai/xugo/library/proofs/topology/product_topology"
	"github.com/euc-ai/xugo/library/registry"
)

var AsymptoticCancellation = asymptoticCancellationThm{family.Add(registry.ProofEntry{
	Name: "AsymptoticCancellation",
	Key:  "prop_1205e6d56a8da135",
	Reading: "Subexponential-copy comparison is an idempotent compatible " +
		"preorder allowing cancellation of common summands and nonzero common factors.",
	Deps: []registry.EntryLike{},
	Build: family.Card(Statement{
		Binders: "∀M:set(A). ∀a m:(A → A → A). ∀z u:A. ∀r:(A → A → bool). ∀x y:A.",
		Hypotheses: []string{
			"strassen_order(M, a, m, z, u, r)",
			"x ∈ M",
			"y ∈ M",
		},
		Conclusion: "strassen_order(M, a, m, z, u, subexp_copies(M, a, m, z, u, r)) ∧ " +
			"(subexp_copies(M, a, m, z, u, subexp_copies(M, a, m, z, u, r), x, y) ⇔ " +
			"    subexp_copies(M, a, m, z, u, r, x, y)) ∧ " +
			"(∀t:A. " +
			"    t ∈ M ∧ " +
			"    (subexp_copies(M, a, m, z, u, r, a(x, t), a(y, t)) ∨ " +
			"        (t ≠ z ∧ subexp_copies(M, a, m, z, u, r, m(x, t), m(y, t)))) ⇒ " +
			"    subexp_copies(M, a, m, z, u, r, x, y))",
	},
		"G33 · §16 · TensorRate/Comparison. Block powers at one favorable exponent "+
			"and bound the remainder by a natural number. Cancel common products "+
			"first. Compare arbitrarily many copies to cancel a common summand."),
})}

var SeparatingCharacter = separatingCharacterThm{family.Add(registry.ProofEntry{
	Name: "SeparatingCharacter",
	Key:  "prop_bfe3a45180d46575",
	Reading: "If a fails subexponential-copy comparison with b, a " +
		"monotone semiring character takes a strictly larger value on a.",
	Deps: []registry.EntryLike{
		AsymptoticCancellation,
		finite_polyhedra.FiniteProjection,
		cone_eigenvector.CommutingConeEigenvector,
		compact.CompactFip,
		product_topology.Tychonoff,
	},
	Build: family.Card(Statement{
		Binders: "∀M:set(A). ∀a m:(A → A → A). ∀z u:A. ∀r:(A → A → bool). ∀x y:A.",
		Hypotheses: []string{
			"strassen_order(M, a, m, z, u, r)",
			"x ∈ M",
			"y ∈ M",
			"¬subexp_copies(M, a, m, z, u, r, x, y)",
		},
		Conclusion: "∃f:(A → real). strassen_character(M, a, m, z, u, r, f) ∧ f(y) < f(x)",
	},
		"G34 · §16 · TensorRate/Comparison. Choose an integer m for which ma still fails comparison with "+
			"mb+1. Use G22 for finite systems of additivity, order and multiplicative translates of the "+
			"reverse inequality. Take the compact intersection, then extract a common eigenvector by P18."),
})}

var StrassenPreorder = strassenPreorderThm{family.Add(registry.ProofEntry{
	Name: "StrassenPreorder",
	Key:  "prop_7776d38960d8da6f",
	Reading: "For a Strassen preorder on a commutative semiring, comparison by every monotone " +
		"character is equivalent to power comparison with a subexponential number of copies.",
	Deps: []registry.EntryLike{
		AsymptoticCancellation,
		SeparatingCharacter,
		compact.CompactFip,
		product_topology.Tychonoff,
		indexed_functions.IndexedFunctionsDef,
		product_topology.IndexedProductTopologyDef,
	},
	Build: family.Card(Statement{
		Binders: "∀M:set(A). ∀a m:(A → A → A). ∀z u:A. ∀r:(A → A → bool). ∀x y:A.",
		Hypotheses: []string{
			"strassen_order(M, a, m, z, u, r)",
			"x ∈ M",
			"y ∈ M",
		},
		Conclusion: "subexp_copies(M, a, m, z, u, r, x, y) ⇔ " +
			"∀f:(A → real). strassen_character(M, a, m, z, u, r, f) ⇒ f(x) ≤ f(y)",
	},
		"G14 · §16 · TensorRate/Comparison. Apply a character to the power bounds and "+
			"take roots, treating zero separately. For the converse use G34 by "+
			"contraposition. Natural-number coordinate bounds place the character space in "+
			"a compact product where the required equations and inequalities are closed."),
})}

var StrictCopies = strictCopiesThm{family.Add(registry.ProofEntry{
	Name: "StrictCopies",
	Key:  "prop_9a66672e8f8c5945",
	Reading: "Strict comparison at every normalized spectral point " +
		"yields one positive copy bound C with xᵏ ≤ C yᵏ for every positive k.",
	Deps: []registry.EntryLike{
		StrassenPreorder,
		AsymptoticCancellation,
		compact.CompactFip,
	},
	Build: family.Card(Statement{
		Binders: "∀M:set(A). ∀a m:(A → A → A). ∀z u:A. ∀r:(A → A → bool). ∀x y:A.",
		Hypotheses: []string{
			"strassen_order(M, a, m, z, u, r)",
			"x ∈ M",
			"y ∈ M",
			"∀f:(A → real). strassen_character(M, a, m, z, u, r, f) ⇒ f(x) < f(y)",
		},
		Conclusion: "∃k:num. " +
			"    0 < k ∧ " +
			"    (∀n:num. " +
			"        0 < n ⇒ r(monoid_pow(m, u, x, n), m(monoid_pow(a, z, u, k), monoid_pow(m, u, y, n))))",
	},
		"G35 · §16 · TensorRate/Comparison. Compactness gives a uniform relative gap. Choose "+
			"a favorable power with one natural-number factor. Keep only one copy of that factor "+
			"through iteration and use a natural-number bound on x for the remaining exponents."),
})}
