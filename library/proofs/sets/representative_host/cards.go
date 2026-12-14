package representative_host

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinal"
	"github.com/euc-ai/xugo/library/registry"
)

var RepresentativeHost = representativeHostThm{family.Add(registry.ProofEntry{
	Name: "RepresentativeHost",
	Key:  "prop_e5193eb8671b37e5",
	Reading: "Subsets of the real sequence space admit representatives for equivalence classes in " +
		"the same space. Countable sequences and finite labelled trees on this carrier also fit in it.",
	Deps: []registry.EntryLike{
		cardinal.PairNumBijection,
	},
	Build: family.Card(Statement{
		Binders: "∀X:set(num → real). ∀E:((num → real) → (num → real) → bool).",
		Hypotheses: []string{
			"∀x:(num → real). x ∈ X ⇒ E(x, x)",
			"∀x y z:(num → real). x ∈ X ∧ y ∈ X ∧ z ∈ X ∧ E(x, y) ∧ E(x, z) ⇒ E(y, z)",
		},
		Conclusion: "(∃r:((num → real) → num → real). " +
			"    (∀x:(num → real). x ∈ X ⇒ r(x) ∈ X ∧ E(x, r(x)) ∧ r(r(x)) = r(x)) ∧ " +
			"    (∀x y:(num → real). x ∈ X ∧ y ∈ X ⇒ (E(x, y) ⇔ r(x) = r(y)))) ∧ " +
			"(∃c:((num → num → real) → num → real). injective_on(𝕌, c)) ∧ " +
			"(∃c:(prod(num, prod(num → num, num → num → real)) → num → real). injective_on(𝕌, c))",
	},
		"P20 · §10 · Activation/Transfer/Defs. Choose one element per class by Hilbert "+
			"choice. Two elements are equivalent exactly when their representatives agree. "+
			"Normalize after each operation. Interleave countable sections using a pairing "+
			"of natural numbers. Reserve coordinates for tree size, parent indices and "+
			"operations, then encode the labels in the remaining coordinates."),
})}
