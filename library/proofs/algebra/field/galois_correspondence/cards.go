// cards.go — the open statements of Galois theory: a cyclic extension has a
// normal basis.

package galois_correspondence

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_automorphism"
	"github.com/euc-ai/xugo/library/registry"
)

// CyclicNormalBasis — a cyclic Galois extension in characteristic zero has a
// normal basis: the conjugates of one element form a basis.
var CyclicNormalBasis = cyclicNormalBasisThm{family.Add(registry.ProofEntry{
	Name: "CyclicNormalBasis",
	Key:  "prop_430cb84933303877",
	Reading: "A cyclic extension of degree n in characteristic zero " +
		"has a normal basis consisting of the n conjugates of one element.",
	Deps: []registry.EntryLike{
		field_automorphism.Dedekind,
	},
	Build: family.Card(Statement{
		Binders: "∀L:field_ops(A). ∀F:set(A).",
		Hypotheses: []string{
			"field_on(L)",
			"characteristic_zero(field_ring(L))",
			"subfield(L, F)",
			"galois_over(L, F, L.carrier)",
			"cyclic_group(galois_group(L, F, L.carrier))",
		},
		Conclusion: "∃x:A. " +
			"    x ∈ L.carrier ∧ " +
			"    module_basis(restrict_ring(field_ring(L), F), " +
			"        regular_module(field_ring(L)), " +
			"        image(λg:permutation(A). permutation_map(g, x), field_automorphisms(L, F, L.carrier)))",
	},
		"Independence of automorphisms gives minimal polynomial Xⁿ−1 for a generator σ. For each "+
			"irreducible factor p avoid the kernel of ((Xⁿ−1)/p)(σ). Finitely many proper subspaces cannot "+
			"cover an infinite field vector space, so the chosen vector has annihilator of degree n."),
})}
