package ultrafilter

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/topology/compact"
	"github.com/euc-ai/xugo/library/proofs/topology/product_topology"
	"github.com/euc-ai/xugo/library/registry"
)

var FilterExtension = filterExtensionThm{family.Add(registry.ProofEntry{
	Name: "FilterExtension",
	Key:  "prop_2d2643fc865114f8",
	Reading: "Every family with the finite intersection property extends to an ultrafilter. " +
		"In particular there is a free ultrafilter on the natural numbers containing every tail.",
	Deps: []registry.EntryLike{
		compact.CompactFip,
		product_topology.Tychonoff,
	},
	Build: family.Card(Statement{
		Binders: "∀F:set(set(I)).",
		Hypotheses: []string{
			"∀G:set(set(I)). finite(G) ∧ G ⊆ F ⇒ ∃i:I. ∀A:set(I). A ∈ G ⇒ i ∈ A",
		},
		Conclusion: "(∃U:set(set(I)). ultra_on(U) ∧ F ⊆ U) ∧ " +
			"(∃V:set(set(num)). ultra_on(V) ∧ (∀n:num. {m:num | n ≤ m} ∈ V))",
	},
		"P01 · §10 · Activation/Transfer/Ulim. Impose the filter laws, the alternative "+
			"between a set and its complement, and membership of the prescribed sets as "+
			"closed conditions on a binary product. A principal ultrafilter satisfies each "+
			"finite list. Apply this also to cofinite sets and to directed tails."),
})}

var CompactLimit = compactLimitThm{family.Add(registry.ProofEntry{
	Name: "CompactLimit",
	Key:  "prop_4e9d0831834ee21b",
	Reading: "An ultrafilter in a compact Hausdorff space has a unique limit. Closed " +
		"conditions, continuous operations and refinements along projections preserve the limit.",
	Deps: []registry.EntryLike{
		FilterExtension,
	},
	Build: family.Card(Statement{
		Binders: "∀U:set(set(I)). ∀T:set(set(A)). ∀f:(I → A).",
		Hypotheses: []string{
			"ultra_on(U)",
			"is_topology(T)",
			"hausdorff(T)",
			"compact_in(T, ⋃T)",
			"∀i:I. f(i) ∈ ⋃T",
		},
		Conclusion: "∃x:A. " +
			"    ultra_limit(U, T, f, x) ∧ " +
			"    (∀y:A. ultra_limit(U, T, f, y) ⇒ y = x) ∧ " +
			"    (∀C:set(A). closed_in(T, C) ∧ {i:I | f(i) ∈ C} ∈ U ⇒ x ∈ C) ∧ " +
			"    (∀g:(A → B). ∀V:set(set(B)). " +
			"        continuous_map(T, V, g) ⇒ ultra_limit(U, V, λi:I. g(f(i)), g(x))) ∧ " +
			"    (∀p:(D → I). ∀W:set(set(D)). " +
			"        ultra_on(W) ∧ (∀B:set(I). B ∈ U ⇒ {j:D | p(j) ∈ B} ∈ W) ⇒ " +
			"        ultra_limit(W, T, λj:D. f(p(j)), x))",
	},
		"P02 · §10 · Activation/Transfer/Ulim. Intersect the closures of the large sets. "+
			"Use disjoint neighbourhoods for uniqueness. For a refinement, combine inverse "+
			"images with the new constraints and check finite satisfiability before extending. "+
			"Distinguish a directed tail filter from a fixed free ultrafilter on the naturals."),
})}
