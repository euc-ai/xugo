package real_product

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/registry"
)

// IndexedProductsFibre — the choices y of one term from each factor X(i) for which the indices i
// with P(i, y(i)) are exactly those of S sum, product over product, to the product of the factor
// sums where each factor keeps its terms with P at the indices of S and its terms without P
// elsewhere: those choices are the choices from the factors so split, and a product of finite sums
// is the sum over the choices.
var IndexedProductsFibre = indexedProductsFibreThm{family.Add(registry.ProofEntry{
	Name: "IndexedProductsFibre",
	Key:  "prop_6ef39a9e982d198d",
	Build: family.Theorem(Statement{
		Binders: "∀I:set(A). " +
			"∀X:(A → set(B)). " +
			"∀z:(A → B). " +
			"∀f:(A → B → real). " +
			"∀P:(A → B → bool). " +
			"∀S:set(A).",
		Hypotheses: []string{
			"finite(I)",
			"∀i:A. i ∈ I ⇒ finite(X(i))",
			"S ⊆ I",
		},
		Conclusion: "Σ_{y∈{y:A → B | y ∈ indexed_functions(I, z, X) ∧ {i:A | i ∈ I ∧ P(i, y(i))} = S}} Π_{i∈I} f(i, y(i)) = " +
			"Π_{i∈I} Σ_{j∈«split»(i)} f(i, j)",
		Abbrev: Abbrev{
			{Name: "split", Text: "λi:A. {j:B | j ∈ X(i) ∧ (P(i, j) ⇔ i ∈ S)}"},
		},
	},
		func(
			a *Argument,
			I *Expr[Set[A]],
			X *Arrow[A, Set[B]],
			z *Arrow[A, B],
			f *Arrow2[A, B, Real],
			P *Arrow2[A, B, Bool],
			S *Expr[Set[A]],
			finite, finiteFactors, subset Fact,
		) {
			choices := a.Have(
				"the choices whose indices with P are exactly those of S are the choices from the split factors",
				"{y:A → B | y ∈ indexed_functions(I, z, X) ∧ {i:A | i ∈ I ∧ P(i, y(i))} = S} = "+
					"indexed_functions(I, z, «split»)",
				Unfold(indexed_functions.IndexedFunctionsDef),
				BySets(subset))
			finiteSplit := a.Have(
				"each split factor is finite",
				"∀i:A. i ∈ I ⇒ finite(«split»(i))",
				By(finiteFactors, finite_set.FiniteRestrict))
			a.Show(
				"a product of finite sums is the sum over the choices of one term from each",
				By(
					finite,
					finiteSplit,
					choices,
					IndexedProductsSum.At(I, a.TermAs[Fun[A, Set[B]]]("«split»"), z, f)))
		}),
})}
