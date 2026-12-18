// indexed_powers.go — the power of one space over every index: when the
// space's points are the whole type, every function is a point of the
// power, and a product of compact spaces each included continuously in the
// space is compact in the power.

package product_topology

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/topology/continuous"
	"github.com/euc-ai/xugo/library/registry"
)

// IndexedPowerWhole — the power of a space whose points are the whole type
// has every function as a point: a point of the power is a function whose
// every coordinate is a point of the space.
var IndexedPowerWhole = indexedPowerWholeThm{family.Add(registry.ProofEntry{
	Name: "IndexedPowerWhole",
	Key:  "prop_9a6142c9d6560179",
	Build: family.Theorem(Statement{
		Binders:    "∀z:(I → A). ∀T:set(set(A)).",
		Hypotheses: []string{"⋃T = 𝕌"},
		Conclusion: "⋃indexed_product_topology(𝕌, z, λi:I. T) = 𝕌",
	}, func(a *Argument, z *Arrow[I, A], T *Expr[Set[Set[A]]], whole Fact) {
		a.Show(
			"a point of the power is a function whose every coordinate is a point of the space",
			Simp(Fwd(IndexedProductCarrier), Fwd(indexed_functions.IndexedFunctionsDef)),
			BySets(whole))
	}),
})}

// IndexedPowerCompactIncluded — a product of compact spaces F(i), each
// included continuously in a space T whose points are the whole type, is
// compact in the power of T: Tychonoff makes it compact in its own product
// topology, and the identity into the power is continuous, each coordinate
// being a projection followed by an inclusion.
var IndexedPowerCompactIncluded = indexedPowerCompactIncludedThm{family.Add(registry.ProofEntry{
	Name: "IndexedPowerCompactIncluded",
	Key:  "prop_9e02e8edb55204c5",
	Build: family.Theorem(Statement{
		Binders: "∀z:(I → A). ∀T:set(set(A)). ∀F:(I → set(set(A))).",
		Hypotheses: []string{
			"⋃T = 𝕌",
			"∀i:I. compact_in(F(i), ⋃F(i)) ∧ continuous_map(F(i), T, identity_map)",
		},
		Conclusion: "compact_in(indexed_product_topology(𝕌, z, λi:I. T), " +
			"    indexed_functions(𝕌, z, λi:I. ⋃F(i)))",
	}, func(
		a *Argument,
		z *Arrow[I, A],
		T *Expr[Set[Set[A]]],
		F *Arrow2[I, Set[A], Bool],
		whole, factors Fact,
	) {
		everyIndex := a.TermAs[Set[I]]("𝕌")
		power := a.TermAs[Fun2[I, Set[A], Bool]]("λi:I. T")
		factorProduct := a.TermAs[Set[Set[Fun[I, A]]]]("indexed_product_topology(𝕌⟨A:I⟩, z, F)")
		points := a.TermAs[Set[Fun[I, A]]]("indexed_functions(𝕌⟨A:I⟩, z, λi:I. ⋃F(i))")
		tychonoff := a.Have(
			"by Tychonoff the product of the compact factors is compact",
			"compact_in(indexed_product_topology(𝕌⟨A:I⟩, z, F), indexed_functions(𝕌⟨A:I⟩, z, λi:I. ⋃F(i)))",
			By(factors, Tychonoff.At(everyIndex, z, F)))
		coordinates := a.Have(
			"each coordinate is continuous from the product of the factors into T",
			"∀i:I. continuous_map(indexed_product_topology(𝕌⟨A:I⟩, z, F), T, λf:(I → A). f(i))",
			Derive(func(b *Argument) {
				i := b.FixAs[I]("i")
				projection := b.Have(
					"the projection to the i-th factor is continuous",
					"continuous_map(indexed_product_topology(𝕌⟨A:I⟩, z, F), F(i), λf:(I → A). f(i))",
					BySets(IndexedProjectionContinuous.At(everyIndex, z, F, i)))
				b.Show(
					"followed by the continuous inclusion of the factor",
					By(
						Normalized,
						factors.At(i),
						At(continuous.Compose.Read(projection), T, b.TermAs[Fun[A, A]]("identity_map⟨A:A⟩")),
						functions.ComposeIdentity.At(b.TermAs[Fun[Fun[I, A], A]]("λf:(I → A). f(i)"))))
			}))
		identityContinuous := a.Have(
			"the identity from the product of the factors to the power of T is continuous",
			"continuous_map(indexed_product_topology(𝕌⟨A:I⟩, z, F), "+
				"    indexed_product_topology(𝕌, z, λi:I. T), "+
				"    λf:(I → A). f)",
			Derive(func(b *Argument) {
				everyFunction := b.Have(
					"the power of T holds every function",
					"indexed_functions(𝕌⟨A:I⟩, z, λi:I. ⋃T) = 𝕌⟨A:(I → A)⟩",
					By(Normalized, IndexedPowerWhole.At(z, T), whole, IndexedProductCarrier.At(everyIndex, z, power)))
				member := b.Have(
					"so each function is a point of it",
					"∀f:(I → A). f ∈ indexed_functions(𝕌⟨A:I⟩, z, λi:I. ⋃T)",
					BySets(everyFunction))
				b.Show(
					"a map into a product is continuous when its coordinates are",
					By(
						coordinates,
						member,
						IndexedProductTopology.At(everyIndex, z, F),
						IndexedContinuousIff.At(
							everyIndex,
							z,
							power,
							factorProduct,
							b.TermAs[Fun[Fun[I, A], Fun[I, A]]]("λf:(I → A). f"))))
			}))
		a.Show(
			"the continuous image of the compact product is compact",
			By(
				tychonoff,
				At(continuous.ImageCompact.Read(identityContinuous), points),
				set_image.ImageIdentity.At(points)))
	}),
})}
