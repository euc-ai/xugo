// A covering family of an object, read through the coverage: its members
// are arrows of the category, each with the covered object as its target.

package site

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// CoveringFamilyArrows — the members of a covering family of an object U
// are morphisms with target U.
var CoveringFamilyArrows = coveringFamilyArrowsThm{family.Add(registry.ProofEntry{
	Name: "CoveringFamilyArrows",
	Key:  "prop_a0d68d74784e2e05",
	Build: family.Theorem(Statement{
		Binders: "∀C:category_ops(A, M). ∀J:(A → set(set(M))). ∀U:A. ∀S:set(M).",
		Hypotheses: []string{
			"coverage(C, J)",
			"U ∈ C.objects",
			"S ∈ J(U)",
		},
		Conclusion: "S ⊆ C.morphisms ∧ (∀f:M. f ∈ S ⇒ C.target(f) = U)",
	},
		func(
			a *Argument,
			C *Expr[CategoryOps[A, M]],
			J *Arrow2[A, Set[M], Bool],
			U *Expr[A],
			S *Expr[Set[M]],
			coverage, object, covering Fact,
		) {
			arrows := a.Conjuncts(
				a.Unfolded(coverage, CoverageDef),
				"C is a category",
				"the members of a covering family are arrows into its object",
				"an identity covers",
				"covering families pull back",
				"covering families compose")[1]
			a.Show(
				"read the arrows clause of the coverage at U and S",
				Simp(Fwd(set_basic.SubsetDef)),
				SplitConj(
					Case(
						"each member is a morphism",
						Derive(func(b *Argument) {
							f := b.FixAs[M]("f")
							b.Show(
								"a covering arrow is a morphism",
								By(object, covering, b.Assume(), arrows.At(U, S, f)))
						})),
					Case(
						"each member has target U",
						Derive(func(b *Argument) {
							f := b.FixAs[M]("f")
							b.Show(
								"a covering arrow ends at U",
								By(object, covering, b.Assume(), arrows.At(U, S, f)))
						}))))
		}),
})}
