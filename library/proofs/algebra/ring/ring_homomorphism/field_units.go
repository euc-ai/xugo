// field_units.go — a ring homomorphism between two fields restricts to a
// homomorphism of their multiplicative groups.

package ring_homomorphism

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/registry"
)

// FieldHomomorphismUnits — a ring homomorphism between two fields is a
// homomorphism of their multiplicative groups: it is one-to-one
// (FieldHomomorphismInjective) and keeps zero, so it sends a nonzero element
// to a nonzero one, and it keeps products. The group homomorphism is unfolded
// and its four conjuncts closed in the definition's order.
var FieldHomomorphismUnits = fieldHomomorphismUnitsThm{family.Add(registry.ProofEntry{
	Name: "FieldHomomorphismUnits",
	Key:  "prop_76726f511626deba",
	Build: family.Theorem(Statement{
		Binders:    "∀F:field_on(A). ∀G:field_on(B). ∀f:(A → B).",
		Hypotheses: []string{"ring_homomorphism(field_ring(F), field_ring(G), f)"},
		Conclusion: "group_homomorphism(field_units(F), field_units(G), f)",
	}, func(a *Argument, F field.FieldFact[on.F], G field.FieldFact[on.G], f *Arrow[A, B], hom Fact) {
		a.Do(Unfold(group_homomorphism.GroupHomomorphism), SplitConjAll(
			Case(
				"the nonzero elements of F form a group under its product",
				By(abelian_group.GroupOn.Read(field.FieldUnitsAbelianGroupOn.Read(F)))),
			Case(
				"so do those of G",
				By(abelian_group.GroupOn.Read(field.FieldUnitsAbelianGroupOn.Read(G)))),
			Case(
				"f sends a nonzero element of F into G, and not to zero, being one-to-one",
				Derive(func(b *Argument) {
					x := b.FixAs[A]("x")
					nonzero := b.Assume()
					b.Show(
						"a one-to-one ring map sends only zero to zero",
						BySets(
							F,
							G,
							nonzero,
							MapIn.Read(hom).AsFact().At(x),
							ZeroIffImageZero.Read(hom).AsFact().At(x),
							FieldHomomorphismInjective.Read(F).At(b.TermAs[field.FieldOps[B]]("G"), f)))
				})),
			Case(
				"f keeps the product of two nonzero elements",
				Derive(func(b *Argument) {
					x := b.FixAs[A]("x")
					y := b.FixAs[A]("y")
					both := b.Assume()
					b.Show(
						"it keeps the product of any two elements of F",
						BySets(both, MapMul.Read(hom).AsFact().At(x, y)))
				})),
		))
	}),
})}
