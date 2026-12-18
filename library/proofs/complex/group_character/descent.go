// descent.go — a character trivial on the kernel of an onto homomorphism
// factors through it.

package group_character

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_field"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

// CharacterDescends — a character ρ of G whose kernel holds the kernel of a
// homomorphism r of G onto H descends to a character χ of H with ρ = χ ∘ r
// on G: χ is ρ at a chosen preimage, well defined since two preimages differ
// by an element of the kernel of r, a homomorphism since r is one onto H,
// and zero off H.
var CharacterDescends = characterDescendsThm{family.Add(registry.ProofEntry{
	Name: "CharacterDescends",
	Key:  "prop_cbc92d9d5b2cc4ff",
	Build: family.Theorem(Statement{
		Binders: "∀G:group_ops(A). ∀H:group_ops(B). ∀r:(A → B). ∀ρ:(A → complex).",
		Hypotheses: []string{
			"group_homomorphism(G, H, r)",
			"image(r, G.carrier) = H.carrier",
			"group_character(G, ρ)",
			"group_kernel(H.one, G.carrier, r) ⊆ group_kernel(&1, G.carrier, ρ)",
		},
		Conclusion: "∃χ:(B → complex). group_character(H, χ) ∧ (∀g:A. g ∈ G.carrier ⇒ ρ(g) = χ(r(g)))",
	}, func(
		a *Argument,
		G *Expr[group.GroupOps[A]],
		H *Expr[group.GroupOps[B]],
		r *Arrow[A, B],
		ρ *Arrow[A, Complex],
		hom, onto, character, kernels Fact,
	) {
		units := a.TermAs[group.GroupOps[Complex]]("field_units(complex_field_ops)")
		carrierG := a.TermAs[Set[A]]("G.carrier")
		χ, χDef := a.LetAs[Fun[B, Complex]](
			"χ", "λh:B. COND(h ∈ H.carrier, ρ(εg:A. g ∈ G.carrier ∧ r(g) = h), &0)")
		values := a.Conjuncts(
			a.Have(
				"ρ is a homomorphism into the units of ℂ, whose identity is 1",
				"group_homomorphism(G, field_units(complex_field_ops), ρ) ∧ "+
					"field_units(complex_field_ops).one = &1",
				By(character, GroupCharacterDef, field.FieldUnitsDef, complex_field.ComplexFieldOpsDef)),
			"ρ is a homomorphism into the units",
			"whose identity is 1")
		lift := a.Have(
			"χ reads ρ at a preimage",
			"∀g:A. g ∈ G.carrier ⇒ χ(r(g)) = ρ(g)",
			Derive(func(b *Argument) {
				g := b.FixAs[A]("g")
				gIn := b.Assume()
				c, cDef := b.LetAs[A]("c", "εx:A. x ∈ G.carrier ∧ r(x) = r(g)")
				chosen := b.Have(
					"c is a preimage of r(g) in G",
					"c ∈ G.carrier ∧ r(c) = r(g)",
					By(HilbertDenoted, cDef, gIn))
				inKernel := b.Have(
					"c differs from g by an element of the kernel of r, hence of the kernel of ρ",
					"G.mul(G.inv(g), c) ∈ group_kernel(&1, G.carrier, ρ)",
					By(
						gIn,
						chosen,
						hom,
						kernels,
						group_homomorphism.EqIffInKernel.At(G, H, r, g, c),
						set_basic.SubsetDef))
				same := b.Have(
					"so ρ takes one value at g and c",
					"ρ(c) = ρ(g)",
					By(
						gIn,
						chosen,
						values[0],
						values[1],
						inKernel,
						group_homomorphism.EqIffInKernel.At(G, units, ρ, g, c)))
				image := b.Have(
					"r(g) lies in H",
					"r(g) ∈ H.carrier",
					By(Normalized, onto, gIn, set_image.FunInImage.At(r, carrierG, g)))
				b.Show(
					"χ at r(g) is ρ at the chosen preimage c",
					χDef.Rw(),
					By(Normalized, cDef, same, image))
			}))
		homomorphism := a.Have(
			"χ is a homomorphism of H, r being onto",
			"group_homomorphism(H, field_units(complex_field_ops), χ)",
			By(
				lift,
				onto,
				values[0],
				hom,
				group_homomorphism.FactorThroughSurjectionHom.At(G, H, units, r, ρ, χ)))
		zero := a.Have(
			"χ vanishes off H",
			"∀h:B. h ∉ H.carrier ⇒ χ(h) = &0",
			By(χDef))
		a.Take(χ)
		a.Show(
			"χ is a character of H through which ρ factors",
			By(lift, zero, homomorphism, GroupCharacterDef))
	}),
})}
