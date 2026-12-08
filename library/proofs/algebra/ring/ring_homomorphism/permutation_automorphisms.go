// permutation_automorphisms.go — a ring automorphism given as a permutation of
// the type: its inverse permutation is a ring automorphism too, and both are
// ring homomorphisms.

package ring_homomorphism

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/symmetric_group"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/registry"
)

// PermutationIsomorphismInverse — When a permutation of the type is a ring automorphism, so is its inverse permutation: an element of the ring is the image of its preimage, so the inverse keeps sums, products and the unit because the permutation does.
var PermutationIsomorphismInverse = permutationIsomorphismInverseThm{family.Add(registry.ProofEntry{
	Name: "PermutationIsomorphismInverse",
	Key:  "prop_183ab23d059ded61",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀p:permutation(A).",
		Hypotheses: []string{
			"ring_isomorphism(R, R, permutation_map(p))",
		},
		Conclusion: "ring_isomorphism(R, R, «τ»)",
		Abbrev: Abbrev{
			{Name: "τ", Text: "permutation_map(permutation_inverse(p))"},
		},
	},
		func(a *Argument, R *Expr[RingOps[A]], p *Expr[Permutation[A]], automorphism Fact) {
			sigma, tau := a.TermAs[Fun[A, A]]("permutation_map(p)"), a.TermAs[Fun[A, A]]("«τ»")
			carrier := a.TermAs[Set[A]]("R.carrier")
			isomorphismAt := RingIsomorphismDef.Inst(
				TypeBinder.BindA[A](), TypeBinder.BindB[A]())
			hom := a.Have(
				"the permutation is a ring homomorphism",
				"ring_homomorphism(R, R, permutation_map(p))",
				By(automorphism, At(isomorphismAt, R, R, sigma)))
			onto := a.Have(
				"the permutation maps the ring onto itself",
				"image(permutation_map(p), R.carrier) = R.carrier",
				By(automorphism, At(isomorphismAt, R, R, sigma)))
			into := a.Have(
				"the inverse maps the ring into itself",
				"∀x:A. x ∈ R.carrier ⇒ «τ»(x) ∈ R.carrier",
				By(Normalized, onto, At(symmetric_group.PermutationImageMember, p, carrier)))
			additive := a.Have(
				"the inverse keeps sums",
				"∀x y:A. x ∈ R.carrier ∧ y ∈ R.carrier ⇒ «τ»(x + y) = «τ»(x) + «τ»(y)",
				Derive(func(b *Argument) {
					x, y := b.FixAs[A]("x"), b.FixAs[A]("y")
					members := b.Assume()
					b.Show(
						"the permutation carries the sum of the preimages to the sum, and the inverse undoes it",
						By(
							At(into, x),
							At(into, y),
							members,
							At(MapAdd.Read(hom), b.TermAs[A]("«τ»(x)"), b.TermAs[A]("«τ»(y)")),
							At(symmetric_group.MapInverse.Inst[A](), p, b.TermAs[A]("«τ»(x) + «τ»(y)")),
							At(symmetric_group.MapInverseRight.Inst[A](), p, x),
							At(symmetric_group.MapInverseRight.Inst[A](), p, y)))
				}))
			multiplicative := a.Have(
				"the inverse keeps products",
				"∀x y:A. x ∈ R.carrier ∧ y ∈ R.carrier ⇒ «τ»(x * y) = «τ»(x) * «τ»(y)",
				Derive(func(b *Argument) {
					x, y := b.FixAs[A]("x"), b.FixAs[A]("y")
					members := b.Assume()
					b.Show(
						"the permutation carries the product of the preimages to the product, and the inverse undoes it",
						By(
							At(into, x),
							At(into, y),
							members,
							At(MapMul.Read(hom), b.TermAs[A]("«τ»(x)"), b.TermAs[A]("«τ»(y)")),
							At(symmetric_group.MapInverse.Inst[A](), p, b.TermAs[A]("«τ»(x) * «τ»(y)")),
							At(symmetric_group.MapInverseRight.Inst[A](), p, x),
							At(symmetric_group.MapInverseRight.Inst[A](), p, y)))
				}))
			unit := a.Have(
				"the inverse keeps the unit",
				"«τ»(R.one) = R.one",
				By(Normalized, MapOne.Read(hom), At(symmetric_group.MapInverse.Inst[A](), p, a.TermAs[A]("R.one"))))
			inverseHom := a.Have(
				"the inverse is a ring homomorphism",
				"ring_homomorphism(R, R, «τ»)",
				By(
					Source.Read(hom),
					into,
					additive,
					multiplicative,
					unit,
					At(
						RingHomomorphism.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[A]()),
						R,
						R,
						tau)))
			injective := a.Have(
				"the inverse is one-to-one, the permutation undoing it",
				"injective_on(R.carrier, «τ»)",
				By(
					At(
						functions.InjectiveOnDef.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[A]()),
						carrier,
						tau),
					symmetric_group.MapInverseRight))
			inverseOnto := a.Have(
				"the inverse maps the ring onto itself",
				"image(«τ», R.carrier) = R.carrier",
				BySets(into, onto, symmetric_group.MapInverse))
			a.Show(
				"a bijective ring homomorphism of the ring to itself is an automorphism",
				By(inverseHom, injective, inverseOnto, At(isomorphismAt, R, R, tau)))
		}),
})}

// AutomorphismHomomorphisms — A permutation that is a ring automorphism and its inverse permutation are both ring homomorphisms of the ring to itself.
var AutomorphismHomomorphisms = automorphismHomomorphismsThm{family.Add(registry.ProofEntry{
	Name: "AutomorphismHomomorphisms",
	Key:  "prop_85ed4b4e1749a7c8",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀p:permutation(A).",
		Hypotheses: []string{
			"ring_isomorphism(R, R, permutation_map(p))",
		},
		Conclusion: "ring_homomorphism(R, R, permutation_map(p)) ∧ ring_homomorphism(R, R, «τ»)",
		Abbrev: Abbrev{
			{Name: "τ", Text: "permutation_map(permutation_inverse(p))"},
		},
	},
		func(a *Argument, R *Expr[RingOps[A]], p *Expr[Permutation[A]], automorphism Fact) {
			isomorphismAt := RingIsomorphismDef.Inst(
				TypeBinder.BindA[A](), TypeBinder.BindB[A]())
			a.Show(
				"an automorphism is a homomorphism, and its inverse permutation is an automorphism too",
				By(
					automorphism,
					At(isomorphismAt, R, R, a.TermAs[Fun[A, A]]("permutation_map(p)")),
					At(PermutationIsomorphismInverse, R, p),
					At(isomorphismAt, R, R, a.TermAs[Fun[A, A]]("«τ»"))))
		}),
})}
