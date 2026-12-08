// isomorphism_transport.go — what a ring homomorphism carries along: a subring
// to a subring of the target; a ring isomorphism, restricted to a subring, to
// an isomorphism of the subring onto its image, the units of its source onto
// the units of its target, an ideal to an ideal and a maximal ideal to a
// maximal ideal; and a homomorphism between the sources of an isomorphism and
// a homomorphism to its conjugate between their targets.

package ring_homomorphism

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_ideal"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

// SubringImage — a ring homomorphism carries a subring of its source to a
// subring of its target: restricted to the subring it is a ring homomorphism,
// and the image of a ring homomorphism is a subring.
var SubringImage = subringImageThm{family.Add(registry.ProofEntry{
	Name: "SubringImage",
	Key:  "prop_aa407f2b3519e8e8",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀T:ring_ops(B). ∀f:(A → B). ∀S:set(A).",
		Hypotheses: []string{
			"ring_homomorphism(R, T, f)",
			"subring(R, S)",
		},
		Conclusion: "subring(T, image(f, S))",
	},
		func(
			a *Argument,
			R *Expr[RingOps[A]],
			T *Expr[RingOps[B]],
			f *Arrow[A, B],
			S *Expr[Set[A]],
			hom, subring Fact,
		) {
			restricted := a.Have(
				"restricted to the subring, f is a ring homomorphism into T",
				"ring_homomorphism(restrict_ring(R, S), T, f)",
				By(hom, subring, RingHomRestrictSource.At(R, T, f, S)))
			a.Show(
				"the image of a ring homomorphism is a subring of its target",
				By(restricted, ImageSubring.At(a.TermAs[RingOps[A]]("restrict_ring(R, S)"), T, f)))
		}),
})}

// IsomorphismRestrict — a ring isomorphism restricted to a subring of its
// source is an isomorphism of the subring onto its image: restricted, it is a
// ring homomorphism into T whose values lie in the image, a subring of T, and
// it stays one to one on the subring.
var IsomorphismRestrict = isomorphismRestrictThm{family.Add(registry.ProofEntry{
	Name: "IsomorphismRestrict",
	Key:  "prop_25227f73e999de0f",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀T:ring_ops(B). ∀f:(A → B). ∀S:set(A).",
		Hypotheses: []string{
			"ring_isomorphism(R, T, f)",
			"subring(R, S)",
		},
		Conclusion: "ring_isomorphism(restrict_ring(R, S), restrict_ring(T, image(f, S)), f)",
	},
		func(
			a *Argument,
			R *Expr[RingOps[A]],
			T *Expr[RingOps[B]],
			f *Arrow[A, B],
			S *Expr[Set[A]],
			iso, subring Fact,
		) {
			parts := a.Conjuncts(
				a.Unfolded(iso, RingIsomorphismDef),
				"f is a ring homomorphism",
				"one to one on R",
				"onto T")
			hom, oneToOne := parts[0], parts[1]
			sourceRing := a.TermAs[RingOps[A]]("restrict_ring(R, S)")
			targetRing := a.TermAs[RingOps[B]]("restrict_ring(T, image(f, S))")
			image := a.Have(
				"the image of the subring is a subring of T",
				"subring(T, image(f, S))",
				By(hom, subring, At(SubringImage, R, T, f, S)))
			restricted := a.Have(
				"restricted to the subring, f is a ring homomorphism into T",
				"ring_homomorphism(restrict_ring(R, S), T, f)",
				By(hom, subring, RingHomRestrictSource.At(R, T, f, S)))
			onto := a.Have(
				"its values lie in the image, so it is a ring homomorphism onto the image",
				"ring_homomorphism(restrict_ring(R, S), restrict_ring(T, image(f, S)), f)",
				By(
					restricted,
					image,
					RingHomCorestrict.At(sourceRing, T, f, a.TermAs[Set[B]]("image(f, S)")),
					At(set_image.FunInImage, f, S)))
			oneToOneOnS := a.Have(
				"it stays one to one on the subring",
				"injective_on(S, f)",
				By(
					oneToOne,
					comm_ring.SubringSubset.Read(subring),
					functions.InjectiveOnSubset.At(f, S, a.TermAs[Set[A]]("R.carrier"))))
			a.Show(
				"a ring homomorphism one to one on the subring and onto its image",
				By(onto, oneToOneOnS, RingIsomorphismDef.At(sourceRing, targetRing, f)))
		}),
})}

// IsomorphismUnitsImage — a ring isomorphism carries the units of its source
// onto the units of its target: a homomorphism carries a unit to a unit, and
// so does the inverse of the isomorphism, which carries a unit of the target
// to a unit of the source whose image it is.
var IsomorphismUnitsImage = isomorphismUnitsImageThm{family.Add(registry.ProofEntry{
	Name: "IsomorphismUnitsImage",
	Key:  "prop_dcc8c3168975ba1d",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀T:ring_ops(B). ∀f:(A → B).",
		Hypotheses: []string{
			"ring_isomorphism(R, T, f)",
		},
		Conclusion: "image(f, {u:A | ring_unit(R, u)}) = {v:B | ring_unit(T, v)}",
	},
		func(a *Argument, R *Expr[RingOps[A]], T *Expr[RingOps[B]], f *Arrow[A, B], iso Fact) {
			parts := a.Conjuncts(
				a.Unfolded(iso, RingIsomorphismDef),
				"f is a ring homomorphism",
				"one to one on R",
				"onto T")
			hom, onto := parts[0], parts[2]
			inverseHom := a.Conjuncts(
				a.Unfolded(GroupPremises(iso, IsomorphismInverse.At(R, T, f)), RingIsomorphismDef),
				"the inverse of f on R is a ring homomorphism of T to R",
				"one to one on T",
				"onto R")[0]
			units := a.Have(
				"a unit of T is the image of its preimage, a unit of R",
				"∀v:B. ring_unit(T, v) ⇒ v ∈ image(f, {u:A | ring_unit(R, u)})",
				Derive(func(b *Argument) {
					v := b.FixAs[B]("v")
					unit := b.Assume()
					inImage := b.Have(
						"v lies in T, the image of R",
						"v ∈ image(f, R.carrier)",
						By(Normalized, unit, onto, ring_ideal.RingUnitDef.At(T, v)))
					preimage := b.Have(
						"its preimage is a unit of R, which f carries back to v",
						"ring_unit(R, inverse_on(R.carrier, f, v)) ∧ f(inverse_on(R.carrier, f, v)) = v",
						By(
							unit,
							inImage,
							MapUnit.Read(inverseHom).AsFact().At(v),
							functions.InverseOnRight.At(a.TermAs[Set[A]]("R.carrier"), f, v)))
					b.Show(
						"so v is the image of a unit of R",
						By(preimage, set_basic.InImage))
				}))
			a.Show(
				"f carries a unit to a unit, and each unit of T comes from one",
				BySets(units, MapUnit.Read(hom)))
		}),
})}

// idealImage — a ring isomorphism carries an ideal of its source to an ideal
// of its target: the image of the ideal is its pullback along the inverse of
// the isomorphism, which undoes the isomorphism on the source, and the
// pullback of an ideal along a ring homomorphism is an ideal.
var idealImage = idealImageThm{family.Add(registry.ProofEntry{
	Name: "idealImage",
	Key:  "prop_17d69a29f2507c18",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀T:ring_ops(B). ∀f:(A → B). ∀I:set(A).",
		Hypotheses: []string{
			"ring_isomorphism(R, T, f)",
			"ring_ideal(R, I)",
		},
		Conclusion: "ring_ideal(T, image(f, I))",
	},
		func(
			a *Argument,
			R *Expr[RingOps[A]],
			T *Expr[RingOps[B]],
			f *Arrow[A, B],
			I *Expr[Set[A]],
			iso, ideal Fact,
		) {
			parts := a.Conjuncts(
				a.Unfolded(iso, RingIsomorphismDef),
				"f is a ring homomorphism",
				"one to one on R",
				"onto T")
			oneToOne, onto := parts[1], parts[2]
			inverseHom := a.Conjuncts(
				a.Unfolded(GroupPremises(iso, IsomorphismInverse.At(R, T, f)), RingIsomorphismDef),
				"the inverse of f on R is a ring homomorphism of T to R",
				"one to one on T",
				"onto R")[0]
			carrierR := a.TermAs[Set[A]]("R.carrier")
			pullback := a.Have(
				"the image of I is its pullback along the inverse of f, which undoes f on R",
				"image(f, I) = preimage_on(T.carrier, inverse_on(R.carrier, f), I)",
				BySets(
					ideal,
					ring_ideal.IdealSubset.At(R, I),
					oneToOne,
					onto,
					At(functions.InverseOnLeft, carrierR, f),
					At(functions.InverseOnRight, carrierR, f)))
			a.Show(
				"the pullback of an ideal along a ring homomorphism is an ideal",
				pullback.Rw(),
				By(ideal, PreimageIdeal.Read(inverseHom).At(I)))
		}),
})}

// MaximalIdealImage — a ring isomorphism carries a maximal ideal of its source
// to a maximal ideal of its target: the image is an ideal, proper since f is
// one to one and keeps the one; and an ideal of T above the image pulls back
// along f to an ideal of R above m, which is m, and then the ideal is the
// image of m, f being onto, or holds the one of R, whose image is the one of T.
var MaximalIdealImage = maximalIdealImageThm{family.Add(registry.ProofEntry{
	Name: "MaximalIdealImage",
	Key:  "prop_4d6fa49709b0fbc6",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀T:ring_ops(B). ∀f:(A → B). ∀m:set(A).",
		Hypotheses: []string{
			"ring_isomorphism(R, T, f)",
			"maximal_ideal(R, m)",
		},
		Conclusion: "maximal_ideal(T, image(f, m))",
	},
		func(
			a *Argument,
			R *Expr[RingOps[A]],
			T *Expr[RingOps[B]],
			f *Arrow[A, B],
			m *Expr[Set[A]],
			iso, maximal Fact,
		) {
			parts := a.Conjuncts(
				a.Unfolded(iso, RingIsomorphismDef),
				"f is a ring homomorphism",
				"one to one on R",
				"onto T")
			hom, oneToOne, onto := parts[0], parts[1], parts[2]
			ideal := a.Have(
				"m is an ideal of R, lying in R",
				"ring_ideal(R, m) ∧ m ⊆ R.carrier",
				By(maximal, ring_ideal.MaximalIdealIdeal.At(R, m), ring_ideal.IdealSubset.At(R, m)))
			imageIdeal := a.Have(
				"its image is an ideal of T",
				"ring_ideal(T, image(f, m))",
				By(iso, ideal, idealImage.At(R, T, f, m)))
			imageProper := a.Have(
				"the image does not hold the one of T: f keeps the one, is one to one on R, and m omits the one",
				"T.one ∉ image(f, m)",
				BySets(
					ideal,
					oneToOne,
					maximal,
					ring_ideal.MaximalIdealProper.At(R, m),
					MapOne.Read(hom),
					comm_ring.OneIn.Read(Source.Read(hom)),
					At(functions.InverseOnLeft, a.TermAs[Set[A]]("R.carrier"), f)))
			imageAbove := a.Have(
				"an ideal of T above the image is the image or holds the one",
				"∀J:set(B). ring_ideal(T, J) ∧ image(f, m) ⊆ J ⇒ J = image(f, m) ∨ T.one ∈ J",
				Derive(func(b *Argument) {
					J := b.FixAs[Set[B]]("J")
					larger := b.Assume()
					pullback := b.TermAs[Set[A]]("preimage_on(R.carrier, f, J)")
					pulled := b.Have(
						"the pullback of J along f is an ideal of R that holds m",
						"ring_ideal(R, preimage_on(R.carrier, f, J)) ∧ m ⊆ preimage_on(R.carrier, f, J)",
						BySets(larger, ideal, PreimageIdeal.Read(hom).At(J)))
					cases := b.Have(
						"so the pullback is m or holds the one of R",
						"preimage_on(R.carrier, f, J) = m ∨ R.one ∈ preimage_on(R.carrier, f, J)",
						By(maximal, pulled, ring_ideal.MaximalIdealMaximal.At(R, m, pullback)))
					b.Cases(b.Term("preimage_on(R.carrier, f, J) = m"))
					b.When(
						"the pullback is m: each member of J, the image of a member of R, is the image of a member of m",
						func(c *Argument, same Fact) {
							c.Show(
								"J lies in T, the image of R, and holds the image of m",
								BySets(same, larger, onto, ring_ideal.IdealSubset.At(T, J)))
						})
					b.Otherwise(
						"the pullback holds the one of R: J holds its image, the one of T",
						func(c *Argument, differs Fact) {
							c.Show(
								"f keeps the one",
								BySets(cases, differs, MapOne.Read(hom)))
						})
				}))
			a.Show(
				"the three clauses of a maximal ideal of T",
				By(
					imageIdeal,
					imageProper,
					imageAbove,
					ring_ideal.MaximalIdealDef.At(T, a.TermAs[Set[B]]("image(f, m)"))))
		}),
})}

// ConjugateHomomorphism — a ring homomorphism φ from R to S, conjugated by a
// ring isomorphism u of R onto R₁ and a ring homomorphism v of S to S₁, is a
// ring homomorphism from R₁ to S₁: a map g that undoes u on R₁ is the inverse
// of u there, a ring homomorphism from R₁ to R, and v ∘ φ ∘ g is a composite
// of three ring homomorphisms.
var ConjugateHomomorphism = conjugateHomomorphismThm{family.Add(registry.ProofEntry{
	Name: "ConjugateHomomorphism",
	Key:  "prop_7aec0e29e7adca5f",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀R₁:ring_ops(B). " +
			"∀S:ring_ops(C). " +
			"∀S₁:ring_ops(D). " +
			"∀u:(A → B). " +
			"∀g:(B → A). " +
			"∀φ:(A → C). " +
			"∀v:(C → D).",
		Hypotheses: []string{
			"ring_isomorphism(R, R₁, u)",
			"∀y:B. y ∈ R₁.carrier ⇒ g(y) ∈ R.carrier ∧ u(g(y)) = y",
			"ring_homomorphism(R, S, φ)",
			"ring_homomorphism(S, S₁, v)",
		},
		Conclusion: "ring_homomorphism(R₁, S₁, v ∘ φ ∘ g)",
	},
		func(
			a *Argument,
			R *Expr[RingOps[A]],
			R1 *Expr[RingOps[B]],
			S *Expr[RingOps[C]],
			S1 *Expr[RingOps[D]],
			u *Arrow[A, B],
			g *Arrow[B, A],
			φ *Arrow[A, C],
			v *Arrow[C, D],
			iso, undoes, homφ, homv Fact,
		) {
			carrierR := a.TermAs[Set[A]]("R.carrier")
			inverse := a.TermAs[Fun[B, A]]("inverse_on(R.carrier, u)")
			oneToOne := a.Conjuncts(
				a.Unfolded(iso, RingIsomorphismDef),
				"u is a ring homomorphism",
				"one to one on R",
				"onto R₁")[1]
			inverseHom := a.Conjuncts(
				a.Unfolded(GroupPremises(iso, IsomorphismInverse.At(R, R1, u)), RingIsomorphismDef),
				"the inverse of u on R is a ring homomorphism of R₁ to R",
				"one to one on R₁",
				"onto R")[0]
			agree := a.Have(
				"on R₁, g is the inverse of u: it undoes u at a point of R",
				"∀y:B. y ∈ R₁.carrier ⇒ g(y) = inverse_on(R.carrier, u, y)",
				Derive(func(b *Argument) {
					y := b.FixAs[B]("y")
					member := b.Assume()
					b.Show(
						"the inverse of u at u(g(y)) is g(y)",
						By(
							Normalized,
							member,
							undoes.At(y),
							oneToOne,
							functions.InverseOnLeft.At(carrierR, u, b.TermAs[A]("g(y)"))))
				}))
			gHom := a.Have(
				"so g is a ring homomorphism of R₁ to R",
				"ring_homomorphism(R₁, R, g)",
				By(inverseHom, agree, RingHomCongruence.At(R1, R, inverse, g)))
			first := a.Have(
				"φ after g is a ring homomorphism of R₁ to S",
				"ring_homomorphism(R₁, S, λy:B. φ(g(y)))",
				By(gHom, homφ, RingHomCompose.At(R1, R, S, g, φ)))
			a.Show(
				"and v after both is one of R₁ to S₁",
				Simp(Fwd(functions.ComposeApply)),
				By(first, homv, RingHomCompose.At(R1, S, S1, a.TermAs[Fun[B, C]]("λy:B. φ(g(y))"), v)))
		}),
})}
