// localization_image.go — a ring isomorphism carries the localization of a set
// at a set to the localization of the images.

package subring_localization

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

// LocalizationImage — a ring isomorphism carries the localization of a set S
// of its source at a set q to the localization of the image of S at the image
// of q: a fraction a/b goes to the fraction of the images, and a fraction of
// images is the image of the fraction of their preimages, the isomorphism
// being one to one.
var LocalizationImage = localizationImageThm{family.Add(registry.ProofEntry{
	Name: "LocalizationImage",
	Key:  "prop_fb2029397ba31048",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀T:ring_ops(B). ∀f:(A → B). ∀S q:set(A).",
		Hypotheses: []string{
			"ring_isomorphism(R, T, f)",
			"S ⊆ R.carrier",
			"q ⊆ R.carrier",
		},
		Conclusion: "image(f, subring_localization(R, S, q)) = " +
			"subring_localization(T, image(f, S), image(f, q))",
	},
		func(
			a *Argument,
			R *Expr[RingOps[A]],
			T *Expr[RingOps[B]],
			f *Arrow[A, B],
			S, q *Expr[Set[A]],
			iso, sIn, qIn Fact,
		) {
			parts := a.Conjuncts(
				a.Unfolded(iso, ring_homomorphism.RingIsomorphismDef),
				"f is a ring homomorphism",
				"one to one on R",
				"onto T")
			hom, oneToOne, onto := parts[0], parts[1], parts[2]
			carrierR := a.TermAs[Set[A]]("R.carrier")
			source := a.TermAs[Set[A]]("subring_localization(R, S, q)")
			off := a.Have(
				"a point of R off q goes off the image of q",
				"∀w:A. w ∈ R.carrier ∧ w ∉ q ⇒ f(w) ∉ image(f, q)",
				Derive(func(b *Argument) {
					b.FixAs[A]("w")
					given := b.Assume()
					b.Show(
						"a point of q with the same image is w, f being one to one on R",
						By(
							given,
							qIn,
							oneToOne,
							set_basic.InImage,
							set_basic.SubsetDef,
							functions.InjectiveOnDef.At(carrierR, f)))
				}))
			forward := a.Have(
				"f carries a fraction to the fraction of the images",
				Statement{
					Binders: "∀y:A.",
					Hypotheses: []string{
						"y ∈ subring_localization(R, S, q)",
					},
					Conclusion: "f(y) ∈ subring_localization(T, image(f, S), image(f, q))",
				},
				Derive(func(b *Argument) {
					y := b.FixAs[A]("y")
					member := b.Assume()
					opened := b.Conjuncts(
						b.Unfolded(member, SubringLocalizationDef),
						"y lies in R",
						"y is a fraction with numerator and denominator in S")
					u, w, cleared := b.Unpack2As[A, A](opened[1], "u", "w")
					inR := b.Have(
						"the denominator lies in R",
						"w ∈ R.carrier",
						BySets(cleared, sIn))
					carried := b.Have(
						"the images of the numerator and the denominator present the image of y",
						"f(y) ∈ T.carrier ∧ "+
							"f(u) ∈ image(f, S) ∧ "+
							"f(w) ∈ image(f, S) ∧ "+
							"f(w) ∉ image(f, q) ∧ "+
							"f(y) * f(w) = f(u)",
						By(
							Normalized,
							opened[0],
							cleared,
							inR,
							ring_homomorphism.MapIn.Read(hom).AsFact().At(y),
							set_image.FunInImage.At(f, S, u),
							set_image.FunInImage.At(f, S, w),
							off.At(w),
							ring_homomorphism.MapMul.Read(hom).AsFact().At(y, w)))
					b.Show(
						"so the image of y is a fraction of the images",
						Simp(Fwd(SubringLocalizationDef)),
						By(carried))
				}))
			backward := a.Have(
				"a fraction of the images is the image of the fraction of their preimages",
				Statement{
					Binders: "∀z:B.",
					Hypotheses: []string{
						"z ∈ subring_localization(T, image(f, S), image(f, q))",
					},
					Conclusion: "z ∈ image(f, subring_localization(R, S, q))",
				},
				Derive(func(b *Argument) {
					b.FixAs[B]("z")
					member := b.Assume()
					opened := b.Conjuncts(
						b.Unfolded(member, SubringLocalizationDef),
						"z lies in T",
						"z is a fraction with numerator and denominator in the image of S")
					_, _, cleared := b.Unpack2As[B, B](opened[1], "u", "w")
					y, yData := b.ObtainAs[A](
						"z is the image of a point y of R",
						"∃y:A. y ∈ R.carrier ∧ z = f(y)",
						By(opened[0], onto, set_basic.InImage))
					_, d, preimages := b.Obtain2As[A, A](
						"the numerator and the denominator are the images of points c and d of S",
						"∃c d:A. c ∈ S ∧ d ∈ S ∧ u = f(c) ∧ w = f(d)",
						By(cleared, set_basic.InImage))
					members := b.Have(
						"c, d and y d lie in R, and d lies off q",
						"c ∈ R.carrier ∧ d ∈ R.carrier ∧ y * d ∈ R.carrier ∧ d ∉ q",
						By(
							Normalized,
							yData,
							preimages,
							cleared,
							sIn,
							set_basic.SubsetDef,
							set_image.FunInImage.At(f, q, d),
							comm_ring.MulIn.Read(ring_homomorphism.Source.Read(hom)).AsFact().At(y, d)))
					fraction := b.Have(
						"f carries y d and c to the same point, so they are equal",
						"y * d = c",
						By(
							yData,
							preimages,
							cleared,
							members,
							oneToOne,
							ring_homomorphism.MapMul.Read(hom).AsFact().At(y, d),
							functions.InjectiveOnDef.At(carrierR, f)))
					inSource := b.Have(
						"so y is a fraction with numerator c and denominator d",
						"y ∈ subring_localization(R, S, q)",
						Simp(Fwd(SubringLocalizationDef)),
						By(yData, preimages, members, fraction))
					b.Show(
						"and z is its image",
						By(Normalized, yData, inSource, set_image.FunInImage.At(f, source, y)))
				}))
			a.Show(
				"each side holds the other",
				BySets(forward, backward))
		}),
})}
