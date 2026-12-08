// away_image.go — a ring isomorphism carries a set with an element inverted to
// the image of the set with the image of the element inverted.

package ring_away

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

// RingAwayImage — a ring isomorphism f of R onto T carries S with t inverted
// to the image of S with f(t) inverted: f carries a power of t times a point
// to the same power of f(t) times its image, and a point of T is the image of
// a point of R, which a power of t brings into S when the same power of f(t)
// brings its image into the image of S, f being one to one.
var RingAwayImage = ringAwayImageThm{family.Add(registry.ProofEntry{
	Name: "RingAwayImage",
	Key:  "prop_896f7c5f3705f336",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀T:ring_ops(B). ∀f:(A → B). ∀S:set(A). ∀t:A.",
		Hypotheses: []string{
			"ring_isomorphism(R, T, f)",
			"S ⊆ R.carrier",
			"t ∈ R.carrier",
		},
		Conclusion: "image(f, ring_away(R, S, t)) = ring_away(T, image(f, S), f(t))",
	},
		func(
			a *Argument,
			R *Expr[RingOps[A]],
			T *Expr[RingOps[B]],
			f *Arrow[A, B],
			S *Expr[Set[A]],
			t *Expr[A],
			iso, sIn, tIn Fact,
		) {
			parts := a.Conjuncts(
				a.Unfolded(iso, ring_homomorphism.RingIsomorphismDef),
				"f is a ring homomorphism",
				"one to one on R",
				"onto T")
			hom, oneToOne, onto := parts[0], parts[1], parts[2]
			ring := ring_homomorphism.Source.Read(hom)
			carrierR := a.TermAs[Set[A]]("R.carrier")
			source := a.TermAs[Set[A]]("ring_away(R, S, t)")
			powers := a.Have(
				"every power of t lies in R, and f carries it to the same power of f(t)",
				"∀n:num. "+
					"    monoid_pow(R.mul, R.one, t, n) ∈ R.carrier ∧ "+
					"    f(monoid_pow(R.mul, R.one, t, n)) = monoid_pow(T.mul, T.one, f(t), n)",
				By(
					tIn,
					comm_monoid.PowIn.Read(comm_ring.MulMonoidOn.Read(ring)),
					ring_homomorphism.RingMapPower.Read(hom)))
			forward := a.Have(
				"f carries a point of S with t inverted into the image of S with f(t) inverted",
				"∀r:A. r ∈ ring_away(R, S, t) ⇒ f(r) ∈ ring_away(T, image(f, S), f(t))",
				Derive(func(b *Argument) {
					r := b.FixAs[A]("r")
					member := b.Assume()
					opened := b.Conjuncts(
						b.Unfolded(member, RingAwayDef),
						"r lies in R",
						"a power of t brings r into S")
					n, inS := b.UnpackAs[Nat](opened[1], "n")
					power := b.TermAs[A]("monoid_pow(R.mul, R.one, t, n)")
					carried := b.Have(
						"f(r) lies in T, and the n-th power of f(t) brings it into the image of S",
						"f(r) ∈ T.carrier ∧ monoid_pow(T.mul, T.one, f(t), n) * f(r) ∈ image(f, S)",
						By(
							opened[0],
							inS,
							powers.At(n),
							ring_homomorphism.MapIn.Read(hom).AsFact().At(r),
							ring_homomorphism.MapMul.Read(hom).AsFact().At(power, r),
							set_image.FunInImage.At(f, S, b.TermAs[A]("monoid_pow(R.mul, R.one, t, n) * r"))))
					b.Show(
						"so f(r) lies in the image of S with f(t) inverted",
						Simp(Fwd(RingAwayDef)),
						By(Normalized, carried))
				}))
			backward := a.Have(
				"a point of the image of S with f(t) inverted is the image of a point of S with t inverted",
				"∀z:B. z ∈ ring_away(T, image(f, S), f(t)) ⇒ z ∈ image(f, ring_away(R, S, t))",
				Derive(func(b *Argument) {
					b.FixAs[B]("z")
					member := b.Assume()
					opened := b.Conjuncts(
						b.Unfolded(member, RingAwayDef),
						"z lies in T",
						"a power of f(t) brings z into the image of S")
					n, inImage := b.UnpackAs[Nat](opened[1], "n")
					power := b.TermAs[A]("monoid_pow(R.mul, R.one, t, n)")
					r, rData := b.ObtainAs[A](
						"z is the image of a point r of R",
						"∃r:A. r ∈ R.carrier ∧ z = f(r)",
						By(opened[0], onto, set_basic.InImage))
					_, sData := b.ObtainAs[A](
						"the n-th power of f(t) times z is the image of a point s of S",
						"∃s:A. s ∈ S ∧ monoid_pow(T.mul, T.one, f(t), n) * z = f(s)",
						By(inImage, set_basic.InImage))
					members := b.Have(
						"s and the n-th power of t times r lie in R",
						"s ∈ R.carrier ∧ monoid_pow(R.mul, R.one, t, n) * r ∈ R.carrier",
						By(
							sData,
							sIn,
							rData,
							powers.At(n),
							set_basic.SubsetDef,
							comm_ring.MulIn.Read(ring).AsFact().At(power, r)))
					equal := b.Have(
						"f carries the n-th power of t times r and s to the same point, so they are equal",
						"monoid_pow(R.mul, R.one, t, n) * r = s",
						By(
							rData,
							sData,
							members,
							powers.At(n),
							oneToOne,
							ring_homomorphism.MapMul.Read(hom).AsFact().At(power, r),
							functions.InjectiveOnDef.At(carrierR, f)))
					inSource := b.Have(
						"so r lies in S with t inverted",
						"r ∈ ring_away(R, S, t)",
						Simp(Fwd(RingAwayDef)),
						By(rData, sData, equal))
					b.Show(
						"and z is its image",
						By(Normalized, rData, inSource, set_image.FunInImage.At(f, source, r)))
				}))
			a.Show(
				"each side holds the other",
				BySets(forward, backward))
		}),
})}
