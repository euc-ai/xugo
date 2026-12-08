// image_coset.go — a homomorphism carries a left coset to a left coset: the
// image of u·N is f(u) times the image of N.

package quotient_group

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

// ImageLeftCoset — a homomorphism f carries the left coset u·N of a part N of
// its source to the left coset of f(u) by the image of N: f(u·y) is
// f(u)·f(y) for y in N, and the two ways round that square take N to one set
// (ImageSquare).
var ImageLeftCoset = imageLeftCosetThm{family.Add(registry.ProofEntry{
	Name: "ImageLeftCoset",
	Key:  "prop_42961ea2e680c4fd",
	Build: group_homomorphism.GroupHomomorphism.Law(
		Statement{
			Binders: "∀N:set(A). ∀u:A.",
			Hypotheses: []string{
				"N ⊆ G.carrier",
				"u ∈ G.carrier",
			},
			Conclusion: "image(f, left_coset(u, N)) = left_coset(f(u), image(f, N))",
		},
		func(
			a *Argument,
			hom group_homomorphism.GroupHomomorphismFact[on.G, on.H],
			N *Expr[Set[A]],
			u *Expr[A],
			inSource, uIn Fact,
		) {
			square := a.Have(
				"f carries u·y to f(u)·f(y) for y in N",
				"∀y:A. y ∈ N ⇒ f(u * y) = f(u) * f(y)",
				Derive(func(b *Argument) {
					b.FixAs[A]("y")
					yInN := b.Assume()
					yIn := b.Have(
						"y lies in the source carrier",
						"y ∈ G.carrier",
						BySets(inSource, yInN))
					b.Show(
						"f is multiplicative on the source carrier",
						By(uIn, yIn, group_homomorphism.MapMul.Read(hom)))
				}))
			a.Show(
				"both cosets are images of N, and the square commutes on N",
				Simp(Fwd(group.LeftCosetDef)),
				By(square, set_image.ImageSquare))
		}),
})}
