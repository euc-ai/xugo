// bijections.go — composing bijections between sets: a map that agrees
// on S with the composite of a bijection of S onto T and one of T onto V
// is a bijection of S onto V.

package functions

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/registry"
)

// BijectiveOnCompose — a map h that agrees on S with g ∘ f, for f a
// bijection of S onto T and g one of T onto V, is a bijection of S onto
// V: two points of S with one value under h have one value under f,
// since g separates the points of T, and so are one point; and the image
// of S under h is the image under g of the image of S under f.
var BijectiveOnCompose = bijectiveOnComposeThm{family.Add(registry.ProofEntry{
	Name: "BijectiveOnCompose",
	Key:  "prop_fd1dfc021ba07473",
	Build: family.Theorem(Statement{
		Binders: "∀S:set(A). ∀T:set(B). ∀V:set(C). ∀f:(A → B). ∀g:(B → C). ∀h:(A → C).",
		Hypotheses: []string{
			"injective_on(S, f)",
			"image(f, S) = T",
			"injective_on(T, g)",
			"image(g, T) = V",
			"∀x:A. x ∈ S ⇒ h(x) = g(f(x))",
		},
		Conclusion: "injective_on(S, h) ∧ image(h, S) = V",
	}, func(
		a *Argument,
		S *Expr[Set[A]],
		T *Expr[Set[B]],
		V *Expr[Set[C]],
		f *Arrow[A, B],
		g *Arrow[B, C],
		h *Arrow[A, C],
		fOneToOne, fOnto, gOneToOne, gOnto, values Fact,
	) {
		into := a.Have(
			"f carries S into T",
			"∀x:A. x ∈ S ⇒ f(x) ∈ T",
			BySets(fOnto))
		a.Show(
			"h separates the points of S and maps S onto V",
			SplitConjAll(
				Case(
					"two points of S with one value under h are one point",
					Simp(Fwd(InjectiveOnDef)),
					Derive(func(b *Argument) {
						x, y := b.FixAs[A]("x"), b.FixAs[A]("y")
						b.Show(
							"g separates f(x) and f(y), and f separates x and y",
							By(
								Normalized,
								b.Assume(),
								values.At(x),
								values.At(y),
								into.At(x),
								into.At(y),
								b.Unfolded(fOneToOne, InjectiveOnDef).At(x, y),
								b.Unfolded(gOneToOne, InjectiveOnDef).At(f.Apply(x), f.Apply(y))))
					})),
				Case(
					"the image of S under h is the image under g of the image of S under f",
					BySets(values, fOnto, gOnto))))
	}),
})}
