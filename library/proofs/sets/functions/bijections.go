// bijections.go — bijections between sets. `bijective_on(X, Y, f)` says that
// f maps X one-to-one onto Y; a composite of two bijections is a bijection,
// and the inverse on X of a bijection of X onto Y is a bijection of Y onto
// X. A map that agrees on S with the composite of a bijection of S onto T
// and one of T onto V is a bijection of S onto V.

package functions

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/registry"
)

// BijectiveOnDef — `bijective_on(X, Y, f)`: f maps X one-to-one onto Y. It
// separates the points of X, and the image of X under it is Y. What f does
// off X the predicate does not see.
var BijectiveOnDef = bijectiveOnDefThm{family.Define(registry.DefEntry{
	Name: "BijectiveOnDef",
	Key:  "prop_6bce5ac529458145",
	Deps: []registry.EntryLike{
		InjectiveOnDef,
	},
	Const: "bijective_on",
	Type:  "set(A) → set(B) → (A → B) → bool",
	Equations: []string{
		"∀X:set(A). ∀Y:set(B). ∀f:(A → B). bijective_on(X, Y, f) ⇔ injective_on(X, f) ∧ image(f, X) = Y",
	},
})}

// BijectiveOnComposite — the composite g ∘ f of a bijection f of X onto Y
// and a bijection g of Y onto Z is a bijection of X onto Z: it is the map
// x ↦ g(f(x)), which BijectiveOnCompose makes a bijection.
var BijectiveOnComposite = bijectiveOnCompositeThm{family.Add(registry.ProofEntry{
	Name: "BijectiveOnComposite",
	Key:  "prop_36b4d459d221a4f2",
	Build: family.Theorem(Statement{
		Binders: "∀X:set(A). ∀Y:set(B). ∀Z:set(C). ∀f:(A → B). ∀g:(B → C).",
		Hypotheses: []string{
			"bijective_on(X, Y, f)",
			"bijective_on(Y, Z, g)",
		},
		Conclusion: "bijective_on(X, Z, g ∘ f)",
	}, func(
		a *Argument,
		X *Expr[Set[A]],
		Y *Expr[Set[B]],
		Z *Expr[Set[C]],
		f *Arrow[A, B],
		g *Arrow[B, C],
		fBijective, gBijective Fact,
	) {
		a.Do(Unfold(ComposeApply))
		fParts := a.Have(
			"f separates the points of X and maps X onto Y",
			"injective_on(X, f) ∧ image(f, X) = Y",
			By(fBijective, At(BijectiveOnDef, X, Y, f)))
		gParts := a.Have(
			"g separates the points of Y and maps Y onto Z",
			"injective_on(Y, g) ∧ image(g, Y) = Z",
			By(gBijective, At(BijectiveOnDef, Y, Z, g)))
		composite := a.TermAs[Fun[A, C]]("λx:A. g(f(x))")
		a.Show(
			"x ↦ g(f(x)) separates the points of X and maps X onto Z",
			By(
				fParts,
				gParts,
				BijectiveOnCompose.At(X, Y, Z, f, g, composite),
				At(BijectiveOnDef, X, Z, composite)))
	}),
})}

// BijectiveOnInverse — the inverse on X of a bijection f of X onto Y is a
// bijection of Y onto X: it separates the points of the image of X, which
// is Y, and carries that image back onto X.
var BijectiveOnInverse = bijectiveOnInverseThm{family.Add(registry.ProofEntry{
	Name: "BijectiveOnInverse",
	Key:  "prop_bc7b25ab9343fc8a",
	Build: family.Theorem(Statement{
		Binders: "∀X:set(A). ∀Y:set(B). ∀f:(A → B).",
		Hypotheses: []string{
			"bijective_on(X, Y, f)",
		},
		Conclusion: "bijective_on(Y, X, inverse_on(X, f))",
	}, func(a *Argument, X *Expr[Set[A]], Y *Expr[Set[B]], f *Arrow[A, B], bijective Fact) {
		parts := a.Have(
			"f separates the points of X and maps X onto Y",
			"injective_on(X, f) ∧ image(f, X) = Y",
			By(bijective, At(BijectiveOnDef, X, Y, f)))
		inverse := a.TermAs[Fun[B, A]]("inverse_on(X, f)")
		a.Show(
			"the inverse separates the points of the image of X, which is Y, and maps it onto X",
			By(parts, InverseOnInjective.At(X, f), InverseOnImage.At(X, f), At(BijectiveOnDef, Y, X, inverse)))
	}),
})}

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
