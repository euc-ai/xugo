// functor_bijections.go — functors bijective on objects and on
// morphisms, read through the inverse maps: every object and morphism of
// the target has its preimage, the composite of two isomorphisms of
// categories is one, a functor one-to-one on objects and on morphisms
// reflects a commuting square, and the image of a family of morphisms
// under a composite functor is the image of its image.

package category

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

// IsomorphismOfCategoriesObjectPreimage — under an isomorphism of
// categories an object of the target has its chosen preimage, an object
// of the source that F carries to it.
var IsomorphismOfCategoriesObjectPreimage = isomorphismOfCategoriesObjectPreimageThm{family.Add(registry.ProofEntry{
	Name: "IsomorphismOfCategoriesObjectPreimage",
	Key:  "prop_2ddbc51abfb61cfe",
	Build: IsomorphismOfCategoriesDef.Law(Statement{
		Binders:    "∀y:B.",
		Hypotheses: []string{"y ∈ D.objects"},
		Conclusion: "inverse_on(C.objects, F.obj, y) ∈ C.objects ∧ " +
			"F.obj(inverse_on(C.objects, F.obj, y)) = y",
	}, func(a *Argument, iso Fact, y *Expr[B], object Fact) {
		f := a.TermAs[Fun[A, B]]("F.obj")
		objects := a.TermAs[Set[A]]("C.objects")
		a.Show(
			"y lies in the image of the objects",
			By(
				object,
				IsomorphismOfCategoriesObjectsOnto.Read(iso),
				functions.InverseOnIn.At(objects, f, y),
				functions.InverseOnRight.At(objects, f, y)))
	}),
})}

// IsomorphismOfCategoriesMorphismPreimage — under an isomorphism of
// categories a morphism of the target has its chosen preimage, a
// morphism of the source that F carries to it, whose ends F carries to
// the ends of the given morphism.
var IsomorphismOfCategoriesMorphismPreimage = isomorphismOfCategoriesMorphismPreimageThm{family.Add(registry.ProofEntry{
	Name: "IsomorphismOfCategoriesMorphismPreimage",
	Key:  "prop_beada67af0c0b499",
	Build: IsomorphismOfCategoriesDef.Law(Statement{
		Binders:    "∀h:N.",
		Hypotheses: []string{"h ∈ D.morphisms"},
		Conclusion: "inverse_on(C.morphisms, F.map, h) ∈ C.morphisms ∧ " +
			"F.map(inverse_on(C.morphisms, F.map, h)) = h ∧ " +
			"F.obj(C.source(inverse_on(C.morphisms, F.map, h))) = D.source(h) ∧ " +
			"F.obj(C.target(inverse_on(C.morphisms, F.map, h))) = D.target(h)",
	}, func(a *Argument, iso Fact, h *Expr[N], morphism Fact) {
		g := a.TermAs[Fun[M, N]]("F.map")
		morphisms := a.TermAs[Set[M]]("C.morphisms")
		back := a.Have(
			"h lies in the image of the morphisms",
			"inverse_on(C.morphisms, F.map, h) ∈ C.morphisms ∧ F.map(inverse_on(C.morphisms, F.map, h)) = h",
			By(
				morphism,
				IsomorphismOfCategoriesMorphismsOnto.Read(iso),
				functions.InverseOnIn.At(morphisms, g, h),
				functions.InverseOnRight.At(morphisms, g, h)))
		a.Show(
			"F carries the ends of the preimage to the ends of h",
			By(
				Normalized,
				back,
				FunctorMapEnds.Read(IsomorphismOfCategoriesFunctor.Read(iso)).AsFact().At(
					a.TermAs[M]("inverse_on(C.morphisms, F.map, h)"))))
	}),
})}

// IsomorphismOfCategoriesCompose — the composite of two isomorphisms of
// categories is one: a composite of functors is a functor, and on
// objects and on morphisms it is the composite of two bijections.
var IsomorphismOfCategoriesCompose = isomorphismOfCategoriesComposeThm{family.Add(registry.ProofEntry{
	Name: "IsomorphismOfCategoriesCompose",
	Key:  "prop_b19f4763c6a94cff",
	Build: family.Theorem(Statement{
		Binders: "∀C:category_ops(A, M). " +
			"∀D:category_ops(B, N). " +
			"∀E:category_ops(U, Z). " +
			"∀F:functor_ops(A, M, B, N). " +
			"∀G:functor_ops(B, N, U, Z).",
		Hypotheses: []string{
			"isomorphism_of_categories(C, D, F)",
			"isomorphism_of_categories(D, E, G)",
		},
		Conclusion: "isomorphism_of_categories(C, E, functor_compose(C, G, F))",
	}, func(
		a *Argument,
		C *Expr[CategoryOps[A, M]],
		D *Expr[CategoryOps[B, N]],
		E *Expr[CategoryOps[U, Z]],
		F *Expr[FunctorOps[A, M, B, N]],
		G *Expr[FunctorOps[B, N, U, Z]],
		first, second Fact,
	) {
		values := a.Conjuncts(
			FunctorComposeApply.At(C, G, F),
			"on objects the composite is G after F",
			"on morphisms the composite is G after F")
		objects := a.Have(
			"on objects the composite is a bijection of the objects of C onto those of E",
			"injective_on(C.objects, functor_compose(C, G, F).obj) ∧ "+
				"image(functor_compose(C, G, F).obj, C.objects) = E.objects",
			By(
				IsomorphismOfCategoriesObjects.Read(first),
				IsomorphismOfCategoriesObjectsOnto.Read(first),
				IsomorphismOfCategoriesObjects.Read(second),
				IsomorphismOfCategoriesObjectsOnto.Read(second),
				values[0],
				At(functions.BijectiveOnCompose,
					a.TermAs[Set[A]]("C.objects"),
					a.TermAs[Set[B]]("D.objects"),
					a.TermAs[Set[U]]("E.objects"),
					a.TermAs[Fun[A, B]]("F.obj"),
					a.TermAs[Fun[B, U]]("G.obj"),
					a.TermAs[Fun[A, U]]("functor_compose(C, G, F).obj"))))
		morphisms := a.Have(
			"on morphisms the composite is a bijection of the morphisms of C onto those of E",
			"injective_on(C.morphisms, functor_compose(C, G, F).map) ∧ "+
				"image(functor_compose(C, G, F).map, C.morphisms) = E.morphisms",
			By(
				IsomorphismOfCategoriesMorphisms.Read(first),
				IsomorphismOfCategoriesMorphismsOnto.Read(first),
				IsomorphismOfCategoriesMorphisms.Read(second),
				IsomorphismOfCategoriesMorphismsOnto.Read(second),
				values[1],
				At(functions.BijectiveOnCompose,
					a.TermAs[Set[M]]("C.morphisms"),
					a.TermAs[Set[N]]("D.morphisms"),
					a.TermAs[Set[Z]]("E.morphisms"),
					a.TermAs[Fun[M, N]]("F.map"),
					a.TermAs[Fun[N, Z]]("G.map"),
					a.TermAs[Fun[M, Z]]("functor_compose(C, G, F).map"))))
		a.Show(
			"the composite functor is bijective on objects and on morphisms",
			IsomorphismOfCategoriesDef.Intro(By(
				objects,
				morphisms,
				FunctorComposeFunctor.At(C, D, E, F, G),
				IsomorphismOfCategoriesFunctor.Read(first),
				IsomorphismOfCategoriesFunctor.Read(second))))
	}),
})}

// FunctorReflectsSquare — a functor one-to-one on objects and on
// morphisms reflects a commuting square: when the images of f, g and of
// f₀, g₀ are composable, the two legs g, g₀ have one source in the image
// and the composites agree there, then g, f are composable, g and g₀ have
// one source, and f ∘ g = f₀ ∘ g₀.
var FunctorReflectsSquare = functorReflectsSquareThm{family.Add(registry.ProofEntry{
	Name: "FunctorReflectsSquare",
	Key:  "prop_6cb79200c1d9ca04",
	Build: family.Theorem(Statement{
		Binders: "∀C:category_ops(A, M). " +
			"∀D:category_ops(B, N). " +
			"∀F:functor_ops(A, M, B, N). " +
			"∀f g f₀ g₀:M.",
		Hypotheses: []string{
			"functor(C, D, F)",
			"injective_on(C.objects, F.obj)",
			"injective_on(C.morphisms, F.map)",
			"f ∈ C.morphisms",
			"g ∈ C.morphisms",
			"f₀ ∈ C.morphisms",
			"g₀ ∈ C.morphisms",
			"D.target(F.map(g)) = D.source(F.map(f))",
			"D.target(F.map(g₀)) = D.source(F.map(f₀))",
			"D.source(F.map(g)) = D.source(F.map(g₀))",
			"D.compose(F.map(f), F.map(g)) = D.compose(F.map(f₀), F.map(g₀))",
		},
		Conclusion: "C.target(g) = C.source(f) ∧ " +
			"C.source(g) = C.source(g₀) ∧ " +
			"C.compose(f, g) = C.compose(f₀, g₀)",
	}, func(
		a *Argument,
		C *Expr[CategoryOps[A, M]],
		D *Expr[CategoryOps[B, N]],
		F *Expr[FunctorOps[A, M, B, N]],
		f, g, f0, g0 *Expr[M],
		functor, objects, morphisms Fact,
		fIn, gIn, f0In, g0In, composable, composable0, sources, square Fact,
	) {
		category := FunctorSourceCategory.Read(functor)
		ends := MorphismEnds.Read(category).AsFact()
		mapped := FunctorMapEnds.Read(functor).AsFact()
		sameObject := a.Unfolded(objects, functions.InjectiveOnDef)
		composite := CompositeMorphism.Read(category).AsFact()
		preserves := FunctorPreservesComposite.Read(functor).AsFact()
		first := a.Have(
			"g and f are composable",
			"C.target(g) = C.source(f)",
			By(
				fIn,
				gIn,
				composable,
				ends.At(f),
				ends.At(g),
				mapped.At(f),
				mapped.At(g),
				sameObject.At(a.TermAs[A]("C.target(g)"), a.TermAs[A]("C.source(f)"))))
		second := a.Have(
			"g₀ and f₀ are composable",
			"C.target(g₀) = C.source(f₀)",
			By(
				f0In,
				g0In,
				composable0,
				ends.At(f0),
				ends.At(g0),
				mapped.At(f0),
				mapped.At(g0),
				sameObject.At(a.TermAs[A]("C.target(g₀)"), a.TermAs[A]("C.source(f₀)"))))
		source := a.Have(
			"g and g₀ have one source",
			"C.source(g) = C.source(g₀)",
			By(
				gIn,
				g0In,
				sources,
				ends.At(g),
				ends.At(g0),
				mapped.At(g),
				mapped.At(g0),
				sameObject.At(a.TermAs[A]("C.source(g)"), a.TermAs[A]("C.source(g₀)"))))
		a.Show(
			"F carries the two composites to one morphism, and is one-to-one on morphisms",
			By(
				first,
				source,
				fIn,
				gIn,
				f0In,
				g0In,
				square,
				second,
				composite.At(g, f),
				composite.At(g0, f0),
				preserves.At(g, f),
				preserves.At(g0, f0),
				a.Unfolded(morphisms, functions.InjectiveOnDef).At(
					a.TermAs[M]("C.compose(f, g)"), a.TermAs[M]("C.compose(f₀, g₀)"))))
	}),
})}

// FunctorComposeImage — on a family of morphisms of C the composite of
// two functors maps the family to the image under the second of its
// image under the first.
var FunctorComposeImage = functorComposeImageThm{family.Add(registry.ProofEntry{
	Name: "FunctorComposeImage",
	Key:  "prop_545272af7e31ff2",
	Build: family.Theorem(Statement{
		Binders: "∀C:category_ops(A, M). " +
			"∀F:functor_ops(A, M, B, N). " +
			"∀G:functor_ops(B, N, U, Z). " +
			"∀S:set(M).",
		Hypotheses: []string{"S ⊆ C.morphisms"},
		Conclusion: "image(functor_compose(C, G, F).map, S) = image(G.map, image(F.map, S))",
	}, func(
		a *Argument,
		C *Expr[CategoryOps[A, M]],
		F *Expr[FunctorOps[A, M, B, N]],
		G *Expr[FunctorOps[B, N, U, Z]],
		S *Expr[Set[M]],
		inside Fact,
	) {
		values := a.Conjuncts(
			FunctorComposeApply.At(C, G, F),
			"on objects the composite is G after F",
			"on morphisms the composite is G after F")
		agree := a.Have(
			"on the family the composite functor agrees with the composite of the two maps",
			"∀f:M. f ∈ S ⇒ functor_compose(C, G, F).map(f) = (G.map ∘ F.map)(f)",
			Derive(func(b *Argument) {
				f := b.FixAs[M]("f")
				b.Show(
					"f is a morphism of C",
					By(
						b.Assume(),
						b.Unfolded(inside, set_basic.SubsetDef).At(f),
						values[1].At(f),
						functions.ComposeApply.At(b.TermAs[Fun[N, Z]]("G.map"), b.TermAs[Fun[M, N]]("F.map"))))
			}))
		a.Show(
			"the image under the composite is the iterated image",
			By(
				agree,
				set_image.ImageCongruence.At(
					a.TermAs[Fun[M, Z]]("functor_compose(C, G, F).map"), a.TermAs[Fun[M, Z]]("G.map ∘ F.map"), S),
				set_image.ImageCompose.At(a.TermAs[Fun[N, Z]]("G.map"), a.TermAs[Fun[M, N]]("F.map"), S)))
	}),
})}
