// identity_isomorphisms.go — a natural isomorphism η from the identity
// functor of a category to an endofunctor Ψ, read at its components: each
// η(W) runs from W to Ψ.obj(W) with its inverse back, the two squares of η
// and of its inverse commute, and where η is the identity at an object Ψ
// fixes the object and the inverse is the identity there too.

package category

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/registry"
)

// NaturalIsomorphismFromIdentity — the components of a natural isomorphism
// η from the identity functor to Ψ and their inverses: η(W) runs from W to
// Ψ.obj(W), its inverse back, the two compose to the identities, and the
// squares of η and of the inverses commute with every morphism f and its
// image Ψ.map(f).
var NaturalIsomorphismFromIdentity = naturalIsomorphismFromIdentityThm{family.Add(registry.ProofEntry{
	Name: "NaturalIsomorphismFromIdentity",
	Key:  "prop_cd24f1865131ffd2",
	Build: family.Theorem(Statement{
		Binders:    "∀C:category_ops(A, M). ∀Ψ:functor_ops(A, M, A, M). ∀η:(A → M).",
		Hypotheses: []string{"natural_isomorphism(C, C, identity_functor(C), Ψ, η)"},
		Conclusion: "(∀W:A. " +
			"    W ∈ C.objects ⇒ " +
			"    η(W) ∈ C.morphisms ∧ " +
			"    C.source(η(W)) = W ∧ " +
			"    C.target(η(W)) = Ψ.obj(W) ∧ " +
			"    category_inverse(C, η(W)) ∈ C.morphisms ∧ " +
			"    C.source(category_inverse(C, η(W))) = Ψ.obj(W) ∧ " +
			"    C.target(category_inverse(C, η(W))) = W ∧ " +
			"    C.compose(category_inverse(C, η(W)), η(W)) = C.identity(W) ∧ " +
			"    C.compose(η(W), category_inverse(C, η(W))) = C.identity(Ψ.obj(W))) ∧ " +
			"(∀f:M. f ∈ C.morphisms ⇒ C.compose(Ψ.map(f), η(C.source(f))) = C.compose(η(C.target(f)), f)) ∧ " +
			"(∀f:M. " +
			"    f ∈ C.morphisms ⇒ " +
			"    C.compose(f, category_inverse(C, η(C.source(f)))) = " +
			"    C.compose(category_inverse(C, η(C.target(f))), Ψ.map(f)))",
	}, func(
		a *Argument,
		C *Expr[CategoryOps[A, M]],
		Ψ *Expr[FunctorOps[A, M, A, M]],
		η *Arrow[A, M],
		iso Fact,
	) {
		natural := NaturalIsomorphismTransformation.Read(iso)
		cat := FunctorSourceCategory.Read(NaturalSourceFunctor.Read(natural))
		identity := a.Conjuncts(
			IdentityFunctorApply.At(C),
			"the identity functor fixes the objects",
			"the identity functor fixes the morphisms")
		inverse := NaturalIsomorphismInverse.Read(iso)
		a.Show(
			"the components, their inverses and the two squares",
			SplitConjAll(
				Case(
					"each component and its inverse",
					Derive(func(b *Argument) {
						W := b.FixAs[A]("W")
						object := b.Assume()
						b.Show(
							"η(W) runs from W to Ψ.obj(W) and is an isomorphism",
							By(
								Normalized,
								object,
								identity[0].At(W),
								NaturalComponent.Read(natural).AsFact().At(W),
								NaturalIsomorphismComponent.Read(iso).AsFact().At(W),
								InverseIsomorphism.Read(cat).AsFact().At(b.TermAs[M]("η(W)"))))
					})),
				Case(
					"the square of η at a morphism",
					Derive(func(b *Argument) {
						f := b.FixAs[M]("f")
						morphism := b.Assume()
						b.Show(
							"the identity functor fixes f",
							By(Normalized, morphism, identity[1].At(f), NaturalSquare.Read(natural).AsFact().At(f)))
					})),
				Case(
					"the square of the inverses at a morphism",
					Derive(func(b *Argument) {
						f := b.FixAs[M]("f")
						morphism := b.Assume()
						b.Show(
							"the identity functor fixes f",
							By(
								Normalized,
								morphism,
								identity[1].At(f),
								NaturalSquare.Read(NaturalIsomorphismTransformation.Read(inverse)).AsFact().At(f)))
					}))))
	}),
})}

// NaturalIsomorphismFixedObject — where a natural isomorphism η from the
// identity functor to Ψ is the identity at an object U, Ψ fixes U and the
// inverse of η(U) is the identity of U too: η(U) runs from U to Ψ.obj(U),
// and the inverse of an identity is the identity.
var NaturalIsomorphismFixedObject = naturalIsomorphismFixedObjectThm{family.Add(registry.ProofEntry{
	Name: "NaturalIsomorphismFixedObject",
	Key:  "prop_5833618e5fd56ef0",
	Build: family.Theorem(Statement{
		Binders: "∀C:category_ops(A, M). ∀Ψ:functor_ops(A, M, A, M). ∀η:(A → M). ∀U:A.",
		Hypotheses: []string{
			"natural_isomorphism(C, C, identity_functor(C), Ψ, η)",
			"U ∈ C.objects",
			"η(U) = C.identity(U)",
		},
		Conclusion: "Ψ.obj(U) = U ∧ category_inverse(C, η(U)) = C.identity(U)",
	}, func(
		a *Argument,
		C *Expr[CategoryOps[A, M]],
		Ψ *Expr[FunctorOps[A, M, A, M]],
		η *Arrow[A, M],
		U *Expr[A],
		iso, object, identityAt Fact,
	) {
		cat := FunctorSourceCategory.Read(
			NaturalSourceFunctor.Read(NaturalIsomorphismTransformation.Read(iso)))
		data := a.Conjuncts(
			GroupPremises(object, a.Conjuncts(
				GroupPremises(iso, At(NaturalIsomorphismFromIdentity, C, Ψ, η)),
				"the components and their inverses",
				"the squares of η",
				"the squares of the inverses")[0].At(U)),
			"η(U) is a morphism",
			"its source is U",
			"its target is Ψ.obj(U)",
			"its inverse is a morphism",
			"the source of the inverse is Ψ.obj(U)",
			"the target of the inverse is U",
			"the inverse after η(U) is the identity of U",
			"η(U) after the inverse is the identity of Ψ.obj(U)")
		fixed := a.Have(
			"Ψ fixes U, the target of the identity of U",
			"Ψ.obj(U) = U",
			By(Normalized, object, identityAt, data[2], IdentityMorphism.Read(cat).AsFact().At(U)))
		unit := a.Have(
			"the inverse composed with the identity of its source is the inverse",
			"C.compose(category_inverse(C, η(U)), C.identity(U)) = category_inverse(C, η(U))",
			By(
				Normalized,
				data[3],
				data[4],
				fixed,
				RightUnit.Read(cat).AsFact().At(a.TermAs[M]("category_inverse(C, η(U))"))))
		a.Show(
			"Ψ fixes U and the inverse is the identity",
			SplitConjAll(
				Case(
					"Ψ fixes U",
					By(fixed)),
				Case(
					"the inverse of the identity is the identity",
					By(Normalized, unit, data[6], identityAt))))
	}),
})}
