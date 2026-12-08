// natural_transformations.go — natural transformations between two
// functors, natural isomorphisms, and isomorphisms of categories.
//
// A natural transformation from F to G, two functors from C to D, is a
// family of morphisms of D indexed by the objects of C, the component at
// x running from F.obj(x) to G.obj(x), with which the images of every
// morphism commute; it is a natural isomorphism when every component is
// an isomorphism, and the inverse components are then a natural
// isomorphism from G back to F. An isomorphism of categories is a functor
// bijective on objects and on morphisms; the inverse maps are a functor
// back, an isomorphism of categories again.

package category

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/registry"
)

// ---------------------------------------------------------------------------
// Natural transformations
// ---------------------------------------------------------------------------

// NaturalTransformationDef — `natural_transformation(C, D, F, G, η)`: F
// and G are functors from C to D, the component η(x) at an object x is a
// morphism of D from F.obj(x) to G.obj(x), and for every morphism f of C
// the square G.map(f) ∘ η(source f) = η(target f) ∘ F.map(f) commutes.
var NaturalTransformationDef = naturalTransformationDefThm{family.DefineStructure(registry.DefEntry{
	Name:    "NaturalTransformationDef",
	Key:     "prop_fa10da94341b9022",
	Const:   "natural_transformation",
	Subject: "η",
	Type: "category_ops(A, M) → " +
		"category_ops(B, N) → " +
		"functor_ops(A, M, B, N) → " +
		"functor_ops(A, M, B, N) → " +
		"(A → N) → " +
		"bool",
	Equations: []string{
		"∀C:category_ops(A, M). ∀D:category_ops(B, N). ∀F G:functor_ops(A, M, B, N). ∀η:(A → N). " +
			"    natural_transformation(C, D, F, G, η) ⇔ " +
			"    functor(C, D, F) ∧ " +
			"    functor(C, D, G) ∧ " +
			"    (∀x:A. " +
			"        x ∈ C.objects ⇒ " +
			"        η(x) ∈ D.morphisms ∧ D.source(η(x)) = F.obj(x) ∧ D.target(η(x)) = G.obj(x)) ∧ " +
			"    (∀f:M. " +
			"        f ∈ C.morphisms ⇒ " +
			"        D.compose(G.map(f), η(C.source(f))) = D.compose(η(C.target(f)), F.map(f)))",
	},
	Deps: []registry.EntryLike{FunctorDef},
	Reading: "The components are a map from the objects of C to the morphisms of D; " +
		"what it does off the objects is not read. A natural transformation from the identity " +
		"functor of C to an endofunctor Ψ is the case D = C, F = identity_functor(C), G = Ψ.",
})}

// NaturalSourceFunctor — the source of a natural transformation is a
// functor.
var NaturalSourceFunctor = naturalSourceFunctorThm{family.Add(registry.ProofEntry{
	Name:  "NaturalSourceFunctor",
	Key:   "prop_c5c31de92d7dc4a3",
	Build: NaturalTransformationDef.Axiom("functor(C, D, F)"),
})}

// NaturalTargetFunctor — the target of a natural transformation is a
// functor.
var NaturalTargetFunctor = naturalTargetFunctorThm{family.Add(registry.ProofEntry{
	Name:  "NaturalTargetFunctor",
	Key:   "prop_a511ef40ac753bbc",
	Build: NaturalTransformationDef.Axiom("functor(C, D, G)"),
})}

// NaturalComponent — the component at an object x is a morphism from
// F.obj(x) to G.obj(x).
var NaturalComponent = naturalComponentThm{family.Add(registry.ProofEntry{
	Name: "NaturalComponent",
	Key:  "prop_d78a36eeed24f868",
	Build: NaturalTransformationDef.Axiom(Statement{
		Binders:    "∀x:A.",
		Hypotheses: []string{"x ∈ C.objects"},
		Conclusion: "η(x) ∈ D.morphisms ∧ D.source(η(x)) = F.obj(x) ∧ D.target(η(x)) = G.obj(x)",
	}),
})}

// NaturalSquare — the naturality square of a morphism commutes.
var NaturalSquare = naturalSquareThm{family.Add(registry.ProofEntry{
	Name: "NaturalSquare",
	Key:  "prop_d966aac7b75eed57",
	Build: NaturalTransformationDef.Axiom(Statement{
		Binders:    "∀f:M.",
		Hypotheses: []string{"f ∈ C.morphisms"},
		Conclusion: "D.compose(G.map(f), η(C.source(f))) = D.compose(η(C.target(f)), F.map(f))",
	}),
})}

// NaturalIsomorphismDef — `natural_isomorphism(C, D, F, G, η)`: a natural
// transformation from F to G whose every component is an isomorphism.
var NaturalIsomorphismDef = naturalIsomorphismDefThm{family.DefineStructure(registry.DefEntry{
	Name:    "NaturalIsomorphismDef",
	Key:     "prop_bb555de340e1fa19",
	Const:   "natural_isomorphism",
	Subject: "η",
	Type: "category_ops(A, M) → " +
		"category_ops(B, N) → " +
		"functor_ops(A, M, B, N) → " +
		"functor_ops(A, M, B, N) → " +
		"(A → N) → " +
		"bool",
	Equations: []string{
		"∀C:category_ops(A, M). ∀D:category_ops(B, N). ∀F G:functor_ops(A, M, B, N). ∀η:(A → N). " +
			"    natural_isomorphism(C, D, F, G, η) ⇔ " +
			"    natural_transformation(C, D, F, G, η) ∧ (∀x:A. x ∈ C.objects ⇒ category_isomorphism(D, η(x)))",
	},
	Deps: []registry.EntryLike{NaturalTransformationDef, CategoryIsomorphismDef},
})}

// NaturalIsomorphismTransformation — a natural isomorphism is a natural
// transformation.
var NaturalIsomorphismTransformation = naturalIsomorphismTransformationThm{family.Add(registry.ProofEntry{
	Name:  "NaturalIsomorphismTransformation",
	Key:   "prop_b61091d36377a8f8",
	Build: NaturalIsomorphismDef.Axiom("natural_transformation(C, D, F, G, η)"),
})}

// NaturalIsomorphismComponent — each component of a natural isomorphism
// is an isomorphism.
var NaturalIsomorphismComponent = naturalIsomorphismComponentThm{family.Add(registry.ProofEntry{
	Name: "NaturalIsomorphismComponent",
	Key:  "prop_7ad5c514b5d752e8",
	Build: NaturalIsomorphismDef.Axiom(Statement{
		Binders:    "∀x:A.",
		Hypotheses: []string{"x ∈ C.objects"},
		Conclusion: "category_isomorphism(D, η(x))",
	}),
})}

// NaturalIsomorphismInverse — the inverse components of a natural
// isomorphism from F to G are a natural isomorphism from G to F: around
// the square of η at a morphism the inverses at its two ends cancel.
var NaturalIsomorphismInverse = naturalIsomorphismInverseThm{family.Add(registry.ProofEntry{
	Name: "NaturalIsomorphismInverse",
	Key:  "prop_19810d4ecc8aeda6",
	Build: NaturalIsomorphismDef.Law(Statement{
		Conclusion: "natural_isomorphism(C, D, G, F, λx:A. category_inverse(D, η(x)))",
	}, func(a *Argument, iso Fact) {
		natural := NaturalIsomorphismTransformation.Read(iso)
		functorF := NaturalSourceFunctor.Read(natural)
		functorG := NaturalTargetFunctor.Read(natural)
		cat := FunctorTargetCategory.Read(functorF)
		D := a.TermAs[CategoryOps[B, N]]("D")
		inverse := a.Have(
			"the inverse component at an object runs from G.obj(x) to F.obj(x) and is an isomorphism",
			Statement{
				Binders:    "∀x:A.",
				Hypotheses: []string{"x ∈ C.objects"},
				Conclusion: "category_inverse(D, η(x)) ∈ D.morphisms ∧ " +
					"D.source(category_inverse(D, η(x))) = G.obj(x) ∧ " +
					"D.target(category_inverse(D, η(x))) = F.obj(x) ∧ " +
					"category_isomorphism(D, category_inverse(D, η(x)))",
			},
			Derive(func(b *Argument) {
				x := b.FixAs[A]("x")
				object := b.Assume()
				b.Show(
					"the chosen inverse of η(x) exchanges its ends",
					By(
						Normalized,
						object,
						NaturalComponent.Read(natural).AsFact().At(x),
						NaturalIsomorphismComponent.Read(iso).AsFact().At(x),
						InverseIsomorphism.Read(cat).AsFact().At(b.TermAs[N]("η(x)"))))
			}))
		square := a.Have(
			"the inverse components commute with the images of a morphism",
			Statement{
				Binders:    "∀f:M.",
				Hypotheses: []string{"f ∈ C.morphisms"},
				Conclusion: "D.compose(F.map(f), category_inverse(D, η(C.source(f)))) = " +
					"D.compose(category_inverse(D, η(C.target(f))), G.map(f))",
			},
			Derive(func(b *Argument) {
				f := b.FixAs[M]("f")
				morphism := b.Assume()
				U, V := b.TermAs[A]("C.source(f)"), b.TermAs[A]("C.target(f)")
				FU, FV := b.TermAs[B]("F.obj(C.source(f))"), b.TermAs[B]("F.obj(C.target(f))")
				GU, GV := b.TermAs[B]("G.obj(C.source(f))"), b.TermAs[B]("G.obj(C.target(f))")
				ηU, ηV := b.TermAs[N]("η(C.source(f))"), b.TermAs[N]("η(C.target(f))")
				ξU := b.TermAs[N]("category_inverse(D, η(C.source(f)))")
				Ff, Gf := b.TermAs[N]("F.map(f)"), b.TermAs[N]("G.map(f)")
				ends := MorphismEnds.Read(FunctorSourceCategory.Read(functorF)).AsFact().At(f)
				homs := b.Have(
					"the four sides of the square lie in their hom sets, and the inverse of η at the source too",
					"η(C.source(f)) ∈ category_hom(D, F.obj(C.source(f)), G.obj(C.source(f))) ∧ "+
						"η(C.target(f)) ∈ category_hom(D, F.obj(C.target(f)), G.obj(C.target(f))) ∧ "+
						"F.map(f) ∈ category_hom(D, F.obj(C.source(f)), F.obj(C.target(f))) ∧ "+
						"G.map(f) ∈ category_hom(D, G.obj(C.source(f)), G.obj(C.target(f))) ∧ "+
						"category_inverse(D, η(C.source(f))) ∈ category_hom(D, G.obj(C.source(f)), F.obj(C.source(f)))",
					BySets(
						morphism,
						ends,
						NaturalComponent.Read(natural).AsFact().At(U),
						NaturalComponent.Read(natural).AsFact().At(V),
						inverse.At(U),
						FunctorMapInHom.Read(functorF).AsFact().At(f),
						FunctorMapInHom.Read(functorG).AsFact().At(f),
						CategoryHomDef.At(D, FU, GU),
						CategoryHomDef.At(D, FV, GV),
						CategoryHomDef.At(D, GU, FU)))
				isos := b.Have(
					"η is an isomorphism at both ends of f",
					"category_isomorphism(D, η(C.source(f))) ∧ category_isomorphism(D, η(C.target(f)))",
					By(
						morphism,
						ends,
						NaturalIsomorphismComponent.Read(iso).AsFact().At(U),
						NaturalIsomorphismComponent.Read(iso).AsFact().At(V)))
				b.Show(
					"η(V)⁻¹ ∘ η(V) and η(U) ∘ η(U)⁻¹ cancel around the square of η",
					CalcEq(
						Leg(
							b.TermAs[N]("D.compose(category_inverse(D, η(C.target(f))), "+
								"    D.compose(η(C.target(f)), D.compose(F.map(f), category_inverse(D, η(C.source(f))))))"),
							"η(V)⁻¹ ∘ η(V) cancels on the left",
							By(
								homs,
								isos,
								ComposeHom.Read(cat).AsFact().At(GU, FU, FV, ξU, Ff),
								CancelInverseLeft.Read(cat).AsFact().At(
									GU, FV, GV, b.TermAs[N]("D.compose(F.map(f), category_inverse(D, η(C.source(f))))"), ηV))),
						Leg(
							b.TermAs[N]("D.compose(category_inverse(D, η(C.target(f))), "+
								"    D.compose(D.compose(η(C.target(f)), F.map(f)), category_inverse(D, η(C.source(f)))))"),
							"reassociate",
							By(homs, AssocHom.Read(cat).AsFact().At(GU, FU, FV, GV, ξU, Ff, ηV))),
						Leg(
							b.TermAs[N]("D.compose(category_inverse(D, η(C.target(f))), "+
								"    D.compose(D.compose(G.map(f), η(C.source(f))), category_inverse(D, η(C.source(f)))))"),
							"the square of η at f",
							By(morphism, NaturalSquare.Read(natural).AsFact().At(f))),
						FinalLeg(
							"η(U) ∘ η(U)⁻¹ cancels on the right",
							By(homs, isos, CancelInverseRight.Read(cat).AsFact().At(FU, GU, GV, Gf, ηU)))))
			}))
		a.Show(
			"the inverse components are natural from G to F, and isomorphisms",
			NaturalIsomorphismDef.Intro(
				Case(
					"the inverse components are a natural transformation from G to F",
					NaturalTransformationDef.Intro(By(functorG, functorF, inverse, square))),
				Case(
					"each inverse component is an isomorphism",
					By(inverse))))
	}),
})}

// ---------------------------------------------------------------------------
// Isomorphisms of categories
// ---------------------------------------------------------------------------

// IsomorphismOfCategoriesDef — `isomorphism_of_categories(C, D, F)`: F is
// a functor from C to D, bijective from the objects of C onto those of D
// and from the morphisms of C onto those of D.
var IsomorphismOfCategoriesDef = isomorphismOfCategoriesDefThm{family.DefineStructure(registry.DefEntry{
	Name:    "IsomorphismOfCategoriesDef",
	Key:     "prop_2d76969fe9175f54",
	Const:   "isomorphism_of_categories",
	Subject: "F",
	Type:    "category_ops(A, M) → category_ops(B, N) → functor_ops(A, M, B, N) → bool",
	Equations: []string{
		"∀C:category_ops(A, M). ∀D:category_ops(B, N). ∀F:functor_ops(A, M, B, N). " +
			"    isomorphism_of_categories(C, D, F) ⇔ " +
			"    functor(C, D, F) ∧ " +
			"    injective_on(C.objects, F.obj) ∧ " +
			"    image(F.obj, C.objects) = D.objects ∧ " +
			"    injective_on(C.morphisms, F.map) ∧ " +
			"    image(F.map, C.morphisms) = D.morphisms",
	},
	Deps: []registry.EntryLike{FunctorDef},
	Reading: "Bijective on morphisms outright, which on a functor is bijective on each hom set " +
		"once it is bijective on objects. The inverse maps are a functor (IsomorphismOfCategoriesInverse).",
})}

// IsomorphismOfCategoriesFunctor — an isomorphism of categories is a
// functor.
var IsomorphismOfCategoriesFunctor = isomorphismOfCategoriesFunctorThm{family.Add(registry.ProofEntry{
	Name:  "IsomorphismOfCategoriesFunctor",
	Key:   "prop_3bf3c7315615756",
	Build: IsomorphismOfCategoriesDef.Axiom("functor(C, D, F)"),
})}

// IsomorphismOfCategoriesObjects — an isomorphism of categories is
// one-to-one on objects.
var IsomorphismOfCategoriesObjects = isomorphismOfCategoriesObjectsThm{family.Add(registry.ProofEntry{
	Name:  "IsomorphismOfCategoriesObjects",
	Key:   "prop_a718077895a450b1",
	Build: IsomorphismOfCategoriesDef.Axiom("injective_on(C.objects, F.obj)"),
})}

// IsomorphismOfCategoriesObjectsOnto — an isomorphism of categories maps
// the objects onto the objects.
var IsomorphismOfCategoriesObjectsOnto = isomorphismOfCategoriesObjectsOntoThm{family.Add(registry.ProofEntry{
	Name:  "IsomorphismOfCategoriesObjectsOnto",
	Key:   "prop_86c3d3e72986873e",
	Build: IsomorphismOfCategoriesDef.Axiom("image(F.obj, C.objects) = D.objects"),
})}

// IsomorphismOfCategoriesMorphisms — an isomorphism of categories is
// one-to-one on morphisms.
var IsomorphismOfCategoriesMorphisms = isomorphismOfCategoriesMorphismsThm{family.Add(registry.ProofEntry{
	Name:  "IsomorphismOfCategoriesMorphisms",
	Key:   "prop_2b58815759bd3681",
	Build: IsomorphismOfCategoriesDef.Axiom("injective_on(C.morphisms, F.map)"),
})}

// IsomorphismOfCategoriesMorphismsOnto — an isomorphism of categories
// maps the morphisms onto the morphisms.
var IsomorphismOfCategoriesMorphismsOnto = isomorphismOfCategoriesMorphismsOntoThm{family.Add(registry.ProofEntry{
	Name:  "IsomorphismOfCategoriesMorphismsOnto",
	Key:   "prop_c92046be80831eff",
	Build: IsomorphismOfCategoriesDef.Axiom("image(F.map, C.morphisms) = D.morphisms"),
})}

// IsomorphismOfCategoriesInverse — the inverse maps of an isomorphism of
// categories are an isomorphism of categories back: the functor laws of F,
// read at the preimages and undone by the left inverse, are theirs.
var IsomorphismOfCategoriesInverse = isomorphismOfCategoriesInverseThm{family.Add(registry.ProofEntry{
	Name: "IsomorphismOfCategoriesInverse",
	Key:  "prop_95d0619bd50ef5a7",
	Build: IsomorphismOfCategoriesDef.Law(Statement{
		Conclusion: "isomorphism_of_categories(D, C, «inverse»)",
		Abbrev: Abbrev{
			{Name: "inverse", Text: "mk_functor(inverse_on(C.objects, F.obj), inverse_on(C.morphisms, F.map))"},
		},
	}, func(a *Argument, iso Fact) {
		functor := IsomorphismOfCategoriesFunctor.Read(iso)
		objInj := IsomorphismOfCategoriesObjects.Read(iso)
		objOnto := IsomorphismOfCategoriesObjectsOnto.Read(iso)
		mapInj := IsomorphismOfCategoriesMorphisms.Read(iso)
		mapOnto := IsomorphismOfCategoriesMorphismsOnto.Read(iso)
		f := a.TermAs[Fun[A, B]]("F.obj")
		objects := a.TermAs[Set[A]]("C.objects")
		g := a.TermAs[Fun[M, N]]("F.map")
		morphisms := a.TermAs[Set[M]]("C.morphisms")
		cat := FunctorSourceCategory.Read(functor).AsFact()
		catD := FunctorTargetCategory.Read(functor).AsFact()
		objectsBack := a.Have(
			"an object of D has its preimage, an object of C that F carries to it",
			Statement{
				Binders:    "∀V:B.",
				Hypotheses: []string{"V ∈ D.objects"},
				Conclusion: "inverse_on(C.objects, F.obj, V) ∈ C.objects ∧ " +
					"F.obj(inverse_on(C.objects, F.obj, V)) = V",
			},
			Derive(func(b *Argument) {
				V := b.FixAs[B]("V")
				member := b.Assume()
				b.Show(
					"V lies in the image of the objects",
					By(
						member,
						objOnto,
						functions.InverseOnIn.At(objects, f, V),
						functions.InverseOnRight.At(objects, f, V)))
			}))
		morphismsBack := a.Have(
			"a morphism of D has its preimage, a morphism of C that F carries to it",
			Statement{
				Binders:    "∀h:N.",
				Hypotheses: []string{"h ∈ D.morphisms"},
				Conclusion: "inverse_on(C.morphisms, F.map, h) ∈ C.morphisms ∧ " +
					"F.map(inverse_on(C.morphisms, F.map, h)) = h",
			},
			Derive(func(b *Argument) {
				h := b.FixAs[N]("h")
				member := b.Assume()
				b.Show(
					"h lies in the image of the morphisms",
					By(
						member,
						mapOnto,
						functions.InverseOnIn.At(morphisms, g, h),
						functions.InverseOnRight.At(morphisms, g, h)))
			}))
		ends := a.Have(
			"the preimage of a morphism runs between the preimages of its ends",
			Statement{
				Binders:    "∀h:N.",
				Hypotheses: []string{"h ∈ D.morphisms"},
				Conclusion: "C.source(inverse_on(C.morphisms, F.map, h)) = " +
					"inverse_on(C.objects, F.obj, D.source(h)) ∧ " +
					"C.target(inverse_on(C.morphisms, F.map, h)) = inverse_on(C.objects, F.obj, D.target(h))",
			},
			Derive(func(b *Argument) {
				h := b.FixAs[N]("h")
				member := b.Assume()
				v := b.TermAs[M]("inverse_on(C.morphisms, F.map, h)")
				back := b.Have(
					"the preimage of h is a morphism that F carries to h",
					"inverse_on(C.morphisms, F.map, h) ∈ C.morphisms ∧ F.map(inverse_on(C.morphisms, F.map, h)) = h",
					By(member, morphismsBack.At(h)))
				imageEnds := b.Have(
					"F carries the ends of the preimage to the ends of h",
					"D.source(h) = F.obj(C.source(inverse_on(C.morphisms, F.map, h))) ∧ "+
						"D.target(h) = F.obj(C.target(inverse_on(C.morphisms, F.map, h)))",
					By(Normalized, back, FunctorMapEnds.Read(functor).AsFact().At(v)))
				b.Show(
					"the left inverse undoes F on the two ends",
					By(
						back,
						imageEnds,
						objInj,
						MorphismEnds.Read(cat).AsFact().At(v),
						functions.InverseOnLeft.At(objects, f, b.TermAs[A]("C.source(inverse_on(C.morphisms, F.map, h))")),
						functions.InverseOnLeft.At(objects, f, b.TermAs[A]("C.target(inverse_on(C.morphisms, F.map, h))"))))
			}))
		identities := a.Have(
			"the preimage of an identity is the identity at the preimage",
			Statement{
				Binders:    "∀V:B.",
				Hypotheses: []string{"V ∈ D.objects"},
				Conclusion: "inverse_on(C.morphisms, F.map, D.identity(V)) = " +
					"C.identity(inverse_on(C.objects, F.obj, V))",
			},
			Derive(func(b *Argument) {
				V := b.FixAs[B]("V")
				member := b.Assume()
				W := b.TermAs[A]("inverse_on(C.objects, F.obj, V)")
				back := b.Have(
					"V has an object preimage",
					"inverse_on(C.objects, F.obj, V) ∈ C.objects ∧ F.obj(inverse_on(C.objects, F.obj, V)) = V",
					By(member, objectsBack.At(V)))
				b.Show(
					"F carries the identity at the preimage to the identity at V, and the left inverse undoes F",
					By(
						back,
						mapInj,
						FunctorPreservesIdentity.Read(functor).AsFact().At(W),
						IdentityMorphism.Read(cat).AsFact().At(W),
						functions.InverseOnLeft.At(
							morphisms, g, b.TermAs[M]("C.identity(inverse_on(C.objects, F.obj, V))"))))
			}))
		composites := a.Have(
			"the preimage of a composite is the composite of the preimages",
			Statement{
				Binders: "∀u v:N.",
				Hypotheses: []string{
					"u ∈ D.morphisms",
					"v ∈ D.morphisms",
					"D.target(u) = D.source(v)",
				},
				Conclusion: "inverse_on(C.morphisms, F.map, D.compose(v, u)) = " +
					"C.compose(inverse_on(C.morphisms, F.map, v), inverse_on(C.morphisms, F.map, u))",
			},
			Derive(func(b *Argument) {
				u, v := b.FixAs[N]("u"), b.FixAs[N]("v")
				guards := b.Assume()
				x, y :=
					b.TermAs[M]("inverse_on(C.morphisms, F.map, u)"), b.TermAs[M]("inverse_on(C.morphisms, F.map, v)")
				pair := b.Have(
					"the preimages are composable morphisms that F carries to u and v",
					"inverse_on(C.morphisms, F.map, u) ∈ C.morphisms ∧ "+
						"inverse_on(C.morphisms, F.map, v) ∈ C.morphisms ∧ "+
						"F.map(inverse_on(C.morphisms, F.map, u)) = u ∧ "+
						"F.map(inverse_on(C.morphisms, F.map, v)) = v ∧ "+
						"C.target(inverse_on(C.morphisms, F.map, u)) = C.source(inverse_on(C.morphisms, F.map, v))",
					By(guards, morphismsBack.At(u), morphismsBack.At(v), ends.At(u), ends.At(v)))
				b.Show(
					"F carries the composite of the preimages to the "+
						"composite of u and v, and the left inverse undoes F",
					By(
						pair,
						mapInj,
						FunctorPreservesComposite.Read(functor).AsFact().At(x, y),
						CompositeMorphism.Read(cat).AsFact().At(x, y),
						functions.InverseOnLeft.At(
							morphisms,
							g,
							b.TermAs[M]("C.compose(inverse_on(C.morphisms, F.map, v), inverse_on(C.morphisms, F.map, u))"))))
			}))
		a.Show(
			"the inverse maps are a functor from D to C, bijective on objects and on morphisms",
			IsomorphismOfCategoriesDef.Intro(
				Case(
					"the inverse maps are a functor",
					Simp(Fwd(FunctorDef), Fwd(FunctorObjDef), Fwd(FunctorMapDef)),
					By(catD, cat, objectsBack, morphismsBack, ends, identities, composites)),
				Case(
					"the inverse is one-to-one on objects",
					By(Normalized, objOnto, functions.InverseOnInjective.At(objects, f))),
				Case(
					"the inverse maps the objects of D onto those of C",
					By(Normalized, objInj, objOnto, functions.InverseOnImage.At(objects, f))),
				Case(
					"the inverse is one-to-one on morphisms",
					By(Normalized, mapOnto, functions.InverseOnInjective.At(morphisms, g))),
				Case(
					"the inverse maps the morphisms of D onto those of C",
					By(Normalized, mapInj, mapOnto, functions.InverseOnImage.At(morphisms, g)))))
	}),
})}
