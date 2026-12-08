// site_transport.go — isomorphisms of sites and the transport of a
// presheaf of modules along one.
//
// An isomorphism of sites is an isomorphism of categories that carries
// the covering families of each object onto those of its image; a
// transport of presheaves of modules over it is an isomorphism of the
// modules of sections over each object onto those over its image,
// commuting with the restrictions. Everything a site holds is carried
// across: the target's covering families are a coverage, the inverse
// maps are an isomorphism of sites back, two isomorphisms compose, and
// the target presheaf is a presheaf, a sheaf, and a map or a short exact
// sequence of them when its source is.

package site_isomorphism

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/category/category"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

// IsomorphismOfSitesDef — `isomorphism_of_sites(C, J, C', J', Θ)`: Θ is
// an isomorphism of categories from C to C' that carries the covering
// families of each object U onto the covering families of Θ.obj(U).
var IsomorphismOfSitesDef = isomorphismOfSitesDefThm{family.DefineStructure(registry.DefEntry{
	Name:    "IsomorphismOfSitesDef",
	Key:     "prop_5b8a089cda8a291e",
	Const:   "isomorphism_of_sites",
	Subject: "Θ",
	Type: "category_ops(A, M) → " +
		"(A → set(set(M))) → " +
		"category_ops(A, M) → " +
		"(A → set(set(M))) → " +
		"functor_ops(A, M, A, M) → " +
		"bool",
	Equations: []string{
		"∀C:category_ops(A, M). " +
			"∀J:(A → set(set(M))). " +
			"∀C':category_ops(A, M). " +
			"∀J':(A → set(set(M))). " +
			"∀Θ:functor_ops(A, M, A, M). " +
			"    isomorphism_of_sites(C, J, C', J', Θ) ⇔ " +
			"    isomorphism_of_categories(C, C', Θ) ∧ " +
			"    (∀U:A. U ∈ C.objects ⇒ J'(Θ.obj(U)) = {image(Θ.map, S):set(M) | S:set(M) | S ∈ J(U)})",
	},
	Reading: "The two sites share their types of objects and morphisms; an automorphism " +
		"of a site is the case C' = C, J' = J. The covering families of the image of U are the " +
		"images of those of U, so the inverse maps carry them back (IsomorphismOfSitesInverse).",
})}

// IsomorphismOfSitesCategories — an isomorphism of sites is an
// isomorphism of the underlying categories.
var IsomorphismOfSitesCategories = isomorphismOfSitesCategoriesThm{family.Add(registry.ProofEntry{
	Name:  "IsomorphismOfSitesCategories",
	Key:   "prop_a61658991764cc7d",
	Build: IsomorphismOfSitesDef.Axiom("isomorphism_of_categories(C, C', Θ)"),
})}

// IsomorphismOfSitesCovers — the covering families of the image of an
// object are the images of its covering families.
var IsomorphismOfSitesCovers = isomorphismOfSitesCoversThm{family.Add(registry.ProofEntry{
	Name: "IsomorphismOfSitesCovers",
	Key:  "prop_ddebeb198df49608",
	Build: IsomorphismOfSitesDef.Axiom(Statement{
		Binders:    "∀U:A.",
		Hypotheses: []string{"U ∈ C.objects"},
		Conclusion: "J'(Θ.obj(U)) = {image(Θ.map, S):set(M) | S:set(M) | S ∈ J(U)}",
	}),
})}

// SiteTransportDef — `site_transport(R, C, J, F, res, C', J', F', res',
// Θ, θ)`: Θ is an isomorphism of sites from (C, J) to (C', J'), and over
// it θ is an isomorphism of presheaves of modules from F to F': θ(U) is
// an isomorphism of the sections of F over U onto those of F' over
// Θ.obj(U), commuting with the restrictions.
var SiteTransportDef = siteTransportDefThm{family.DefineStructure(registry.DefEntry{
	Name:    "SiteTransportDef",
	Key:     "prop_7e2f76da779f310e",
	Const:   "site_transport",
	Subject: "θ",
	Type: "ring_ops(B) → " +
		"category_ops(A, M) → " +
		"(A → set(set(M))) → " +
		"(A → module_ops(B, D)) → " +
		"(M → D → D) → " +
		"category_ops(A, M) → " +
		"(A → set(set(M))) → " +
		"(A → module_ops(B, E)) → " +
		"(M → E → E) → " +
		"functor_ops(A, M, A, M) → " +
		"(A → D → E) → " +
		"bool",
	Equations: []string{
		"∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀J:(A → set(set(M))). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀C':category_ops(A, M). " +
			"∀J':(A → set(set(M))). " +
			"∀F':(A → module_ops(B, E)). " +
			"∀res':(M → E → E). " +
			"∀Θ:functor_ops(A, M, A, M). " +
			"∀θ:(A → D → E). " +
			"    site_transport(R, C, J, F, res, C', J', F', res', Θ, θ) ⇔ " +
			"    isomorphism_of_sites(C, J, C', J', Θ) ∧ " +
			"    (∀U:A. U ∈ C.objects ⇒ module_isomorphism(R, F(U), F'(Θ.obj(U)), θ(U))) ∧ " +
			"    (∀f:M. ∀s:D. " +
			"        f ∈ C.morphisms ∧ s ∈ F(C.target(f)).carrier ⇒ " +
			"        θ(C.source(f), res(f, s)) = res'(Θ.map(f), θ(C.target(f), s)))",
	},
	Deps: []registry.EntryLike{IsomorphismOfSitesDef},
	Reading: "No presheaf condition is read: on a presheaf of modules the target is one " +
		"(TransportTargetPresheaf), and a sheaf when the source is (TransportTargetSheaf). " +
		"The two sites share their types of objects and morphisms; an automorphism of a site " +
		"with a presheaf it carries to itself is the case C' = C, J' = J, F' = F, res' = res.",
})}

// SiteTransportSites — the functor of a transport is an isomorphism of sites.
var SiteTransportSites = siteTransportSitesThm{family.Add(registry.ProofEntry{
	Name:  "SiteTransportSites",
	Key:   "prop_afb864c9d6790f3b",
	Build: SiteTransportDef.Axiom("«site isomorphism»"),
})}

// SiteTransportSections — over each object the transport is an
// isomorphism of the modules of sections.
var SiteTransportSections = siteTransportSectionsThm{family.Add(registry.ProofEntry{
	Name: "SiteTransportSections",
	Key:  "prop_66aa3da196b8adc5",
	Build: SiteTransportDef.Axiom(Statement{
		Binders:    "∀U:A.",
		Hypotheses: []string{"U ∈ C.objects"},
		Conclusion: "module_isomorphism(R, F(U), F'(Θ.obj(U)), θ(U))",
	}),
})}

// SiteTransportNatural — the transport commutes with the restrictions.
var SiteTransportNatural = siteTransportNaturalThm{family.Add(registry.ProofEntry{
	Name: "SiteTransportNatural",
	Key:  "prop_ef2213420b2d31c0",
	Build: SiteTransportDef.Axiom(Statement{
		Binders: "∀f:M. ∀s:D.",
		Hypotheses: []string{
			"f ∈ C.morphisms",
			"s ∈ F(C.target(f)).carrier",
		},
		Conclusion: "θ(C.source(f), res(f, s)) = res'(Θ.map(f), θ(C.target(f), s))",
	}),
})}

// IsomorphismOfSitesCoverImages — under an isomorphism of sites a covering
// family of an object consists of morphisms and is carried to a covering
// family of its image, and every covering family of the image is the
// image of one of the object.
var IsomorphismOfSitesCoverImages = isomorphismOfSitesCoverImagesThm{family.Add(registry.ProofEntry{
	Name: "IsomorphismOfSitesCoverImages",
	Key:  "prop_92b96cd332dbe8e5",
	Build: family.Theorem(Statement{
		Binders: "∀C:category_ops(A, M). " +
			"∀J:(A → set(set(M))). " +
			"∀C':category_ops(A, M). " +
			"∀J':(A → set(set(M))). " +
			"∀Θ:functor_ops(A, M, A, M). " +
			"∀U:A.",
		Hypotheses: []string{
			"coverage(C, J)",
			"«site isomorphism»",
			"U ∈ C.objects",
		},
		Conclusion: "(∀S:set(M). " +
			"    S ∈ J(U) ⇒ " +
			"    S ⊆ C.morphisms ∧ image(Θ.map, S) ∈ J'(Θ.obj(U)) ∧ image(Θ.map, S) ⊆ C'.morphisms) ∧ " +
			"(∀T:set(M). T ∈ J'(Θ.obj(U)) ⇒ (∃S:set(M). S ∈ J(U) ∧ T = image(Θ.map, S)))",
	}, func(
		a *Argument,
		C *Expr[CategoryOps[A, M]],
		J *Arrow2[A, Set[M], Bool],
		CPrime *Expr[CategoryOps[A, M]],
		JPrime *Arrow2[A, Set[M], Bool],
		Θ *Expr[category.FunctorOps[A, M, A, M]],
		U *Expr[A],
		coverage, sites, object Fact,
	) {
		covering := a.Conjuncts(
			a.Unfolded(coverage, site.CoverageDef),
			"C is a category",
			"a covering family of an object consists of morphisms into it",
			"the identity covers",
			"covering families pull back up to refinement",
			"covering families compose")
		images := a.Have(
			"the covering families of the image of U are the images of those of U",
			"J'(Θ.obj(U)) = {image(Θ.map, S):set(M) | S:set(M) | S ∈ J(U)}",
			By(object, Read(IsomorphismOfSitesCovers, sites).At(U)))
		a.Show(
			"covering families of U and of its image correspond",
			SplitConjAll(
				Case(
					"a covering family of U is carried to one of the image of U",
					Derive(func(b *Argument) {
						S := b.FixAs[Set[M]]("S")
						covers := b.Assume()
						inside := b.Have(
							"the family consists of morphisms of C",
							"S ⊆ C.morphisms",
							BySets(object, covers, covering[1]))
						b.Show(
							"its image covers the image of U, inside the morphisms of C'",
							By(
								inside,
								b.Have(
									"its image covers the image of U",
									"image(Θ.map, S) ∈ J'(Θ.obj(U))",
									images.Rw(),
									BySets(covers)),
								b.Have(
									"its image consists of morphisms of C'",
									"image(Θ.map, S) ⊆ C'.morphisms",
									By(
										Normalized,
										category.IsomorphismOfCategoriesMorphismsOnto.Read(Read(IsomorphismOfSitesCategories, sites)),
										inside,
										set_image.ImageSubset.At(b.TermAs[Fun[M, M]]("Θ.map"), S, b.TermAs[Set[M]]("C.morphisms"))))))
					})),
				Case(
					"every covering family of the image of U is the image of one of U",
					Derive(func(b *Argument) {
						b.FixAs[Set[M]]("T")
						b.Show(
							"read the covering families of the image of U",
							BySets(b.Simplified(b.Assume(), Fwd(images))))
					}))))
	}),
})}

// IsomorphismOfSitesCoverage — the covering families of a site isomorphic
// to one with a coverage are a coverage: each axiom is read at the
// preimages of the objects, morphisms and covering families involved and
// carried across by the functor.
var IsomorphismOfSitesCoverage = isomorphismOfSitesCoverageThm{family.Add(registry.ProofEntry{
	Name: "IsomorphismOfSitesCoverage",
	Key:  "prop_7f4842b63d332780",
	Build: family.Theorem(Statement{
		Binders: "∀C:category_ops(A, M). " +
			"∀J:(A → set(set(M))). " +
			"∀C':category_ops(A, M). " +
			"∀J':(A → set(set(M))). " +
			"∀Θ:functor_ops(A, M, A, M).",
		Hypotheses: []string{
			"coverage(C, J)",
			"«site isomorphism»",
		},
		Conclusion: "coverage(C', J')",
	}, func(
		a *Argument,
		C *Expr[CategoryOps[A, M]],
		J *Arrow2[A, Set[M], Bool],
		CPrime *Expr[CategoryOps[A, M]],
		JPrime *Arrow2[A, Set[M], Bool],
		Θ *Expr[category.FunctorOps[A, M, A, M]],
		coverage, sites Fact,
	) {
		source := a.Conjuncts(
			a.Unfolded(coverage, site.CoverageDef),
			"C is a category",
			"a covering family of an object consists of morphisms into it",
			"the identity covers",
			"covering families pull back up to refinement",
			"covering families compose")
		iso := Read(IsomorphismOfSitesCategories, sites)
		functor := category.IsomorphismOfCategoriesFunctor.Read(iso)
		ends := category.FunctorMapEnds.Read(functor).AsFact()
		preserves := category.FunctorPreservesComposite.Read(functor).AsFact()
		objectBack := Read(category.IsomorphismOfCategoriesObjectPreimage, iso)
		push := a.TermAs[Fun[M, M]]("Θ.map")
		coverAt := func(W *Expr[A]) Fact {
			return At(IsomorphismOfSitesCoverImages, C, J, CPrime, JPrime, Θ, W)
		}
		readCover := func(
			c *Argument,
			V *Expr[A],
			object, covers Fact,
		) (*Expr[A], *Expr[Set[M]], Fact, Fact) {
			W := c.TermAs[A]("inverse_on(C.objects, Θ.obj, U)")
			back := c.Have(
				"U is the image of its preimage",
				"inverse_on(C.objects, Θ.obj, U) ∈ C.objects ∧ Θ.obj(inverse_on(C.objects, Θ.obj, U)) = U",
				By(object, objectBack.At(V)))
			Y, family := c.ObtainAs[Set[M]](
				"S is the image of a covering family of the preimage of U",
				"∃Y:set(M). Y ∈ J(inverse_on(C.objects, Θ.obj, U)) ∧ S = image(Θ.map, Y)",
				By(coverage, sites, back, covers, coverAt(W)))
			return W, Y, back, family
		}
		members := a.Have(
			"a member of a covering family of an object of C' is a morphism into it",
			"∀U:A. ∀S:set(M). ∀f:M. U ∈ C'.objects ∧ S ∈ J'(U) ∧ f ∈ S ⇒ f ∈ C'.morphisms ∧ C'.target(f) = U",
			Derive(func(c *Argument) {
				V := c.FixAs[A]("U")
				c.FixAs[Set[M]]("S")
				f := c.FixAs[M]("f")
				guard := c.Conjuncts(
					c.Assume(),
					"U is an object of C'",
					"S covers U",
					"f belongs to S")
				W, Y, back, family := readCover(c, V, guard[0], guard[1])
				h, from := c.ObtainAs[M](
					"f is the image of a member of the covering family of the preimage",
					"∃h:M. f = Θ.map(h) ∧ h ∈ Y",
					By(family, guard[2], set_basic.InImage.At(push, Y, f)))
				arrow := c.Have(
					"that member is a morphism into the preimage of U",
					"h ∈ C.morphisms ∧ C.target(h) = inverse_on(C.objects, Θ.obj, U)",
					By(back, family, from, source[1].At(W, Y, h)))
				c.Show(
					"Θ carries it to a morphism into U",
					By(back, from, arrow, ends.At(h)))
			}))
		identities := a.Have(
			"the identity of an object of C' covers it",
			"∀U:A. U ∈ C'.objects ⇒ {C'.identity(U)} ∈ J'(U)",
			Derive(func(c *Argument) {
				V := c.FixAs[A]("U")
				W := c.TermAs[A]("inverse_on(C.objects, Θ.obj, U)")
				back := c.Have(
					"V is the image of its preimage",
					"inverse_on(C.objects, Θ.obj, U) ∈ C.objects ∧ Θ.obj(inverse_on(C.objects, Θ.obj, U)) = U",
					By(c.Assume(), objectBack.At(V)))
				identity := c.Have(
					"the identity of the preimage covers the preimage",
					"{C.identity(inverse_on(C.objects, Θ.obj, U))} ∈ J(inverse_on(C.objects, Θ.obj, U))",
					By(back, source[2].At(W)))
				image := c.Have(
					"its image covers V",
					"image(Θ.map, {C.identity(inverse_on(C.objects, Θ.obj, U))}) ∈ J'(U)",
					By(coverage, sites, back, identity, coverAt(W)))
				identityImage := c.Have(
					"its image is the identity of V",
					"image(Θ.map, {C.identity(inverse_on(C.objects, Θ.obj, U))}) = {C'.identity(U)}",
					By(
						back,
						category.FunctorPreservesIdentity.Read(functor).AsFact().At(W),
						set_image.ImageClauses.At(
							push, c.TermAs[M]("C.identity(inverse_on(C.objects, Θ.obj, U))"), c.TermAs[Set[M]]("∅"))))
				c.Show(
					"the identity of V covers V",
					By(image, identityImage))
			}))
		pullbacks := a.Have(
			"a covering family of an object of C' pulls back along a morphism into it up to refinement",
			Statement{
				Binders: "∀U:A. ∀S:set(M). ∀g:M.",
				Hypotheses: []string{
					"U ∈ C'.objects",
					"S ∈ J'(U)",
					"g ∈ C'.morphisms",
					"C'.target(g) = U",
				},
				Conclusion: "∃S':set(M). " +
					"    S' ∈ J'(C'.source(g)) ∧ " +
					"    (∀h:M. " +
					"        h ∈ S' ⇒ " +
					"        (∃f k:M. " +
					"            f ∈ S ∧ " +
					"            k ∈ C'.morphisms ∧ " +
					"            C'.source(k) = C'.source(h) ∧ " +
					"            C'.target(k) = C'.source(f) ∧ " +
					"            C'.compose(f, k) = C'.compose(g, h)))",
			},
			Derive(func(c *Argument) {
				V := c.FixAs[A]("U")
				c.FixAs[Set[M]]("S")
				g := c.FixAs[M]("g")
				guard := c.Conjuncts(
					c.Assume(),
					"V is an object of C'",
					"S covers V",
					"g is a morphism of C'",
					"g lands in V")
				W, Y, back, family := readCover(c, V, guard[0], guard[1])
				h := c.TermAs[M]("inverse_on(C.morphisms, Θ.map, g)")
				A0 := c.TermAs[A]("C.source(inverse_on(C.morphisms, Θ.map, g))")
				pre := c.Have(
					"g is the image of its preimage, whose ends Θ carries to those of g",
					"inverse_on(C.morphisms, Θ.map, g) ∈ C.morphisms ∧ "+
						"Θ.map(inverse_on(C.morphisms, Θ.map, g)) = g ∧ "+
						"Θ.obj(C.source(inverse_on(C.morphisms, Θ.map, g))) = C'.source(g) ∧ "+
						"Θ.obj(C.target(inverse_on(C.morphisms, Θ.map, g))) = C'.target(g)",
					By(guard[2], Read(category.IsomorphismOfCategoriesMorphismPreimage, iso).At(g)))
				objects := c.Have(
					"the ends of the preimage are objects of C",
					"C.source(inverse_on(C.morphisms, Θ.map, g)) ∈ C.objects ∧ "+
						"C.target(inverse_on(C.morphisms, Θ.map, g)) ∈ C.objects",
					By(pre, category.MorphismEnds.Read(source[0]).AsFact().At(h)))
				target := c.Have(
					"the preimage of g lands in the preimage of V",
					"C.target(inverse_on(C.morphisms, Θ.map, g)) = inverse_on(C.objects, Θ.obj, U)",
					By(
						guard[3],
						pre,
						objects,
						back,
						c.Unfolded(category.IsomorphismOfCategoriesObjects.Read(iso), functions.InjectiveOnDef).At(
							c.TermAs[A]("C.target(inverse_on(C.morphisms, Θ.map, g))"), W)))
				P, pull := c.ObtainAs[Set[M]](
					"the covering family of the preimage of V pulls back along the preimage of g",
					"∃P:set(M). "+
						"    P ∈ J(C.source(inverse_on(C.morphisms, Θ.map, g))) ∧ "+
						"    (∀u:M. "+
						"        u ∈ P ⇒ "+
						"        (∃f k:M. "+
						"            f ∈ Y ∧ "+
						"            k ∈ C.morphisms ∧ "+
						"            C.source(k) = C.source(u) ∧ "+
						"            C.target(k) = C.source(f) ∧ "+
						"            C.compose(f, k) = C.compose(inverse_on(C.morphisms, Θ.map, g), u)))",
					By(back, family, pre, target, source[3].At(W, Y, h)))
				data := c.Conjuncts(
					pull,
					"the pulled family covers",
					"its members factor")
				image := c.Have(
					"the image of the pulled family covers the source of g",
					"image(Θ.map, P) ∈ J'(C'.source(g))",
					By(coverage, sites, objects, pre, data[0], coverAt(A0)))
				c.Take(c.TermAs[Set[M]]("image(Θ.map, P)"))
				c.Show(
					"the image of the pulled family covers, and its members factor through S",
					SplitConjAll(
						Case(
							"the image of the pulled family covers the source of g",
							By(image)),
						Case(
							"each member factors through a member of S",
							Derive(func(d *Argument) {
								u := d.FixAs[M]("h")
								w, from := d.ObtainAs[M](
									"the member is the image of a member of the pulled family",
									"∃w:M. h = Θ.map(w) ∧ w ∈ P",
									By(d.Assume(), set_basic.InImage.At(push, P, u)))
								f, k, factor := d.Obtain2As[M, M](
									"the member of the pulled family factors in C",
									"∃f k:M. "+
										"    f ∈ Y ∧ "+
										"    k ∈ C.morphisms ∧ "+
										"    C.source(k) = C.source(w) ∧ "+
										"    C.target(k) = C.source(f) ∧ "+
										"    C.compose(f, k) = C.compose(inverse_on(C.morphisms, Θ.map, g), w)",
									By(from, data[1].At(w)))
								fArrow := d.Have(
									"f is a morphism of C",
									"f ∈ C.morphisms",
									By(back, family, factor, source[1].At(W, Y, f)))
								wArrow := d.Have(
									"w is a morphism into the source of the preimage of g",
									"w ∈ C.morphisms ∧ C.target(w) = C.source(inverse_on(C.morphisms, Θ.map, g))",
									By(objects, data[0], from, source[1].At(A0, P, w)))
								mapped := d.Have(
									"the image of f belongs to S",
									"Θ.map(f) ∈ S",
									By(family, factor, set_image.FunInImage.At(push, Y, f)))
								d.Take(d.TermAs[M]("Θ.map(f)"))
								d.Take(d.TermAs[M]("Θ.map(k)"))
								d.Show(
									"Θ carries the factorization in C to one in C'",
									By(
										mapped,
										factor,
										fArrow,
										wArrow,
										from,
										pre,
										ends.At(f),
										ends.At(k),
										ends.At(w),
										preserves.At(k, f),
										preserves.At(w, h)))
							}))))
			}))
		composites := a.Have(
			"covering families of an object of C' compose",
			Statement{
				Binders: "∀U:A. ∀S:set(M). ∀T:(M → set(M)).",
				Hypotheses: []string{
					"U ∈ C'.objects",
					"S ∈ J'(U)",
					"∀f:M. f ∈ S ⇒ T(f) ∈ J'(C'.source(f))",
				},
				Conclusion: "{C'.compose(f, h):M | f:M, h:M | f ∈ S ∧ h ∈ T(f)} ∈ J'(U)",
			},
			Derive(func(c *Argument) {
				V := c.FixAs[A]("U")
				c.FixAs[Set[M]]("S")
				c.FixAs[Fun[M, Set[M]]]("T")
				guard := c.Conjuncts(
					c.Assume(),
					"V is an object of C'",
					"S covers V",
					"each member of S has a covering family")
				W, Y, back, family := readCover(c, V, guard[0], guard[1])
				choices := c.Have(
					"for each member f of the family of the preimage, "+
						"T(Θ.map(f)) is the image of a covering family of its source",
					"∀f:M. f ∈ Y ⇒ (∃P:set(M). P ∈ J(C.source(f)) ∧ T(Θ.map(f)) = image(Θ.map, P))",
					Derive(func(d *Argument) {
						f := d.FixAs[M]("f")
						member := d.Assume()
						arrow := d.Have(
							"f is a morphism of C",
							"f ∈ C.morphisms",
							By(back, family, member, source[1].At(W, Y, f)))
						present := d.Have(
							"its image belongs to S",
							"Θ.map(f) ∈ S",
							By(family, member, set_image.FunInImage.At(push, Y, f)))
						end := d.Have(
							"the source of f is an object, and Θ carries it to the source of the image of f",
							"C.source(f) ∈ C.objects ∧ C'.source(Θ.map(f)) = Θ.obj(C.source(f))",
							By(arrow, category.MorphismEnds.Read(source[0]).AsFact().At(f), ends.At(f)))
						d.Show(
							"T(Θ.map(f)) covers the image of the source of f",
							By(
								coverage,
								sites,
								present,
								end,
								guard[2].At(d.TermAs[M]("Θ.map(f)")),
								coverAt(d.TermAs[A]("C.source(f)"))))
					}))
				Q, chosen := c.LetAs[Fun[M, Set[M]]](
					"Q", "λf:M. εP:set(M). P ∈ J(C.source(f)) ∧ T(Θ.map(f)) = image(Θ.map, P)")
				lifted := c.Have(
					"Q chooses such a covering family for each member of the family of the preimage",
					"∀f:M. f ∈ Y ⇒ Q(f) ∈ J(C.source(f)) ∧ T(Θ.map(f)) = image(Θ.map, Q(f))",
					Derive(func(d *Argument) {
						f := d.FixAs[M]("f")
						member := d.Assume()
						d.Show(
							"the choice meets its condition",
							chosen.Rw(),
							By(member, HilbertDenoted, choices.At(f)))
					}))
				_, composite := c.LetAs[Set[M]]("B", "{C.compose(f, h):M | f:M, h:M | f ∈ Y ∧ h ∈ Q(f)}")
				covering := c.Have(
					"the composite family covers the preimage of V",
					"B ∈ J(inverse_on(C.objects, Θ.obj, U))",
					composite.Rw(),
					By(back, family, lifted, source[4].At(W, Y, Q)))
				preserved := c.Have(
					"Θ carries each composite of the family to the composite of the images",
					"∀f h:M. f ∈ Y ∧ h ∈ Q(f) ⇒ Θ.map(C.compose(f, h)) = C'.compose(Θ.map(f), Θ.map(h))",
					Derive(func(d *Argument) {
						f, h := d.FixAs[M]("f"), d.FixAs[M]("h")
						members := d.Conjuncts(
							d.Assume(),
							"f belongs to the family",
							"h belongs to the family chosen at f")
						arrow := d.Have(
							"f is a morphism of C",
							"f ∈ C.morphisms",
							By(back, family, members[0], source[1].At(W, Y, f)))
						object := d.Have(
							"the source of f is an object",
							"C.source(f) ∈ C.objects",
							By(arrow, category.MorphismEnds.Read(source[0]).AsFact().At(f)))
						d.Show(
							"h is a morphism into the source of f",
							By(
								arrow,
								object,
								members[0],
								members[1],
								lifted.At(f),
								source[1].At(d.TermAs[A]("C.source(f)"), d.TermAs[Set[M]]("Q(f)"), h),
								preserves.At(h, f)))
					}))
				image := c.Have(
					"the image of the composite family covers V",
					"image(Θ.map, B) ∈ J'(U)",
					By(coverage, sites, back, covering, coverAt(W)))
				same := c.Have(
					"the composites of S with T are the image of the composite family",
					"{C'.compose(g, k):M | g:M, k:M | g ∈ S ∧ k ∈ T(g)} = image(Θ.map, B)",
					composite.Rw(),
					BySets(family, lifted, preserved))
				c.Show(
					"the composites of S with T cover V",
					same.Rw(),
					By(image))
			}))
		a.Show(
			"these are the axioms of a coverage on C'",
			By(
				category.FunctorTargetCategory.Read(functor),
				members,
				identities,
				pullbacks,
				composites,
				site.CoverageDef.At(CPrime, JPrime)))
	}),
})}

// IsomorphismOfSitesInverse — the inverse maps of an isomorphism of sites
// on a coverage are an isomorphism of sites back: they are an isomorphism
// of categories, and the preimage of the image of a covering family is
// the family, so they carry the covering families of the image of U back
// onto those of U.
var IsomorphismOfSitesInverse = isomorphismOfSitesInverseThm{family.Add(registry.ProofEntry{
	Name: "IsomorphismOfSitesInverse",
	Key:  "prop_e9b1d4e550373dba",
	Build: family.Theorem(Statement{
		Binders: "∀C:category_ops(A, M). " +
			"∀J:(A → set(set(M))). " +
			"∀C':category_ops(A, M). " +
			"∀J':(A → set(set(M))). " +
			"∀Θ:functor_ops(A, M, A, M).",
		Hypotheses: []string{
			"coverage(C, J)",
			"«site isomorphism»",
		},
		Conclusion: "isomorphism_of_sites(C', J', C, J, «inverse»)",
		Abbrev: Abbrev{
			{Name: "inverse", Text: "mk_functor(inverse_on(C.objects, Θ.obj), inverse_on(C.morphisms, Θ.map))"},
		},
	}, func(
		a *Argument,
		C *Expr[CategoryOps[A, M]],
		J *Arrow2[A, Set[M], Bool],
		CPrime *Expr[CategoryOps[A, M]],
		JPrime *Arrow2[A, Set[M], Bool],
		Θ *Expr[category.FunctorOps[A, M, A, M]],
		coverage, sites Fact,
	) {
		iso := Read(IsomorphismOfSitesCategories, sites)
		covering := a.Conjuncts(
			a.Unfolded(coverage, site.CoverageDef),
			"C is a category",
			"a covering family of an object consists of morphisms into it",
			"the identity covers",
			"covering families pull back up to refinement",
			"covering families compose")
		push := a.TermAs[Fun[M, M]]("Θ.map")
		back := a.TermAs[Fun[M, M]]("inverse_on(C.morphisms, Θ.map)")
		covers := a.Have(
			"the inverse carries the covering families of each object of C' onto those of its preimage",
			Statement{
				Binders: "∀V:A.",
				Hypotheses: []string{
					"V ∈ C'.objects",
				},
				Conclusion: "J(«inverse».obj(V)) = {image(«inverse».map, T):set(M) | T:set(M) | T ∈ J'(V)}",
			},
			Derive(func(c *Argument) {
				V := c.FixAs[A]("V")
				W := c.TermAs[A]("inverse_on(C.objects, Θ.obj, V)")
				base := c.Have(
					"V is the image of its preimage",
					"inverse_on(C.objects, Θ.obj, V) ∈ C.objects ∧ Θ.obj(inverse_on(C.objects, Θ.obj, V)) = V",
					By(c.Assume(), Read(category.IsomorphismOfCategoriesObjectPreimage, iso).At(V)))
				forward := c.Have(
					"the covering families of V are the images of those of its preimage",
					"J'(V) = {image(Θ.map, S):set(M) | S:set(M) | S ∈ J(inverse_on(C.objects, Θ.obj, V))}",
					By(base, Read(IsomorphismOfSitesCovers, sites).At(W)))
				recovered := c.Have(
					"the preimage of the image of a covering family of the preimage of V is the family",
					Statement{
						Binders: "∀S:set(M).",
						Hypotheses: []string{
							"S ∈ J(inverse_on(C.objects, Θ.obj, V))",
						},
						Conclusion: "image(inverse_on(C.morphisms, Θ.map), image(Θ.map, S)) = S",
					},
					Derive(func(d *Argument) {
						S := d.FixAs[Set[M]]("S")
						covers := d.Assume()
						pointwise := d.Have(
							"on the family the preimage undoes Θ",
							"∀f:M. f ∈ S ⇒ (inverse_on(C.morphisms, Θ.map) ∘ Θ.map)(f) = identity_map(f)",
							Derive(func(e *Argument) {
								f := e.FixAs[M]("f")
								arrow := e.Have(
									"f is a morphism of C",
									"f ∈ C.morphisms",
									By(base, covers, e.Assume(), covering[1].At(W, S, f)))
								e.Show(
									"the preimage of the image of f is f",
									Simp(Fwd(functions.ComposeApply), Fwd(functions.IdentityApply)),
									By(
										arrow,
										category.IsomorphismOfCategoriesMorphisms.Read(iso),
										functions.InverseOnLeft.At(d.TermAs[Set[M]]("C.morphisms"), push, f)))
							}))
						d.Show(
							"the image under the composite is the image under the identity",
							By(
								pointwise,
								set_image.ImageCongruence.At(
									d.TermAs[Fun[M, M]]("inverse_on(C.morphisms, Θ.map) ∘ Θ.map"),
									d.TermAs[Fun[M, M]]("identity_map"),
									S),
								set_image.ImageCompose.At(back, push, S),
								set_image.ImageI.At(S)))
					}))
				families := c.TermAs[Set[Set[M]]]("J(inverse_on(C.objects, Θ.obj, V))")
				targetFamilies := c.TermAs[Set[Set[M]]]("J'(V)")
				forwardFamilies := c.TermAs[Fun[Set[M], Set[M]]]("λS:set(M). image(Θ.map, S)")
				backwardFamilies := c.TermAs[Fun[Set[M], Set[M]]](
					"λT:set(M). image(inverse_on(C.morphisms, Θ.map), T)")
				roundTrip := c.TermAs[Fun[Set[M], Set[M]]](
					"(λT:set(M). image(inverse_on(C.morphisms, Θ.map), T)) ∘ (λT:set(M). image(Θ.map, T))")
				inverses := c.Have(
					"on covering families the image under the preimage after the image under Θ is the identity",
					Statement{
						Binders: "∀S:set(M).",
						Hypotheses: []string{
							"S ∈ J(inverse_on(C.objects, Θ.obj, V))",
						},
						Conclusion: "((λT:set(M). image(inverse_on(C.morphisms, Θ.map), T)) ∘ " +
							"    (λT:set(M). image(Θ.map, T)))(S) = " +
							"identity_map(S)",
					},
					Simp(Fwd(functions.ComposeApply), Fwd(functions.IdentityApply)),
					By(recovered))
				forwardImage := c.Have(
					"the covering families of V are the image of those of its preimage under the image map",
					"J'(V) = image(λS:set(M). image(Θ.map, S), J(inverse_on(C.objects, Θ.obj, V)))",
					By(forward, set_image.SimpleImage.At(forwardFamilies, families)))
				c.Show(
					"the image map of the preimage carries them back",
					Simp(Fwd(category.FunctorObjDef), Fwd(category.FunctorMapDef)),
					By(
						forwardImage,
						inverses,
						set_image.SimpleImage.At(backwardFamilies, targetFamilies),
						set_image.ImageCompose.At(backwardFamilies, forwardFamilies, families),
						set_image.ImageI.At(families),
						set_image.ImageCongruence.At(roundTrip, c.TermAs[Fun[Set[M], Set[M]]]("identity_map"), families)))
			}))
		a.Show(
			"the inverse is an isomorphism of categories that carries the covering families back",
			IsomorphismOfSitesDef.Intro(By(category.IsomorphismOfCategoriesInverse.Read(iso), covers)))
	}),
})}

// IsomorphismOfSitesCompose — two isomorphisms of sites on a coverage
// compose: the composite functor is an isomorphism of categories, and on
// a covering family it is the image of the image.
var IsomorphismOfSitesCompose = isomorphismOfSitesComposeThm{family.Add(registry.ProofEntry{
	Name: "IsomorphismOfSitesCompose",
	Key:  "prop_158054f01bc54dfd",
	Build: family.Theorem(Statement{
		Binders: "∀C:category_ops(A, M). " +
			"∀J:(A → set(set(M))). " +
			"∀C':category_ops(A, M). " +
			"∀J':(A → set(set(M))). " +
			"∀Θ:functor_ops(A, M, A, M). " +
			"∀C'':category_ops(A, M). " +
			"∀J'':(A → set(set(M))). " +
			"∀Θ':functor_ops(A, M, A, M).",
		Hypotheses: []string{
			"coverage(C, J)",
			"«site isomorphism»",
			"isomorphism_of_sites(C', J', C'', J'', Θ')",
		},
		Conclusion: "isomorphism_of_sites(C, J, C'', J'', functor_compose(C, Θ', Θ))",
	}, func(
		a *Argument,
		C *Expr[CategoryOps[A, M]],
		J *Arrow2[A, Set[M], Bool],
		CPrime *Expr[CategoryOps[A, M]],
		JPrime *Arrow2[A, Set[M], Bool],
		Θ *Expr[category.FunctorOps[A, M, A, M]],
		C2 *Expr[CategoryOps[A, M]],
		J2 *Arrow2[A, Set[M], Bool],
		Theta2 *Expr[category.FunctorOps[A, M, A, M]],
		coverage, first, second Fact,
	) {
		covering := a.Conjuncts(
			a.Unfolded(coverage, site.CoverageDef),
			"C is a category",
			"a covering family of an object consists of morphisms into it",
			"the identity covers",
			"covering families pull back up to refinement",
			"covering families compose")
		firstFunctor := category.IsomorphismOfCategoriesFunctor.Read(
			Read(IsomorphismOfSitesCategories, first))
		objects := a.Conjuncts(
			category.FunctorComposeApply.At(C, Theta2, Θ),
			"on objects the composite is Θ' after Θ",
			"on morphisms the composite is Θ' after Θ")[0]
		covers := a.Have(
			"the composite carries the covering families of each object onto those of its image",
			Statement{
				Binders: "∀V:A.",
				Hypotheses: []string{
					"V ∈ C.objects",
				},
				Conclusion: "J''(functor_compose(C, Θ', Θ).obj(V)) = " +
					"{image(functor_compose(C, Θ', Θ).map, S):set(M) | S:set(M) | S ∈ J(V)}",
			},
			Derive(func(c *Argument) {
				V := c.FixAs[A]("V")
				object := c.Assume()
				middle := c.Have(
					"the image of V is an object of C'",
					"Θ.obj(V) ∈ C'.objects",
					By(object, category.FunctorObjectImage.Read(firstFunctor).AsFact().At(V)))
				firstCovers := c.Have(
					"the covering families of the image of V are the images of those of V",
					"J'(Θ.obj(V)) = {image(Θ.map, S):set(M) | S:set(M) | S ∈ J(V)}",
					By(object, Read(IsomorphismOfSitesCovers, first).At(V)))
				lastCovers := c.Have(
					"the covering families of the image under the composite are the images of those of the image of V",
					"J''(functor_compose(C, Θ', Θ).obj(V)) = {image(Θ'.map, T):set(M) | T:set(M) | T ∈ J'(Θ.obj(V))}",
					By(
						object,
						middle,
						objects.At(V),
						Read(IsomorphismOfSitesCovers, second).At(c.TermAs[A]("Θ.obj(V)"))))
				families := c.TermAs[Set[Set[M]]]("J(V)")
				middleFamilies := c.TermAs[Set[Set[M]]]("J'(Θ.obj(V))")
				forward := c.TermAs[Fun[Set[M], Set[M]]]("λS:set(M). image(Θ.map, S)")
				next := c.TermAs[Fun[Set[M], Set[M]]]("λT:set(M). image(Θ'.map, T)")
				composite := c.TermAs[Fun[Set[M], Set[M]]]("λS:set(M). image(functor_compose(C, Θ', Θ).map, S)")
				iterated := c.TermAs[Fun[Set[M], Set[M]]](
					"(λT:set(M). image(Θ'.map, T)) ∘ (λS:set(M). image(Θ.map, S))")
				pointwise := c.Have(
					"on a covering family the image under the composite is the image of the image",
					Statement{
						Binders: "∀S:set(M).",
						Hypotheses: []string{
							"S ∈ J(V)",
						},
						Conclusion: "image(functor_compose(C, Θ', Θ).map, S) = " +
							"((λT:set(M). image(Θ'.map, T)) ∘ (λY:set(M). image(Θ.map, Y)))(S)",
					},
					Derive(func(d *Argument) {
						S := d.FixAs[Set[M]]("S")
						member := d.Assume()
						inside := d.Have(
							"the family consists of morphisms of C",
							"S ⊆ C.morphisms",
							BySets(object, member, covering[1]))
						d.Show(
							"the composite of the image maps, applied to S",
							By(
								inside,
								functions.ComposeApply.At(next, forward),
								At(category.FunctorComposeImage, C, Θ, Theta2, S)))
					}))
				firstImage := c.Have(
					"the covering families of the image of V are the image of those of V",
					"J'(Θ.obj(V)) = image(λS:set(M). image(Θ.map, S), J(V))",
					By(firstCovers, set_image.SimpleImage.At(forward, families)))
				lastImage := c.Have(
					"the covering families of the image under the composite are the image of those of the image of V",
					"J''(functor_compose(C, Θ', Θ).obj(V)) = image(λT:set(M). image(Θ'.map, T), J'(Θ.obj(V)))",
					By(lastCovers, set_image.SimpleImage.At(next, middleFamilies)))
				composed := c.Have(
					"so they are the image of those of V under the composite of the image maps",
					"J''(functor_compose(C, Θ', Θ).obj(V)) = "+
						"image((λT:set(M). image(Θ'.map, T)) ∘ (λS:set(M). image(Θ.map, S)), J(V))",
					By(firstImage, lastImage, set_image.ImageCompose.At(next, forward, families)))
				c.Show(
					"which is the image map of the composite",
					By(
						composed,
						pointwise,
						set_image.ImageCongruence.At(composite, iterated, families),
						set_image.SimpleImage.At(composite, families)))
			}))
		a.Show(
			"the composite is an isomorphism of categories carrying the covering families across",
			IsomorphismOfSitesDef.Intro(By(
				covers,
				At(category.IsomorphismOfCategoriesCompose, C, CPrime, C2, Θ, Theta2),
				Read(IsomorphismOfSitesCategories, first),
				Read(IsomorphismOfSitesCategories, second))))
	}),
})}

// TransportSiteInverse — the inverse of a transport of a presheaf of
// modules over a coverage is a transport back: the inverse maps are an
// isomorphism of sites, over the preimage of each object of C' the
// inverse of θ is an isomorphism of the sections, and it commutes with
// the restrictions because θ does and is one-to-one.
var TransportSiteInverse = transportSiteInverseThm{family.Add(registry.ProofEntry{
	Name: "TransportSiteInverse",
	Key:  "prop_93e7e332d32aae61",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀J:(A → set(set(M))). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀C':category_ops(A, M). " +
			"∀J':(A → set(set(M))). " +
			"∀F':(A → module_ops(B, E)). " +
			"∀res':(M → E → E). " +
			"∀Θ:functor_ops(A, M, A, M). " +
			"∀θ:(A → D → E).",
		Hypotheses: []string{
			"coverage(C, J)",
			"module_site_presheaf(R, C, F, res)",
			"«site transport»",
		},
		Conclusion: "site_transport(R, C', J', F', res', C, J, F, res, «inverse», «inverse sections»)",
		Abbrev: Abbrev{
			{Name: "inverse", Text: "mk_functor(inverse_on(C.objects, Θ.obj), inverse_on(C.morphisms, Θ.map))"},
			{Name: "inverse sections", Text: "λV:A. " +
				"    inverse_on(F(inverse_on(C.objects, Θ.obj, V)).carrier, θ(inverse_on(C.objects, Θ.obj, V)))"},
		},
	}, func(
		a *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		J *Arrow2[A, Set[M], Bool],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		CPrime *Expr[CategoryOps[A, M]],
		JPrime *Arrow2[A, Set[M], Bool],
		FPrime *Arrow[A, ModuleOps[B, E]],
		resPrime *Arrow2[M, E, E],
		Θ *Expr[category.FunctorOps[A, M, A, M]],
		θ *Arrow2[A, D, E],
		coverage, presheaf, transport Fact,
	) {
		sites := Read(SiteTransportSites, transport)
		iso := Read(IsomorphismOfSitesCategories, sites)
		functor := category.IsomorphismOfCategoriesFunctor.Read(iso)
		inverseFunctor := category.IsomorphismOfCategoriesFunctor.Read(
			category.IsomorphismOfCategoriesInverse.Read(iso))
		objectBack := Read(category.IsomorphismOfCategoriesObjectPreimage, iso)
		sectionsAt := Read(SiteTransportSections, transport)
		restriction := a.Conjuncts(
			a.Unfolded(site.ModulePresheafSets.Read(presheaf), site.SitePresheafDef),
			"C is a category",
			"restriction keeps sections",
			"the identity restricts to the identity",
			"restrictions compose")
		siteInverse := a.Have(
			"the inverse maps are an isomorphism of sites back",
			"isomorphism_of_sites(C', J', C, J, «inverse»)",
			By(coverage, sites, At(IsomorphismOfSitesInverse, C, J, CPrime, JPrime, Θ)))
		sections := a.Have(
			"over each object of C' the inverse sections are an isomorphism of modules",
			"∀V:A. V ∈ C'.objects ⇒ module_isomorphism(R, F'(V), F(«inverse».obj(V)), «inverse sections»(V))",
			Simp(Fwd(category.FunctorObjDef)),
			Derive(func(c *Argument) {
				V := c.FixAs[A]("V")
				W := c.TermAs[A]("inverse_on(C.objects, Θ.obj, V)")
				base := c.Have(
					"V is the image of its preimage",
					"inverse_on(C.objects, Θ.obj, V) ∈ C.objects ∧ Θ.obj(inverse_on(C.objects, Θ.obj, V)) = V",
					By(c.Assume(), objectBack.At(V)))
				forward := c.Have(
					"θ over the preimage of V is an isomorphism onto the sections over V",
					"module_isomorphism(R, "+
						"    F(inverse_on(C.objects, Θ.obj, V)), "+
						"    F'(V), "+
						"    θ(inverse_on(C.objects, Θ.obj, V)))",
					By(Normalized, base, sectionsAt.At(W)))
				c.Show(
					"its inverse is one back",
					By(
						forward,
						module_homomorphism.IsomorphismInverse.At(
							R, F.Apply(W), FPrime.Apply(V), c.TermAs[Fun[D, E]]("θ(inverse_on(C.objects, Θ.obj, V))"))))
			}))
		natural := a.Have(
			"the inverse sections commute with the restrictions",
			Statement{
				Binders: "∀g:M. ∀y:E.",
				Hypotheses: []string{
					"g ∈ C'.morphisms",
					"y ∈ F'(C'.target(g)).carrier",
				},
				Conclusion: "«inverse sections»(C'.source(g), res'(g, y)) = " +
					"res(«inverse».map(g), «inverse sections»(C'.target(g), y))",
			},
			Derive(func(c *Argument) {
				g := c.FixAs[M]("g")
				y := c.FixAs[E]("y")
				guard := c.Conjuncts(
					c.Assume(),
					"g is a morphism of C'",
					"y is a section over its target")
				h := c.TermAs[M]("inverse_on(C.morphisms, Θ.map, g)")
				x := c.TermAs[D]("«inverse sections»(C'.target(g), y)")
				target := c.TermAs[A]("inverse_on(C.objects, Θ.obj, C'.target(g))")
				source := c.TermAs[A]("inverse_on(C.objects, Θ.obj, C'.source(g))")
				data := c.Have(
					"the preimage of g runs between the preimages of its ends, and Θ carries it to g",
					"inverse_on(C.morphisms, Θ.map, g) ∈ C.morphisms ∧ "+
						"C.source(inverse_on(C.morphisms, Θ.map, g)) = inverse_on(C.objects, Θ.obj, C'.source(g)) ∧ "+
						"C.target(inverse_on(C.morphisms, Θ.map, g)) = inverse_on(C.objects, Θ.obj, C'.target(g)) ∧ "+
						"Θ.map(inverse_on(C.morphisms, Θ.map, g)) = g",
					By(
						guard[0],
						category.FunctorMapEnds.Read(inverseFunctor).AsFact().At(g),
						Read(category.IsomorphismOfCategoriesMorphismPreimage, iso).At(g)))
				ends := c.Have(
					"the ends of g are the images of their preimages",
					"inverse_on(C.objects, Θ.obj, C'.source(g)) ∈ C.objects ∧ "+
						"Θ.obj(inverse_on(C.objects, Θ.obj, C'.source(g))) = C'.source(g) ∧ "+
						"inverse_on(C.objects, Θ.obj, C'.target(g)) ∈ C.objects ∧ "+
						"Θ.obj(inverse_on(C.objects, Θ.obj, C'.target(g))) = C'.target(g)",
					By(
						guard[0],
						category.MorphismEnds.Read(category.FunctorTargetCategory.Read(functor)).AsFact().At(g),
						objectBack.At(c.TermAs[A]("C'.source(g)")),
						objectBack.At(c.TermAs[A]("C'.target(g)"))))
				targetIso := c.Have(
					"θ over the preimage of the target of g is an isomorphism onto the sections over the target",
					"module_isomorphism(R, "+
						"    F(inverse_on(C.objects, Θ.obj, C'.target(g))), "+
						"    F'(C'.target(g)), "+
						"    θ(inverse_on(C.objects, Θ.obj, C'.target(g))))",
					By(ends, sectionsAt.At(target)))
				lift := c.Have(
					"the inverse section of y is a section over the preimage of the target that θ carries to y",
					"«inverse sections»(C'.target(g), y) ∈ F(inverse_on(C.objects, Θ.obj, C'.target(g))).carrier ∧ "+
						"θ(inverse_on(C.objects, Θ.obj, C'.target(g)), «inverse sections»(C'.target(g), y)) = y",
					By(
						guard[1],
						c.Unfolded(targetIso, module_homomorphism.ModuleIsomorphismDef),
						functions.InverseOnIn.At(
							c.TermAs[Set[D]]("F(inverse_on(C.objects, Θ.obj, C'.target(g))).carrier"),
							c.TermAs[Fun[D, E]]("θ(inverse_on(C.objects, Θ.obj, C'.target(g)))"),
							y),
						functions.InverseOnRight.At(
							c.TermAs[Set[D]]("F(inverse_on(C.objects, Θ.obj, C'.target(g))).carrier"),
							c.TermAs[Fun[D, E]]("θ(inverse_on(C.objects, Θ.obj, C'.target(g)))"),
							y)))
				restricted := c.Have(
					"its restriction along the preimage of g is a section over the preimage of the source",
					"res(inverse_on(C.morphisms, Θ.map, g), «inverse sections»(C'.target(g), y)) ∈ "+
						"F(inverse_on(C.objects, Θ.obj, C'.source(g))).carrier",
					By(data, lift, restriction[1].At(h, x)))
				sourceIso := c.Have(
					"θ over the preimage of the source of g is an isomorphism onto the sections over the source",
					"module_isomorphism(R, "+
						"    F(inverse_on(C.objects, Θ.obj, C'.source(g))), "+
						"    F'(C'.source(g)), "+
						"    θ(inverse_on(C.objects, Θ.obj, C'.source(g))))",
					By(ends, sectionsAt.At(source)))
				value := c.Have(
					"θ carries that restriction to the restriction of y along g",
					"θ(inverse_on(C.objects, Θ.obj, C'.source(g)), "+
						"    res(inverse_on(C.morphisms, Θ.map, g), «inverse sections»(C'.target(g), y))) = "+
						"res'(g, y)",
					By(data, lift, Read(SiteTransportNatural, transport).At(h, x)))
				c.Show(
					"θ is one-to-one over the preimage of the source of g",
					Simp(Fwd(category.FunctorMapDef)),
					By(
						value,
						restricted,
						c.Unfolded(sourceIso, module_homomorphism.ModuleIsomorphismDef),
						functions.InverseOnLeft.At(
							c.TermAs[Set[D]]("F(inverse_on(C.objects, Θ.obj, C'.source(g))).carrier"),
							c.TermAs[Fun[D, E]]("θ(inverse_on(C.objects, Θ.obj, C'.source(g)))"),
							c.TermAs[D]("res(inverse_on(C.morphisms, Θ.map, g), «inverse sections»(C'.target(g), y))"))))
			}))
		a.Show(
			"the inverse is an isomorphism of sites with "+
				"isomorphisms of sections commuting with the restrictions",
			SiteTransportDef.Intro(By(siteInverse, sections, natural)))
	}),
})}

// TransportSiteCompose — two transports compose: over the composite
// isomorphism of sites the composites of the isomorphisms of sections
// are isomorphisms, and they commute with the restrictions because each
// does.
var TransportSiteCompose = transportSiteComposeThm{family.Add(registry.ProofEntry{
	Name: "TransportSiteCompose",
	Key:  "prop_313253c018302ec8",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀J:(A → set(set(M))). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀C':category_ops(A, M). " +
			"∀J':(A → set(set(M))). " +
			"∀F':(A → module_ops(B, E)). " +
			"∀res':(M → E → E). " +
			"∀Θ:functor_ops(A, M, A, M). " +
			"∀θ:(A → D → E). " +
			"∀C'':category_ops(A, M). " +
			"∀J'':(A → set(set(M))). " +
			"∀F'':(A → module_ops(B, H)). " +
			"∀res'':(M → H → H). " +
			"∀Θ':functor_ops(A, M, A, M). " +
			"∀θ':(A → E → H).",
		Hypotheses: []string{
			"coverage(C, J)",
			"«site transport»",
			"site_transport(R, C', J', F', res', C'', J'', F'', res'', Θ', θ')",
		},
		Conclusion: "site_transport(R, " +
			"    C, " +
			"    J, " +
			"    F, " +
			"    res, " +
			"    C'', " +
			"    J'', " +
			"    F'', " +
			"    res'', " +
			"    functor_compose(C, Θ', Θ), " +
			"    «composite sections»)",
		Abbrev: Abbrev{
			{Name: "composite sections", Text: "λW:A. λx:D. θ'(Θ.obj(W), θ(W, x))"},
		},
	}, func(
		a *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		J *Arrow2[A, Set[M], Bool],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		CPrime *Expr[CategoryOps[A, M]],
		JPrime *Arrow2[A, Set[M], Bool],
		FPrime *Arrow[A, ModuleOps[B, E]],
		resPrime *Arrow2[M, E, E],
		Θ *Expr[category.FunctorOps[A, M, A, M]],
		θ *Arrow2[A, D, E],
		C2 *Expr[CategoryOps[A, M]],
		J2 *Arrow2[A, Set[M], Bool],
		F2 *Arrow[A, ModuleOps[B, H]],
		res2 *Arrow2[M, H, H],
		Theta2 *Expr[category.FunctorOps[A, M, A, M]],
		theta2 *Arrow2[A, E, H],
		coverage, first, second Fact,
	) {
		firstSites, secondSites := Read(SiteTransportSites, first), Read(SiteTransportSites, second)
		functor := category.IsomorphismOfCategoriesFunctor.Read(
			Read(IsomorphismOfSitesCategories, firstSites))
		category0 := category.FunctorSourceCategory.Read(functor)
		values := a.Conjuncts(
			category.FunctorComposeApply.At(C, Theta2, Θ),
			"on objects the composite is Θ' after Θ",
			"on morphisms the composite is Θ' after Θ")
		sites := a.Have(
			"the composite functor is an isomorphism of sites",
			"isomorphism_of_sites(C, J, C'', J'', functor_compose(C, Θ', Θ))",
			By(
				coverage,
				firstSites,
				secondSites,
				At(IsomorphismOfSitesCompose, C, J, CPrime, JPrime, Θ, C2, J2, Theta2)))
		sections := a.Have(
			"over each object the composite sections are an isomorphism of modules",
			Statement{
				Binders: "∀V:A.",
				Hypotheses: []string{
					"V ∈ C.objects",
				},
				Conclusion: "module_isomorphism(R, " +
					"    F(V), " +
					"    F''(functor_compose(C, Θ', Θ).obj(V)), " +
					"    «composite sections»(V))",
			},
			Derive(func(c *Argument) {
				V := c.FixAs[A]("V")
				object := c.Assume()
				middle := c.TermAs[A]("Θ.obj(V)")
				image := c.Have(
					"the image of V is an object of C'",
					"Θ.obj(V) ∈ C'.objects",
					By(object, category.FunctorObjectImage.Read(functor).AsFact().At(V)))
				composite := c.Have(
					"the composite of the isomorphisms over V and over its image is an isomorphism",
					"module_isomorphism(R, F(V), F''(Θ'.obj(Θ.obj(V))), θ'(Θ.obj(V)) ∘ θ(V))",
					By(
						object,
						image,
						Read(SiteTransportSections, first).At(V),
						Read(SiteTransportSections, second).At(middle),
						module_homomorphism.IsomorphismCompose.At(
							R,
							F.Apply(V),
							FPrime.Apply(middle),
							c.TermAs[ModuleOps[B, H]]("F''(Θ'.obj(Θ.obj(V)))"),
							c.TermAs[Fun[D, E]]("θ(V)"),
							c.TermAs[Fun[E, H]]("θ'(Θ.obj(V))"))))
				c.Show(
					"the composite sections over V are that composite",
					By(object, values[0].At(V), c.Simplified(composite, Fwd(functions.ComposeApply))))
			}))
		natural := a.Have(
			"the composite sections commute with the restrictions",
			Statement{
				Binders: "∀f:M. ∀x:D.",
				Hypotheses: []string{
					"f ∈ C.morphisms",
					"x ∈ F(C.target(f)).carrier",
				},
				Conclusion: "«composite sections»(C.source(f), res(f, x)) = " +
					"res''(functor_compose(C, Θ', Θ).map(f), «composite sections»(C.target(f), x))",
			},
			Derive(func(c *Argument) {
				f := c.FixAs[M]("f")
				x := c.FixAs[D]("x")
				guard := c.Conjuncts(
					c.Assume(),
					"f is a morphism of C",
					"x is a section over its target")
				target := c.TermAs[A]("C.target(f)")
				ends := c.Have(
					"Θ carries f to a morphism of C' between the images of its ends",
					"Θ.map(f) ∈ C'.morphisms ∧ "+
						"C'.source(Θ.map(f)) = Θ.obj(C.source(f)) ∧ "+
						"C'.target(Θ.map(f)) = Θ.obj(C.target(f))",
					By(guard[0], category.FunctorMapEnds.Read(functor).AsFact().At(f)))
				linear := c.Have(
					"θ over the target of f is linear",
					"module_homomorphism(R, F(C.target(f)), F'(Θ.obj(C.target(f))), θ(C.target(f)))",
					By(
						guard[0],
						category.MorphismEnds.Read(category0).AsFact().At(f),
						Read(SiteTransportSections, first).At(target),
						module_homomorphism.ModuleIsomorphismDef.At(
							R,
							F.Apply(target),
							FPrime.Apply(c.TermAs[A]("Θ.obj(C.target(f))")),
							c.TermAs[Fun[D, E]]("θ(C.target(f))"))))
				image := c.Have(
					"θ carries x to a section over the image of the target",
					"θ(C.target(f), x) ∈ F'(Θ.obj(C.target(f))).carrier",
					By(guard[1], module_homomorphism.HomIn.Read(linear).AsFact().At(x)))
				c.Show(
					"the two squares of θ and θ' compose",
					By(
						Normalized,
						guard[0],
						guard[1],
						ends,
						image,
						values[1].At(f),
						Read(SiteTransportNatural, first).At(f, x),
						Read(SiteTransportNatural, second).At(c.TermAs[M]("Θ.map(f)"), c.TermAs[E]("θ(C.target(f), x)"))))
			}))
		a.Show(
			"the composite is an isomorphism of sites with "+
				"isomorphisms of sections commuting with the restrictions",
			SiteTransportDef.Intro(By(sites, sections, natural)))
	}),
})}

// TransportRoundTrip — a transport followed by its inverse, in either
// order, is the identity on objects, on morphisms and on sections.
var TransportRoundTrip = transportRoundTripThm{family.Add(registry.ProofEntry{
	Name: "TransportRoundTrip",
	Key:  "prop_e754aafcdae9cf74",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀J:(A → set(set(M))). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀C':category_ops(A, M). " +
			"∀J':(A → set(set(M))). " +
			"∀F':(A → module_ops(B, E)). " +
			"∀res':(M → E → E). " +
			"∀Θ:functor_ops(A, M, A, M). " +
			"∀θ:(A → D → E).",
		Hypotheses: []string{"«site transport»"},
		Conclusion: "(∀W:A. W ∈ C.objects ⇒ functor_compose(C, «inverse», Θ).obj(W) = W) ∧ " +
			"(∀f:M. f ∈ C.morphisms ⇒ functor_compose(C, «inverse», Θ).map(f) = f) ∧ " +
			"(∀W:A. ∀x:D. W ∈ C.objects ∧ x ∈ F(W).carrier ⇒ «inverse sections»(Θ.obj(W), θ(W, x)) = x) ∧ " +
			"(∀V:A. V ∈ C'.objects ⇒ functor_compose(C', Θ, «inverse»).obj(V) = V) ∧ " +
			"(∀g:M. g ∈ C'.morphisms ⇒ functor_compose(C', Θ, «inverse»).map(g) = g) ∧ " +
			"(∀V:A. ∀y:E. " +
			"    V ∈ C'.objects ∧ y ∈ F'(V).carrier ⇒ θ(«inverse».obj(V), «inverse sections»(V, y)) = y)",
		Abbrev: Abbrev{
			{Name: "inverse", Text: "mk_functor(inverse_on(C.objects, Θ.obj), inverse_on(C.morphisms, Θ.map))"},
			{Name: "inverse sections", Text: "λV:A. " +
				"    inverse_on(F(inverse_on(C.objects, Θ.obj, V)).carrier, θ(inverse_on(C.objects, Θ.obj, V)))"},
		},
	}, func(
		a *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		J *Arrow2[A, Set[M], Bool],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		CPrime *Expr[CategoryOps[A, M]],
		JPrime *Arrow2[A, Set[M], Bool],
		FPrime *Arrow[A, ModuleOps[B, E]],
		resPrime *Arrow2[M, E, E],
		Θ *Expr[category.FunctorOps[A, M, A, M]],
		θ *Arrow2[A, D, E],
		transport Fact,
	) {
		iso := Read(IsomorphismOfSitesCategories, Read(SiteTransportSites, transport))
		inverse := a.TermAs[category.FunctorOps[A, M, A, M]]("«inverse»")
		left := a.Conjuncts(
			category.FunctorComposeApply.At(C, inverse, Θ),
			"on objects the left round trip is the preimage after Θ",
			"on morphisms the left round trip is the preimage after Θ")
		right := a.Conjuncts(
			category.FunctorComposeApply.At(CPrime, Θ, inverse),
			"on objects the right round trip is Θ after the preimage",
			"on morphisms the right round trip is Θ after the preimage")
		objects := a.TermAs[Set[A]]("C.objects")
		morphisms := a.TermAs[Set[M]]("C.morphisms")
		obj := a.TermAs[Fun[A, A]]("Θ.obj")
		push := a.TermAs[Fun[M, M]]("Θ.map")
		objectBack := Read(category.IsomorphismOfCategoriesObjectPreimage, iso)
		a.Show(
			"each round trip is the identity",
			SplitConjAll(
				Case(
					"the left round trip fixes the objects of C",
					Derive(func(c *Argument) {
						W := c.FixAs[A]("W")
						c.Show(
							"the preimage of the image of W is W",
							By(
								c.Assume(),
								category.IsomorphismOfCategoriesObjects.Read(iso),
								left[0].At(W),
								functions.InverseOnLeft.At(objects, obj, W)))
					})),
				Case(
					"the left round trip fixes the morphisms of C",
					Derive(func(c *Argument) {
						f := c.FixAs[M]("f")
						c.Show(
							"the preimage of the image of f is f",
							By(
								c.Assume(),
								category.IsomorphismOfCategoriesMorphisms.Read(iso),
								left[1].At(f),
								functions.InverseOnLeft.At(morphisms, push, f)))
					})),
				Case(
					"the left round trip fixes the sections of F",
					Derive(func(c *Argument) {
						W := c.FixAs[A]("W")
						x := c.FixAs[D]("x")
						guard := c.Conjuncts(
							c.Assume(),
							"W is an object of C",
							"x is a section over W")
						back := c.Have(
							"the preimage of the image of W is W",
							"inverse_on(C.objects, Θ.obj, Θ.obj(W)) = W",
							By(
								guard[0],
								category.IsomorphismOfCategoriesObjects.Read(iso),
								functions.InverseOnLeft.At(objects, obj, W)))
						sections := c.Have(
							"θ over W is an isomorphism",
							"module_isomorphism(R, F(W), F'(Θ.obj(W)), θ(W))",
							By(guard[0], Read(SiteTransportSections, transport).At(W)))
						c.Show(
							"the inverse of θ over W undoes θ",
							By(
								Normalized,
								guard[1],
								back,
								c.Unfolded(sections, module_homomorphism.ModuleIsomorphismDef),
								functions.InverseOnLeft.At(c.TermAs[Set[D]]("F(W).carrier"), c.TermAs[Fun[D, E]]("θ(W)"), x)))
					})),
				Case(
					"the right round trip fixes the objects of C'",
					Derive(func(c *Argument) {
						V := c.FixAs[A]("V")
						c.Show(
							"the image of the preimage of V is V",
							By(c.Assume(), right[0].At(V), objectBack.At(V)))
					})),
				Case(
					"the right round trip fixes the morphisms of C'",
					Derive(func(c *Argument) {
						g := c.FixAs[M]("g")
						c.Show(
							"the image of the preimage of g is g",
							By(c.Assume(), right[1].At(g), Read(category.IsomorphismOfCategoriesMorphismPreimage, iso).At(g)))
					})),
				Case(
					"the right round trip fixes the sections of F'",
					Derive(func(c *Argument) {
						V := c.FixAs[A]("V")
						y := c.FixAs[E]("y")
						guard := c.Conjuncts(
							c.Assume(),
							"V is an object of C'",
							"y is a section over V")
						preimage := c.Have(
							"V is the image of its preimage",
							"inverse_on(C.objects, Θ.obj, V) ∈ C.objects ∧ Θ.obj(inverse_on(C.objects, Θ.obj, V)) = V",
							By(guard[0], objectBack.At(V)))
						sections := c.Have(
							"θ over the preimage of V is an isomorphism onto the sections over V",
							"module_isomorphism(R, "+
								"    F(inverse_on(C.objects, Θ.obj, V)), "+
								"    F'(V), "+
								"    θ(inverse_on(C.objects, Θ.obj, V)))",
							By(
								Normalized,
								preimage,
								Read(SiteTransportSections, transport).At(c.TermAs[A]("inverse_on(C.objects, Θ.obj, V)"))))
						c.Show(
							"θ undoes its inverse on the sections over V",
							By(
								guard[1],
								c.Unfolded(sections, module_homomorphism.ModuleIsomorphismDef),
								functions.InverseOnRight.At(
									c.TermAs[Set[D]]("F(inverse_on(C.objects, Θ.obj, V)).carrier"),
									c.TermAs[Fun[D, E]]("θ(inverse_on(C.objects, Θ.obj, V))"),
									y)))
					}))))
	}),
})}
