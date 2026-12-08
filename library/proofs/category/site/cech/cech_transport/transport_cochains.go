// transport_cochains.go — Čech cochains carried along a transport. On the
// tuples of the image family the transported cochain of α is θ of α at
// the preimage tuple, over the preimage's object; off them it is zero.
// It is a cochain of the image family, it is determined by its values at
// the images of tuples, and in every degree it is linear: into the
// product over all tuples it is the family of θ after evaluation at the
// preimage (function_module.IndexedFamilyHom). Since the image of a tuple
// commutes with deleting an entry, the transport commutes with every
// coface and so is a cochain map (cochain_complex.CofaceCochainMap). It
// commutes with maps of coefficients, refinements and the augmentation,
// and two transports compose.

package cech_transport

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/chain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/function_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/category/category"
	"github.com/euc-ai/xugo/library/proofs/category/site/cech/cech_complex"
	"github.com/euc-ai/xugo/library/proofs/category/site/cech/cech_refinement"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/category/site/site_isomorphism"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

// imageTuple is the host type of the tuples of the second category.
type imageTuple = Prod[Nat, Fun[Nat, Prod[N, N]]]

type overlapTuple = Prod[Nat, Fun[Nat, Prod[M, M]]]

// cechTransportCochainValues — the transported cochain of α takes θ of
// α(t) at the image of a tuple t of S, and zero off the tuples of the
// image family.
var cechTransportCochainValues = cechTransportCochainValuesThm{family.Add(registry.ProofEntry{
	Name: "cechTransportCochainValues",
	Key:  "prop_b168e92979dd63ab",
	Build: family.Theorem(Statement{
		Binders: "∀C C':category_ops(A, M). " +
			"∀F':(A → module_ops(B, E)). " +
			"∀Θ:functor_ops(A, M, A, M). " +
			"∀θ:(A → D → E). " +
			"∀S:set(M). " +
			"∀n:num. " +
			"∀α:(prod(num, num → prod(M, M)) → D).",
		Hypotheses: []string{
			"isomorphism_of_categories(C, C', Θ)",
			"S ⊆ C.morphisms",
		},
		Conclusion: "(∀t:prod(num, num → prod(M, M)). " +
			"    t ∈ overlap_tuples(C, S, n) ⇒ " +
			"    overlap_image(Θ, t) ∈ overlap_tuples(C', image(Θ.map, S), n) ∧ " +
			"    «transported»(overlap_image(Θ, t)) = θ(overlap_source(C, t), α(t))) ∧ " +
			"(∀u:prod(num, num → prod(M, M)). " +
			"    u ∉ overlap_tuples(C', image(Θ.map, S), n) ⇒ " +
			"    «transported»(u) = F'(overlap_source(C', u)).zero)",
		Abbrev: Abbrev{
			{Name: "preimage", Text: "inverse_on(overlap_tuples(C, S, n), overlap_image(Θ))"},
			{Name: "transported", Text: "λu:prod(num, num → prod(M, M)). " +
				"    COND(u ∈ overlap_tuples(C', image(Θ.map, S), n), " +
				"        θ(overlap_source(C, «preimage»(u)), α(«preimage»(u))), " +
				"        F'(overlap_source(C', u)).zero)"},
		},
	}, func(
		a *Argument,
		C, CPrime *Expr[CategoryOps[A, M]],
		FPrime *Arrow[A, ModuleOps[B, E]],
		Θ *Expr[FunctorOps[A, M, A, M]],
		θ *Arrow2[A, D, E],
		S *Expr[Set[M]],
		n *Expr[Nat],
		_ *Arrow[overlapTuple, D],
		iso, inMorphisms Fact,
	) {
		inverse := a.Conjuncts(
			GroupPremises(iso, inMorphisms, overlapImageInverse.At(C, CPrime, Θ, S, n)),
			"a tuple of the image family has its preimage",
			"the preimage of the image of a tuple of S is the tuple")
		a.Show(
			"read the transported cochain at the image of a tuple and off the image family",
			SplitConj(
				Case(
					"at the image of a tuple of S it is θ of α at the tuple",
					Derive(func(c *Argument) {
						t := c.FixAs[overlapTuple]("t")
						back := c.Conjuncts(
							c.Have(
								"the image of t is a tuple of the image family whose preimage is t",
								"overlap_image(Θ, t) ∈ overlap_tuples(C', image(Θ.map, S), n) ∧ "+
									"«preimage»(overlap_image(Θ, t)) = t",
								By(c.Assume(), inverse[1].At(t))),
							"the image of t is a tuple of the image family",
							"its preimage is t")
						c.Show(
							"the active branch at the image of t",
							CondRewrite(),
							By(Normalized, back[0], back[1]))
					})),
				Case(
					"off the tuples of the image family it is zero",
					Derive(func(c *Argument) {
						c.FixAs[overlapTuple]("u")
						c.Show(
							"the padding branch",
							CondRewrite(),
							By(c.Assume()))
					}))))
	}),
})}

// cechTransportCochainRestriction — the transported cochain of a cochain
// commutes with pulling a tuple of the image family back along a
// morphism of C': its preimage pulls back along the preimage of the
// morphism, and θ commutes with the restriction.
var cechTransportCochainRestriction = cechTransportCochainRestrictionThm{family.Add(registry.ProofEntry{
	Name: "cechTransportCochainRestriction",
	Key:  "prop_50237141f9d5002b",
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
			"∀S:set(M). " +
			"∀n:num. " +
			"∀α:(prod(num, num → prod(M, M)) → D). " +
			"∀u:prod(num, num → prod(M, M)). " +
			"∀k:M.",
		Hypotheses: []string{
			"«site transport»",
			"S ⊆ C.morphisms",
			"α ∈ site_cech_terms(C, F, res, S, n)",
			"u ∈ overlap_tuples(C', image(Θ.map, S), n)",
			"k ∈ C'.morphisms",
			"C'.target(k) = overlap_source(C', u)",
		},
		Conclusion: "«transported»(overlap_pull(C', u, k)) = res'(k, «transported»(u))",
		Abbrev: Abbrev{
			{Name: "preimage", Text: "inverse_on(overlap_tuples(C, S, n), overlap_image(Θ))"},
			{Name: "transported", Text: "λu:prod(num, num → prod(M, M)). " +
				"    COND(u ∈ overlap_tuples(C', image(Θ.map, S), n), " +
				"        θ(overlap_source(C, «preimage»(u)), α(«preimage»(u))), " +
				"        F'(overlap_source(C', u)).zero)"},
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
		Θ *Expr[FunctorOps[A, M, A, M]],
		θ *Arrow2[A, D, E],
		S *Expr[Set[M]],
		n *Expr[Nat],
		α *Arrow[overlapTuple, D],
		u *Expr[overlapTuple],
		k *Expr[M],
		transport, inMorphisms, cochain, tuple, morphism, lands Fact,
	) {
		iso := a.Have(
			"Θ is an isomorphism of categories",
			"isomorphism_of_categories(C, C', Θ)",
			By(Read(
				site_isomorphism.IsomorphismOfSitesCategories,
				Read(site_isomorphism.SiteTransportSites, transport))))
		functor := category.IsomorphismOfCategoriesFunctor.Read(iso)
		category0 := category.FunctorSourceCategory.Read(functor)
		t := a.TermAs[overlapTuple]("«preimage»(u)")
		h := a.TermAs[M]("inverse_on(C.morphisms, Θ.map, k)")
		W := a.TermAs[A]("overlap_source(C, «preimage»(u))")
		inverse := a.Conjuncts(
			GroupPremises(iso, inMorphisms, overlapImageInverse.At(C, CPrime, Θ, S, n)),
			"a tuple of the image family has its preimage",
			"the preimage of the image of a tuple of S is the tuple")
		back := a.Have(
			"u is the image of its preimage, a tuple of S over an object Θ carries to the object of u",
			"«preimage»(u) ∈ overlap_tuples(C, S, n) ∧ "+
				"overlap_image(Θ, «preimage»(u)) = u ∧ "+
				"overlap_source(C', u) = Θ.obj(overlap_source(C, «preimage»(u)))",
			By(tuple, inverse[0].At(u)))
		arrow := a.Have(
			"k is the image of its preimage, whose target Θ carries to the target of k",
			"inverse_on(C.morphisms, Θ.map, k) ∈ C.morphisms ∧ "+
				"Θ.map(inverse_on(C.morphisms, Θ.map, k)) = k ∧ "+
				"Θ.obj(C.target(inverse_on(C.morphisms, Θ.map, k))) = C'.target(k)",
			By(morphism, Read(category.IsomorphismOfCategoriesMorphismPreimage, iso).At(k)))
		lands0 := a.Have(
			"the preimage of k lands at the object of the preimage of u",
			"C.target(inverse_on(C.morphisms, Θ.map, k)) = overlap_source(C, «preimage»(u))",
			By(
				lands,
				back,
				arrow,
				category.MorphismEnds.Read(category0).AsFact().At(h),
				cech_complex.OverlapSourceObject.At(C, S, n, t),
				category0,
				a.Unfolded(category.IsomorphismOfCategoriesObjects.Read(iso), functions.InjectiveOnDef).At(
					a.TermAs[A]("C.target(inverse_on(C.morphisms, Θ.map, k))"), W)))
		pulled := a.Have(
			"pulling the preimage back along the preimage of k "+
				"gives a tuple of S whose image is the pullback of u",
			"overlap_pull(C, «preimage»(u), inverse_on(C.morphisms, Θ.map, k)) ∈ overlap_tuples(C, S, n) ∧ "+
				"overlap_source(C, overlap_pull(C, «preimage»(u), inverse_on(C.morphisms, Θ.map, k))) = "+
				"C.source(inverse_on(C.morphisms, Θ.map, k)) ∧ "+
				"overlap_image(Θ, overlap_pull(C, «preimage»(u), inverse_on(C.morphisms, Θ.map, k))) = "+
				"overlap_pull(C', u, k)",
			By(
				back,
				arrow,
				lands0,
				category0,
				inMorphisms,
				functor,
				cech_complex.OverlapPullTuple.At(C, S, n, t, h),
				cech_complex.OverlapImagePull.At(C, CPrime, Θ, S, n, t, h)))
		laws := a.Conjuncts(
			a.Simplified(cochain, Fwd(cech_complex.InSiteCechTerms)),
			"α takes sections",
			"α is zero off the tuples",
			"α commutes with pulling back")
		sections, natural := laws[0], laws[2]
		values := a.Conjuncts(
			GroupPremises(
				iso, inMorphisms, cechTransportCochainValues.At(C, CPrime, FPrime, Θ, θ, S, n, α)),
			"at the image of a tuple of S",
			"off the image family")[0]
		section := a.Have(
			"α at the preimage of u is a section over its object",
			"α(«preimage»(u)) ∈ F(overlap_source(C, «preimage»(u))).carrier",
			By(back, sections.At(t)))
		a.Show(
			"θ commutes with the restriction along the preimage of k",
			By(
				back,
				arrow,
				lands0,
				pulled,
				section,
				natural.At(t, h),
				Read(site_isomorphism.SiteTransportNatural, transport).At(h, α.Apply(t)),
				values.At(t),
				values.At(
					a.TermAs[overlapTuple]("overlap_pull(C, «preimage»(u), inverse_on(C.morphisms, Θ.map, k))"))))
	}),
})}

// cechTransportCochainTerms — the transported cochain of a cochain of S
// is a cochain of the image family: it takes sections, since θ is
// linear, vanishes off the tuples, and commutes with pulling back.
var cechTransportCochainTerms = cechTransportCochainTermsThm{family.Add(registry.ProofEntry{
	Name: "cechTransportCochainTerms",
	Key:  "prop_add1174f39cf49b2",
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
			"∀S:set(M). " +
			"∀n:num. " +
			"∀α:(prod(num, num → prod(M, M)) → D).",
		Hypotheses: []string{
			"«site transport»",
			"S ⊆ C.morphisms",
			"α ∈ site_cech_terms(C, F, res, S, n)",
		},
		Conclusion: "«transported» ∈ site_cech_terms(C', F', res', image(Θ.map, S), n)",
		Abbrev: Abbrev{
			{Name: "preimage", Text: "inverse_on(overlap_tuples(C, S, n), overlap_image(Θ))"},
			{Name: "transported", Text: "λu:prod(num, num → prod(M, M)). " +
				"    COND(u ∈ overlap_tuples(C', image(Θ.map, S), n), " +
				"        θ(overlap_source(C, «preimage»(u)), α(«preimage»(u))), " +
				"        F'(overlap_source(C', u)).zero)"},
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
		Θ *Expr[FunctorOps[A, M, A, M]],
		θ *Arrow2[A, D, E],
		S *Expr[Set[M]],
		n *Expr[Nat],
		α *Arrow[overlapTuple, D],
		transport, inMorphisms, cochain Fact,
	) {
		iso := a.Have(
			"Θ is an isomorphism of categories",
			"isomorphism_of_categories(C, C', Θ)",
			By(Read(
				site_isomorphism.IsomorphismOfSitesCategories,
				Read(site_isomorphism.SiteTransportSites, transport))))
		category0 := category.FunctorSourceCategory.Read(category.IsomorphismOfCategoriesFunctor.Read(iso))
		inverse := a.Conjuncts(
			GroupPremises(iso, inMorphisms, overlapImageInverse.At(C, CPrime, Θ, S, n)),
			"a tuple of the image family has its preimage",
			"the preimage of the image of a tuple of S is the tuple")
		natural := a.Have(
			"the transported cochain commutes with pulling back",
			Statement{
				Binders: "∀u:prod(num, num → prod(M, M)). ∀k:M.",
				Hypotheses: []string{
					"u ∈ overlap_tuples(C', image(Θ.map, S), n)",
					"k ∈ C'.morphisms",
					"C'.target(k) = overlap_source(C', u)",
				},
				Conclusion: "«transported»(overlap_pull(C', u, k)) = res'(k, «transported»(u))",
			},
			Derive(func(c *Argument) {
				u, k := c.FixAs[overlapTuple]("u"), c.FixAs[M]("k")
				guard := c.Conjuncts(
					c.Assume(),
					"u is a tuple of the image family",
					"k is a morphism of C'",
					"k lands at the object of u")
				c.Show(
					"at the preimage",
					By(
						Normalized,
						GroupPremises(
							transport,
							inMorphisms,
							cochain,
							guard[0],
							guard[1],
							guard[2],
							At(
								cechTransportCochainRestriction,
								R,
								C,
								J,
								F,
								res,
								CPrime,
								JPrime,
								FPrime,
								resPrime,
								Θ,
								θ,
								S,
								n,
								c.TermAs[Fun[overlapTuple, D]]("α"),
								u,
								k))))
			}))
		sections := a.Conjuncts(
			a.Simplified(cochain, Fwd(cech_complex.InSiteCechTerms)),
			"α takes sections",
			"α is zero off the tuples",
			"α commutes with pulling back")
		inside := a.Have(
			"at a tuple of the image family the transported cochain is a section",
			Statement{
				Binders: "∀u:prod(num, num → prod(M, M)).",
				Hypotheses: []string{
					"u ∈ overlap_tuples(C', image(Θ.map, S), n)",
				},
				Conclusion: "«transported»(u) ∈ F'(overlap_source(C', u)).carrier",
			},
			Derive(func(c *Argument) {
				u := c.FixAs[overlapTuple]("u")
				tuple := c.Assume()
				t := c.TermAs[overlapTuple]("«preimage»(u)")
				W := c.TermAs[A]("overlap_source(C, «preimage»(u))")
				back := c.Have(
					"u is the image of its preimage, over an object Θ carries to the object of u",
					"«preimage»(u) ∈ overlap_tuples(C, S, n) ∧ "+
						"overlap_source(C', u) = Θ.obj(overlap_source(C, «preimage»(u)))",
					By(tuple, inverse[0].At(u)))
				iso := c.Have(
					"θ over the object of the preimage is an isomorphism",
					"module_isomorphism(R, "+
						"    F(overlap_source(C, «preimage»(u))), "+
						"    F'(Θ.obj(overlap_source(C, «preimage»(u)))), "+
						"    θ(overlap_source(C, «preimage»(u))))",
					By(
						back,
						category0,
						cech_complex.OverlapSourceObject.At(C, S, n, t),
						Read(site_isomorphism.SiteTransportSections, transport).At(W)))
				linear := c.Have(
					"so it is linear",
					"module_homomorphism(R, "+
						"    F(overlap_source(C, «preimage»(u))), "+
						"    F'(Θ.obj(overlap_source(C, «preimage»(u)))), "+
						"    θ(overlap_source(C, «preimage»(u))))",
					By(c.Unfolded(iso, module_homomorphism.ModuleIsomorphismDef)))
				c.Show(
					"θ carries α at the preimage to a section",
					CondRewrite(),
					By(tuple, back, sections[0].At(t), module_homomorphism.HomIn.Read(linear).AsFact().At(α.Apply(t))))
			}))
		values := a.Conjuncts(
			GroupPremises(
				iso, inMorphisms, cechTransportCochainValues.At(C, CPrime, FPrime, Θ, θ, S, n, α)),
			"at the image of a tuple of S",
			"off the image family")
		a.Show(
			"it takes sections, vanishes off the tuples and commutes with pulling back",
			By(
				inside,
				values[1],
				natural,
				cech_complex.InSiteCechTerms.At(
					CPrime,
					FPrime,
					resPrime,
					a.TermAs[Set[M]]("image(Θ.map, S)"),
					n,
					a.TermAs[Fun[overlapTuple, E]]("«transported»"))))
	}),
})}

// cechTransportDegreeLinear — in each degree the transport of cochains is
// linear: into the product over all tuples of the image family its
// coordinate at a tuple is θ after evaluation at the preimage, and it
// lands in the cochains.
var cechTransportDegreeLinear = cechTransportDegreeLinearThm{family.Add(registry.ProofEntry{
	Name: "cechTransportDegreeLinear",
	Key:  "prop_2d9ac8d7411d28e7",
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
			"∀S:set(M). " +
			"∀n:num.",
		Hypotheses: []string{
			"module_site_presheaf(R, C, F, res)",
			"«site transport»",
			"S ⊆ C.morphisms",
		},
		Conclusion: "module_homomorphism(R, " +
			"    complex_module(site_cech_complex(R, C, F, res, S), n), " +
			"    complex_module(site_cech_complex(R, C', F', res', image(Θ.map, S)), n), " +
			"    «transport»)",
		Abbrev: Abbrev{
			{Name: "preimage", Text: "inverse_on(overlap_tuples(C, S, n), overlap_image(Θ))"},
			{Name: "transport", Text: "λα:(prod(num, num → prod(M, M)) → D). λu:prod(num, num → prod(M, M)). " +
				"    COND(u ∈ overlap_tuples(C', image(Θ.map, S), n), " +
				"        θ(overlap_source(C, «preimage»(u)), α(«preimage»(u))), " +
				"        F'(overlap_source(C', u)).zero)"},
			{Name: "all'", Text: "{u:prod(num, num → prod(M, M)) | " +
				"    u ∈ overlap_tuples(C', image(Θ.map, S), fst(u))}"},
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
		Θ *Expr[FunctorOps[A, M, A, M]],
		θ *Arrow2[A, D, E],
		S *Expr[Set[M]],
		n *Expr[Nat],
		presheaf, transport, inMorphisms Fact,
	) {
		iso := Read(
			site_isomorphism.IsomorphismOfSitesCategories, Read(site_isomorphism.SiteTransportSites, transport))
		category0 := category.FunctorSourceCategory.Read(category.IsomorphismOfCategoriesFunctor.Read(iso))
		imageS := a.TermAs[Set[M]]("image(Θ.map, S)")
		source := a.TermAs[ModuleOps[B, Fun[overlapTuple, D]]](
			"complex_module(site_cech_complex(R, C, F, res, S), n)")
		target := a.Have(
			"F' is a presheaf of modules",
			"module_site_presheaf(R, C', F', res')",
			By(
				presheaf,
				transport,
				site_isomorphism.TransportTargetPresheaf.At(
					R, C, J, F, res, CPrime, JPrime, FPrime, resPrime, Θ, θ)))
		imageMorphisms := a.Have(
			"the image family consists of morphisms of C'",
			"image(Θ.map, S) ⊆ C'.morphisms",
			By(
				Normalized,
				category.IsomorphismOfCategoriesMorphismsOnto.Read(iso),
				inMorphisms,
				set_image.ImageSubset.At(a.TermAs[Fun[M, M]]("Θ.map"), S, a.TermAs[Set[M]]("C.morphisms"))))
		inverse := a.Conjuncts(
			GroupPremises(iso, inMorphisms, overlapImageInverse.At(C, CPrime, Θ, S, n)),
			"a tuple of the image family has its preimage",
			"the preimage of the image of a tuple of S is the tuple")
		coordinates := a.Have(
			"at a tuple of the image family the coordinate is "+
				"θ after evaluation at the preimage, which is linear",
			Statement{
				Binders:    "∀u:prod(num, num → prod(M, M)).",
				Hypotheses: []string{"u ∈ overlap_tuples(C', image(Θ.map, S), n)"},
				Conclusion: "module_homomorphism(R, " +
					"    complex_module(site_cech_complex(R, C, F, res, S), n), " +
					"    F'(overlap_source(C', u)), " +
					"    λα:(prod(num, num → prod(M, M)) → D). θ(overlap_source(C, «preimage»(u)), α(«preimage»(u))))",
			},
			Derive(func(b *Argument) {
				u := b.FixAs[overlapTuple]("u")
				tuple := b.Assume()
				t := b.TermAs[overlapTuple]("«preimage»(u)")
				W := b.TermAs[A]("overlap_source(C, «preimage»(u))")
				evaluate := b.TermAs[Fun[Fun[overlapTuple, D], D]](
					"λα:(prod(num, num → prod(M, M)) → D). α(«preimage»(u))")
				front := b.TermAs[Fun[D, E]]("θ(overlap_source(C, «preimage»(u)))")
				back := b.Have(
					"u is the image of its preimage, over an object Θ carries to the object of u",
					"«preimage»(u) ∈ overlap_tuples(C, S, n) ∧ "+
						"overlap_source(C', u) = Θ.obj(overlap_source(C, «preimage»(u)))",
					By(tuple, inverse[0].At(u)))
				evaluation := b.Have(
					"evaluation at the preimage is linear",
					"module_homomorphism(R, "+
						"    complex_module(site_cech_complex(R, C, F, res, S), n), "+
						"    F(overlap_source(C, «preimage»(u))), "+
						"    λα:(prod(num, num → prod(M, M)) → D). α(«preimage»(u)))",
					By(back, presheaf, inMorphisms, cech_complex.CechEvaluationLinear.At(R, C, F, res, S, n, t)))
				sections := b.Have(
					"θ over the object of the preimage is linear",
					"module_homomorphism(R, "+
						"    F(overlap_source(C, «preimage»(u))), "+
						"    F'(Θ.obj(overlap_source(C, «preimage»(u)))), "+
						"    θ(overlap_source(C, «preimage»(u))))",
					By(
						back,
						category0,
						cech_complex.OverlapSourceObject.At(C, S, n, t),
						Read(site_isomorphism.SiteTransportSections, transport).At(W),
						module_homomorphism.ModuleIsomorphismDef))
				composite := b.Have(
					"θ after evaluation is linear",
					"module_homomorphism(R, "+
						"    complex_module(site_cech_complex(R, C, F, res, S), n), "+
						"    F'(Θ.obj(overlap_source(C, «preimage»(u)))), "+
						"    θ(overlap_source(C, «preimage»(u))) ∘ "+
						"    (λα:(prod(num, num → prod(M, M)) → D). α(«preimage»(u))))",
					By(
						evaluation,
						sections,
						module_homomorphism.HomCompose.At(
							R,
							source,
							F.Apply(W),
							b.TermAs[ModuleOps[B, E]]("F'(Θ.obj(overlap_source(C, «preimage»(u))))"),
							evaluate,
							front)))
				b.Show(
					"it is that composite",
					By(
						back,
						composite,
						b.Have(
							"the coordinate agrees with the composite",
							Statement{
								Binders: "∀α:(prod(num, num → prod(M, M)) → D).",
								Hypotheses: []string{
									"α ∈ complex_module(site_cech_complex(R, C, F, res, S), n).carrier",
								},
								Conclusion: "(λβ:(prod(num, num → prod(M, M)) → D). " +
									"    θ(overlap_source(C, «preimage»(u)), β(«preimage»(u))))(α) = " +
									"(θ(overlap_source(C, «preimage»(u))) ∘ " +
									"    (λβ:(prod(num, num → prod(M, M)) → D). β(«preimage»(u))))(α)",
							},
							Simp(Fwd(functions.ComposeApply)),
							Basic()),
						module_homomorphism.HomCongruence.At(
							R,
							source,
							b.TermAs[ModuleOps[B, E]]("F'(Θ.obj(overlap_source(C, «preimage»(u))))"),
							b.TermAs[Fun[Fun[overlapTuple, D], E]](
								"θ(overlap_source(C, «preimage»(u))) ∘ (λβ:(prod(num, num → prod(M, M)) → D). β(«preimage»(u)))"),
							b.TermAs[Fun[Fun[overlapTuple, D], E]](
								"λβ:(prod(num, num → prod(M, M)) → D). θ(overlap_source(C, «preimage»(u)), β(«preimage»(u)))"))))
			}))
		modules := a.Have(
			"over every tuple of the image family the sections of F' form a module",
			"∀u:prod(num, num → prod(M, M)). u ∈ «all'» ⇒ module_on(R, F'(overlap_source(C', u)))",
			Derive(func(b *Argument) {
				u := b.FixAs[overlapTuple]("u")
				tuple := b.Assume()
				b.Show(
					"the tuple lives over an object",
					BySets(tuple, target, cech_complex.CechCoordinateModule.At(R, CPrime, FPrime, resPrime, imageS, u)))
			}))
		inclusion := a.Have(
			"the tuples of degree n are among all tuples",
			"overlap_tuples(C', image(Θ.map, S), n) ⊆ «all'»",
			Simp(Fwd(set_basic.SubsetDef)),
			Derive(func(b *Argument) {
				u := b.FixAs[overlapTuple]("u")
				tuple := b.Assume()
				b.Show(
					"a tuple records its degree",
					BySets(
						tuple,
						b.Have(
							"u records its degree",
							"fst(u) = n",
							By(tuple, cech_complex.InOverlapTuples.At(CPrime, imageS, n, u)))))
			}))
		ambient := a.Have(
			"into the product over all tuples the transport is linear",
			"module_homomorphism(R, "+
				"    complex_module(site_cech_complex(R, C, F, res, S), n), "+
				"    indexed_product_module(«all'», λu:prod(num, num → prod(M, M)). F'(overlap_source(C', u))), "+
				"    «transport»)",
			By(
				presheaf,
				inMorphisms,
				coordinates,
				modules,
				inclusion,
				cech_complex.CechDegreeModuleOn.At(R, C, F, res, S, n),
				function_module.IndexedFamilyHom.At(R,
					source,
					a.TermAs[Set[overlapTuple]]("«all'»"),
					a.TermAs[Set[overlapTuple]]("overlap_tuples(C', image(Θ.map, S), n)"),
					a.TermAs[Fun[overlapTuple, ModuleOps[B, E]]](
						"λu:prod(num, num → prod(M, M)). F'(overlap_source(C', u))"),
					a.TermAs[Fun2[overlapTuple, Fun[overlapTuple, D], E]](
						"λu:prod(num, num → prod(M, M)). λα:(prod(num, num → prod(M, M)) → D). "+
							"    θ(overlap_source(C, «preimage»(u)), α(«preimage»(u)))"))))
		cochains := a.Have(
			"the transport of a cochain is a cochain of the image family",
			Statement{
				Binders: "∀α:(prod(num, num → prod(M, M)) → D).",
				Hypotheses: []string{
					"α ∈ complex_module(site_cech_complex(R, C, F, res, S), n).carrier",
				},
				Conclusion: "«transport»(α) ∈ site_cech_terms(C', F', res', image(Θ.map, S), n)",
			},
			Derive(func(b *Argument) {
				α := b.FixAs[Fun[overlapTuple, D]]("α")
				b.Show(
					"by the transported cochain",
					By(
						transport,
						inMorphisms,
						b.Assume(),
						cech_complex.CechDegreeOperations.At(R, C, F, res, S, n),
						At(
							cechTransportCochainTerms,
							R,
							C,
							J,
							F,
							res,
							CPrime,
							JPrime,
							FPrime,
							resPrime,
							Θ,
							θ,
							S,
							n,
							α)))
			}))
		corestricted := a.Have(
			"so it is linear into the cochains of the image family",
			"module_homomorphism(R, "+
				"    complex_module(site_cech_complex(R, C, F, res, S), n), "+
				"    restrict_module(indexed_product_module(«all'», "+
				"            λu:prod(num, num → prod(M, M)). F'(overlap_source(C', u))), "+
				"        site_cech_terms(C', F', res', image(Θ.map, S), n)), "+
				"    «transport»)",
			By(
				ambient,
				target,
				imageMorphisms,
				cochains,
				cech_complex.CechDegreeSubmodule.At(R, CPrime, FPrime, resPrime, imageS, n),
				module_homomorphism.HomCorestrict.At(
					R,
					source,
					a.TermAs[ModuleOps[B, Fun[overlapTuple, E]]](
						"indexed_product_module(«all'», λu:prod(num, num → prod(M, M)). F'(overlap_source(C', u)))"),
					a.TermAs[Fun[Fun[overlapTuple, D], Fun[overlapTuple, E]]]("«transport»"),
					a.TermAs[Set[Fun[overlapTuple, E]]]("site_cech_terms(C', F', res', image(Θ.map, S), n)"))))
		a.Show(
			"which is the module of cochains of degree n of the image family",
			By(corestricted, cech_complex.SiteCechDegreeModule.At(R, CPrime, FPrime, resPrime, imageS, n)))
	}),
})}

// cechTransportCoface — the transport of cochains commutes with every
// coface: deleting an entry of a tuple commutes with its image.
var cechTransportCoface = cechTransportCofaceThm{family.Add(registry.ProofEntry{
	Name: "cechTransportCoface",
	Key:  "prop_a6d6f5b8ee915685",
	Build: family.Theorem(Statement{
		Binders: "∀C C':category_ops(A, M). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀F':(A → module_ops(B, E)). " +
			"∀Θ:functor_ops(A, M, A, M). " +
			"∀θ:(A → D → E). " +
			"∀S:set(M). " +
			"∀n i:num. " +
			"∀α:(prod(num, num → prod(M, M)) → D).",
		Hypotheses: []string{
			"isomorphism_of_categories(C, C', Θ)",
			"S ⊆ C.morphisms",
		},
		Conclusion: "«transported»(n + 1, «coface»(n, i, α)) = «image coface»(n, i, «transported»(n, α))",
		Abbrev: Abbrev{
			{Name: "preimage", Text: "λk:num. inverse_on(overlap_tuples(C, S, k), overlap_image(Θ))"},
			{Name: "transported", Text: "λk:num. " +
				"λβ:(prod(num, num → prod(M, M)) → D). " +
				"λu:prod(num, num → prod(M, M)). " +
				"    COND(u ∈ overlap_tuples(C', image(Θ.map, S), k), " +
				"        θ(overlap_source(C, «preimage»(k, u)), β(«preimage»(k, u))), " +
				"        F'(overlap_source(C', u)).zero)"},
			{Name: "image coface", Text: "λn:num. " +
				"λi:num. " +
				"λβ:(prod(num, num → prod(M, M)) → E). " +
				"λu:prod(num, num → prod(M, M)). " +
				"    COND(u ∈ overlap_tuples(C', image(Θ.map, S), n + 1), " +
				"        β(overlap_delete(u, i)), " +
				"        F'(overlap_source(C', u)).zero)"},
		},
	}, func(
		a *Argument,
		C, CPrime *Expr[CategoryOps[A, M]],
		F *Arrow[A, ModuleOps[B, D]],
		FPrime *Arrow[A, ModuleOps[B, E]],
		Θ *Expr[FunctorOps[A, M, A, M]],
		θ *Arrow2[A, D, E],
		S *Expr[Set[M]],
		n, i *Expr[Nat],
		α *Arrow[overlapTuple, D],
		iso, inMorphisms Fact,
	) {
		next := a.TermAs[Nat]("n + 1")
		inverse := a.Conjuncts(
			GroupPremises(iso, inMorphisms, overlapImageInverse.At(C, CPrime, Θ, S, next)),
			"a tuple of the image family has its preimage",
			"the preimage of the image of a tuple of S is the tuple")
		values := a.Conjuncts(
			GroupPremises(
				iso, inMorphisms, cechTransportCochainValues.At(C, CPrime, FPrime, Θ, θ, S, n, α)),
			"at the image of a tuple of S",
			"off the image family")[0]
		a.Do(Funext())
		u := a.FixAs[overlapTuple]("u")
		a.Cases(a.Term("u ∈ overlap_tuples(C', image(Θ.map, S), n + 1)"))
		a.When(
			"at a tuple of degree n + 1 both sides read α at the face of its preimage",
			func(b *Argument, tuple Fact) {
				t := b.TermAs[overlapTuple]("«preimage»(n + 1, u)")
				back := b.Have(
					"u is the image of its preimage, a tuple of S of degree n + 1",
					"«preimage»(n + 1, u) ∈ overlap_tuples(C, S, n + 1) ∧ overlap_image(Θ, «preimage»(n + 1, u)) = u",
					By(tuple, inverse[0].At(u)))
				degree := b.Have(
					"the preimage has positive degree",
					"0 < fst(«preimage»(n + 1, u))",
					ByArith(b.Have(
						"the preimage has degree n + 1",
						"fst(«preimage»(n + 1, u)) = n + 1",
						By(back, cech_complex.InOverlapTuples.At(C, S, next, t)))))
				face := b.Have(
					"its face is a tuple of degree n over the same object",
					"overlap_delete(«preimage»(n + 1, u), i) ∈ overlap_tuples(C, S, n) ∧ "+
						"overlap_source(C, overlap_delete(«preimage»(n + 1, u), i)) = "+
						"overlap_source(C, «preimage»(n + 1, u))",
					By(back, cech_complex.OverlapFaceTuple.At(C, S, n, i, t)))
				commute := b.Have(
					"the image of the face is the face of u",
					"overlap_image(Θ, overlap_delete(«preimage»(n + 1, u), i)) = overlap_delete(u, i)",
					By(back, degree, cech_complex.OverlapImageDelete.At(Θ, t, i)))
				b.Show(
					"θ of α at the face",
					CondRewrite(),
					By(
						tuple,
						back,
						face,
						commute,
						values.At(b.TermAs[overlapTuple]("overlap_delete(«preimage»(n + 1, u), i)"))))
			})
		a.Otherwise(
			"off the tuples of degree n + 1 both sides are zero",
			func(b *Argument, off Fact) {
				b.Show(
					"the padding",
					CondRewrite(),
					By(off))
			})
	}),
})}

// cechTransportCochainMap — the transport of cochains is a cochain map of
// Čech complexes: it is linear in every degree and commutes with every
// coface, so with their alternating sums.
var cechTransportCochainMap = cechTransportCochainMapThm{family.Add(registry.ProofEntry{
	Name: "cechTransportCochainMap",
	Key:  "prop_794a2a654221ec19",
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
			"∀S:set(M).",
		Hypotheses: []string{
			"module_site_presheaf(R, C, F, res)",
			"«site transport»",
			"S ⊆ C.morphisms",
		},
		Conclusion: "cochain_map(R, site_cech_complex(R, C, F, res, S), «image complex», «transported»)",
		Abbrev: Abbrev{
			{Name: "image complex", Text: "site_cech_complex(R, C', F', res', image(Θ.map, S))"},
			{Name: "preimage", Text: "λk:num. inverse_on(overlap_tuples(C, S, k), overlap_image(Θ))"},
			{Name: "transported", Text: "λk:num. " +
				"λβ:(prod(num, num → prod(M, M)) → D). " +
				"λu:prod(num, num → prod(M, M)). " +
				"    COND(u ∈ overlap_tuples(C', image(Θ.map, S), k), " +
				"        θ(overlap_source(C, «preimage»(k, u)), β(«preimage»(k, u))), " +
				"        F'(overlap_source(C', u)).zero)"},
			{Name: "image coface", Text: "λn:num. " +
				"λi:num. " +
				"λβ:(prod(num, num → prod(M, M)) → E). " +
				"λu:prod(num, num → prod(M, M)). " +
				"    COND(u ∈ overlap_tuples(C', image(Θ.map, S), n + 1), " +
				"        β(overlap_delete(u, i)), " +
				"        F'(overlap_source(C', u)).zero)"},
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
		Θ *Expr[FunctorOps[A, M, A, M]],
		θ *Arrow2[A, D, E],
		S *Expr[Set[M]],
		presheaf, transport, inMorphisms Fact,
	) {
		iso := Read(
			site_isomorphism.IsomorphismOfSitesCategories, Read(site_isomorphism.SiteTransportSites, transport))
		target := a.Have(
			"F' is a presheaf of modules",
			"module_site_presheaf(R, C', F', res')",
			By(
				presheaf,
				transport,
				site_isomorphism.TransportTargetPresheaf.At(
					R, C, J, F, res, CPrime, JPrime, FPrime, resPrime, Θ, θ)))
		imageMorphisms := a.Have(
			"the image family consists of morphisms of C'",
			"image(Θ.map, S) ⊆ C'.morphisms",
			By(
				Normalized,
				category.IsomorphismOfCategoriesMorphismsOnto.Read(iso),
				inMorphisms,
				set_image.ImageSubset.At(a.TermAs[Fun[M, M]]("Θ.map"), S, a.TermAs[Set[M]]("C.morphisms"))))
		a.Show(
			"a linear map commuting with every coface is a cochain map",
			By(
				a.Have(
					"the cofaces on S are linear",
					Statement{
						Binders:    "∀n i:num.",
						Hypotheses: []string{"i ≤ n + 1"},
						Conclusion: "module_homomorphism(R, " +
							"    complex_module(site_cech_complex(R, C, F, res, S), n), " +
							"    complex_module(site_cech_complex(R, C, F, res, S), n + 1), " +
							"    «coface»(n, i))",
					},
					By(presheaf, inMorphisms, cech_complex.CechCofaceLinear)),
				a.Have(
					"the transport is linear in every degree",
					"∀n:num. "+
						"    module_homomorphism(R, "+
						"        complex_module(site_cech_complex(R, C, F, res, S), n), "+
						"        complex_module(«image complex», n), "+
						"        «transported»(n))",
					By(presheaf, transport, inMorphisms, cechTransportDegreeLinear)),
				a.Have(
					"the transport commutes with every coface",
					Statement{
						Binders:    "∀n i:num. ∀α:(prod(num, num → prod(M, M)) → D).",
						Hypotheses: []string{"α ∈ site_cech_complex(R, C, F, res, S).terms(n)", "i ≤ n + 1"},
						Conclusion: "«transported»(n + 1, «coface»(n, i, α)) = «image coface»(n, i, «transported»(n, α))",
					},
					By(iso, inMorphisms, cechTransportCoface)),
				a.Have(
					"the differential on S is the alternating sum of its cofaces",
					Statement{
						Binders:    "∀n:num. ∀α:(prod(num, num → prod(M, M)) → D).",
						Hypotheses: []string{"α ∈ site_cech_complex(R, C, F, res, S).terms(n)"},
						Conclusion: "site_cech_complex(R, C, F, res, S).d(n, α) = " +
							"module_sum(site_cech_complex(R, C, F, res, S).add, " +
							"    site_cech_complex(R, C, F, res, S).zero, " +
							"    0 .. n + 1, " +
							"    λi:num. " +
							"        site_cech_complex(R, C, F, res, S).smul(alternating_sign(R.one, R.neg, i), " +
							"            «coface»(n, i, α)))",
					},
					By(presheaf, inMorphisms, cech_complex.CechDifferentialAlternating)),
				a.Have(
					"so is the differential on the image family",
					Statement{
						Binders:    "∀n:num. ∀β:(prod(num, num → prod(M, M)) → E).",
						Hypotheses: []string{"β ∈ «image complex».terms(n)"},
						Conclusion: "«image complex».d(n, β) = " +
							"module_sum(«image complex».add, " +
							"    «image complex».zero, " +
							"    0 .. n + 1, " +
							"    λi:num. «image complex».smul(alternating_sign(R.one, R.neg, i), «image coface»(n, i, β)))",
					},
					By(target, imageMorphisms, cech_complex.CechDifferentialAlternating)),
				cochain_complex.CofaceCochainMap.At(R,
					a.TermAs[chain_complex.ComplexOps[B, Fun[overlapTuple, D]]]("site_cech_complex(R, C, F, res, S)"),
					a.TermAs[chain_complex.ComplexOps[B, Fun[overlapTuple, E]]]("«image complex»"),
					a.TermAs[Fun3[Nat, Nat, Fun[overlapTuple, D], Fun[overlapTuple, D]]]("«coface»"),
					a.TermAs[Fun3[Nat, Nat, Fun[overlapTuple, E], Fun[overlapTuple, E]]]("«image coface»"),
					a.TermAs[Fun2[Nat, Fun[overlapTuple, D], Fun[overlapTuple, E]]]("«transported»"))))
	}),
})}

// transportCocycles — the transport of cochains carries cocycles to
// cocycles and coboundaries to coboundaries, being a cochain map.
var transportCocycles = transportCocyclesThm{family.Add(registry.ProofEntry{
	Name: "transportCocycles",
	Key:  "prop_5d57bc623298a138",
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
			"∀S:set(M). " +
			"∀n:num.",
		Hypotheses: []string{
			"module_site_presheaf(R, C, F, res)",
			"«site transport»",
			"S ⊆ C.morphisms",
		},
		Conclusion: "(∀α:(prod(num, num → prod(M, M)) → D). " +
			"    α ∈ cocycles(site_cech_complex(R, C, F, res, S), n) ⇒ " +
			"    «transported»(n, α) ∈ cocycles(«image complex», n)) ∧ " +
			"(∀α:(prod(num, num → prod(M, M)) → D). " +
			"    α ∈ coboundaries(site_cech_complex(R, C, F, res, S), n) ⇒ " +
			"    «transported»(n, α) ∈ coboundaries(«image complex», n))",
		Abbrev: Abbrev{
			{Name: "image complex", Text: "site_cech_complex(R, C', F', res', image(Θ.map, S))"},
			{Name: "preimage", Text: "λk:num. inverse_on(overlap_tuples(C, S, k), overlap_image(Θ))"},
			{Name: "transported", Text: "λk:num. " +
				"λβ:(prod(num, num → prod(M, M)) → D). " +
				"λu:prod(num, num → prod(M, M)). " +
				"    COND(u ∈ overlap_tuples(C', image(Θ.map, S), k), " +
				"        θ(overlap_source(C, «preimage»(k, u)), β(«preimage»(k, u))), " +
				"        F'(overlap_source(C', u)).zero)"},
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
		Θ *Expr[FunctorOps[A, M, A, M]],
		θ *Arrow2[A, D, E],
		S *Expr[Set[M]],
		n *Expr[Nat],
		presheaf, transport, inMorphisms Fact,
	) {
		iso := Read(
			site_isomorphism.IsomorphismOfSitesCategories, Read(site_isomorphism.SiteTransportSites, transport))
		imageS := a.TermAs[Set[M]]("image(Θ.map, S)")
		target := a.Have(
			"F' is a presheaf of modules",
			"module_site_presheaf(R, C', F', res')",
			By(
				presheaf,
				transport,
				site_isomorphism.TransportTargetPresheaf.At(
					R, C, J, F, res, CPrime, JPrime, FPrime, resPrime, Θ, θ)))
		imageMorphisms := a.Have(
			"the image family consists of morphisms of C'",
			"image(Θ.map, S) ⊆ C'.morphisms",
			By(
				Normalized,
				category.IsomorphismOfCategoriesMorphismsOnto.Read(iso),
				inMorphisms,
				set_image.ImageSubset.At(a.TermAs[Fun[M, M]]("Θ.map"), S, a.TermAs[Set[M]]("C.morphisms"))))
		source := a.Have(
			"the Čech cochains on S are a complex",
			"cochain_complex(R, site_cech_complex(R, C, F, res, S))",
			By(presheaf, inMorphisms, cech_complex.SiteCechComplex.At(R, C, F, res, S)))
		a.Show(
			"a cochain map carries cocycles to cocycles and coboundaries to coboundaries",
			By(
				a.Have(
					"the Čech cochains on the image family are a complex",
					"cochain_complex(R, «image complex»)",
					By(target, imageMorphisms, cech_complex.SiteCechComplex.At(R, CPrime, FPrime, resPrime, imageS))),
				a.Have(
					"the transport is a cochain map",
					"cochain_map(R, site_cech_complex(R, C, F, res, S), «image complex», «transported»)",
					By(
						presheaf,
						transport,
						inMorphisms,
						cechTransportCochainMap.At(R, C, J, F, res, CPrime, JPrime, FPrime, resPrime, Θ, θ, S))),
				At(cochain_complex.CochainMapCocycles.Read(source),
					a.TermAs[chain_complex.ComplexOps[B, Fun[overlapTuple, E]]]("«image complex»"),
					a.TermAs[Fun2[Nat, Fun[overlapTuple, D], Fun[overlapTuple, E]]]("«transported»"),
					n)))
	}),
})}

// transportCochainDetermined — a cochain of the image family is the
// transported cochain of α as soon as it takes θ of α(t) at the image of
// each tuple t of S: every tuple of the image family is such an image.
var transportCochainDetermined = transportCochainDeterminedThm{family.Add(registry.ProofEntry{
	Name: "transportCochainDetermined",
	Key:  "prop_c507444213f23a8b",
	Build: family.Theorem(Statement{
		Binders: "∀C C':category_ops(A, M). " +
			"∀F':(A → module_ops(B, E)). " +
			"∀res':(M → E → E). " +
			"∀Θ:functor_ops(A, M, A, M). " +
			"∀θ:(A → D → E). " +
			"∀S:set(M). " +
			"∀n:num. " +
			"∀α:(prod(num, num → prod(M, M)) → D). " +
			"∀β:(prod(num, num → prod(M, M)) → E).",
		Hypotheses: []string{
			"isomorphism_of_categories(C, C', Θ)",
			"S ⊆ C.morphisms",
			"β ∈ site_cech_terms(C', F', res', image(Θ.map, S), n)",
			"∀t:prod(num, num → prod(M, M)). " +
				"    t ∈ overlap_tuples(C, S, n) ⇒ β(overlap_image(Θ, t)) = θ(overlap_source(C, t), α(t))",
		},
		Conclusion: "β = «transported»",
		Abbrev: Abbrev{
			{Name: "preimage", Text: "inverse_on(overlap_tuples(C, S, n), overlap_image(Θ))"},
			{Name: "transported", Text: "λu:prod(num, num → prod(M, M)). " +
				"    COND(u ∈ overlap_tuples(C', image(Θ.map, S), n), " +
				"        θ(overlap_source(C, «preimage»(u)), α(«preimage»(u))), " +
				"        F'(overlap_source(C', u)).zero)"},
		},
	}, func(
		a *Argument,
		C, CPrime *Expr[CategoryOps[A, M]],
		FPrime *Arrow[A, ModuleOps[B, E]],
		resPrime *Arrow2[M, E, E],
		Θ *Expr[FunctorOps[A, M, A, M]],
		θ *Arrow2[A, D, E],
		S *Expr[Set[M]],
		n *Expr[Nat],
		α *Arrow[overlapTuple, D],
		β *Arrow[overlapTuple, E],
		iso, inMorphisms, cochain, values Fact,
	) {
		inverse := a.Conjuncts(
			GroupPremises(iso, inMorphisms, overlapImageInverse.At(C, CPrime, Θ, S, n)),
			"a tuple of the image family has its preimage",
			"the preimage of the image of a tuple of S is the tuple")
		transported := a.Conjuncts(
			GroupPremises(
				iso, inMorphisms, cechTransportCochainValues.At(C, CPrime, FPrime, Θ, θ, S, n, α)),
			"at the image of a tuple of S",
			"off the image family")
		padding := a.Have(
			"β is zero off the tuples of the image family",
			Statement{
				Binders: "∀u:prod(num, num → prod(M, M)).",
				Hypotheses: []string{
					"u ∉ overlap_tuples(C', image(Θ.map, S), n)",
				},
				Conclusion: "β(u) = F'(overlap_source(C', u)).zero",
			},
			By(
				cochain,
				cech_complex.InSiteCechTerms.At(
					CPrime, FPrime, resPrime, a.TermAs[Set[M]]("image(Θ.map, S)"), n, β)))
		a.Do(Funext())
		u := a.FixAs[overlapTuple]("u")
		a.Cases(a.Term("u ∈ overlap_tuples(C', image(Θ.map, S), n)"))
		a.When(
			"at a tuple of the image family both are θ of α at its preimage",
			func(b *Argument, tuple Fact) {
				t := b.TermAs[overlapTuple]("«preimage»(u)")
				back := b.Have(
					"u is the image of its preimage, a tuple of S",
					"«preimage»(u) ∈ overlap_tuples(C, S, n) ∧ overlap_image(Θ, «preimage»(u)) = u",
					By(tuple, inverse[0].At(u)))
				b.Show(
					"both read the preimage",
					By(back, values.At(t), transported[0].At(t)))
			})
		a.Otherwise(
			"off the image family both are zero",
			func(b *Argument, off Fact) {
				b.Show(
					"the padding",
					By(off, padding.At(u), transported[1].At(u)))
			})
	}),
})}

// transportCoefficientCochain — the transport commutes with maps of
// coefficients: for maps φ of F to K and φ' of F' to K' with τ ∘ φ =
// φ' ∘ θ, transporting the image of a cochain along τ is the image under
// φ' of its transport along θ.
var transportCoefficientCochain = transportCoefficientCochainThm{family.Add(registry.ProofEntry{
	Name: "transportCoefficientCochain",
	Key:  "prop_bf26d6aea3fff189",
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
			"∀K:(A → module_ops(B, I)). " +
			"∀K':(A → module_ops(B, Z)). " +
			"∀r':(M → Z → Z). " +
			"∀τ:(A → I → Z). " +
			"∀φ:(A → D → I). " +
			"∀φ':(A → E → Z). " +
			"∀S:set(M). " +
			"∀n:num. " +
			"∀c:(prod(num, num → prod(M, M)) → D).",
		Hypotheses: []string{
			"«site transport»",
			"S ⊆ C.morphisms",
			"site_sheaf_map(R, C', F', res', K', r', φ')",
			"∀W:A. ∀s:D. W ∈ C.objects ∧ s ∈ F(W).carrier ⇒ τ(W, φ(W, s)) = φ'(Θ.obj(W), θ(W, s))",
			"c ∈ site_cech_terms(C, F, res, S, n)",
		},
		Conclusion: "«transported K»(site_cech_map(C, K, S, φ, c)) = " +
			"site_cech_map(C', K', image(Θ.map, S), φ', «transported»(c))",
		Abbrev: Abbrev{
			{Name: "preimage", Text: "inverse_on(overlap_tuples(C, S, n), overlap_image(Θ))"},
			{Name: "transported", Text: "λβ:(prod(num, num → prod(M, M)) → D). " +
				"λu:prod(num, num → prod(M, M)). " +
				"    COND(u ∈ overlap_tuples(C', image(Θ.map, S), n), " +
				"        θ(overlap_source(C, «preimage»(u)), β(«preimage»(u))), " +
				"        F'(overlap_source(C', u)).zero)"},
			{Name: "transported K", Text: "λβ:(prod(num, num → prod(M, M)) → I). " +
				"λu:prod(num, num → prod(M, M)). " +
				"    COND(u ∈ overlap_tuples(C', image(Θ.map, S), n), " +
				"        τ(overlap_source(C, «preimage»(u)), β(«preimage»(u))), " +
				"        K'(overlap_source(C', u)).zero)"},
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
		Θ *Expr[FunctorOps[A, M, A, M]],
		θ *Arrow2[A, D, E],
		K *Arrow[A, ModuleOps[B, I]],
		KPrime *Arrow[A, ModuleOps[B, Z]],
		rPrime *Arrow2[M, Z, Z],
		τ *Arrow2[A, I, Z],
		φ *Arrow2[A, D, I],
		φPrime *Arrow2[A, E, Z],
		S *Expr[Set[M]],
		n *Expr[Nat],
		c *Arrow[overlapTuple, D],
		transport, inMorphisms, targetMap, square, cochain Fact,
	) {
		iso := Read(
			site_isomorphism.IsomorphismOfSitesCategories, Read(site_isomorphism.SiteTransportSites, transport))
		functor := category.IsomorphismOfCategoriesFunctor.Read(iso)
		category0 := category.FunctorSourceCategory.Read(functor)
		imageS := a.TermAs[Set[M]]("image(Θ.map, S)")
		transported := a.TermAs[Fun[overlapTuple, E]]("«transported»(c)")
		imageMorphisms := a.Have(
			"the image family consists of morphisms of C'",
			"image(Θ.map, S) ⊆ C'.morphisms",
			By(
				Normalized,
				category.IsomorphismOfCategoriesMorphismsOnto.Read(iso),
				inMorphisms,
				set_image.ImageSubset.At(a.TermAs[Fun[M, M]]("Θ.map"), S, a.TermAs[Set[M]]("C.morphisms"))))
		terms := a.Have(
			"the transport of c is a cochain of the image family",
			"«transported»(c) ∈ site_cech_terms(C', F', res', image(Θ.map, S), n)",
			By(
				transport,
				inMorphisms,
				cochain,
				At(
					cechTransportCochainTerms,
					R,
					C,
					J,
					F,
					res,
					CPrime,
					JPrime,
					FPrime,
					resPrime,
					Θ,
					θ,
					S,
					n,
					c)))
		image := a.Have(
			"its image under φ' is a cochain of the image family",
			"site_cech_map(C', K', image(Θ.map, S), φ', «transported»(c)) ∈ "+
				"site_cech_terms(C', K', r', image(Θ.map, S), n)",
			By(
				category.FunctorTargetCategory.Read(functor),
				imageMorphisms,
				targetMap,
				terms,
				cech_complex.CechMapTerms.At(
					R, CPrime, FPrime, resPrime, KPrime, rPrime, imageS, φPrime, n, transported)))
		values := a.Conjuncts(
			GroupPremises(
				iso, inMorphisms, cechTransportCochainValues.At(C, CPrime, FPrime, Θ, θ, S, n, c)),
			"at the image of a tuple of S",
			"off the image family")[0]
		agree := a.Have(
			"at the image of a tuple t of S it is τ of the image of c(t)",
			Statement{
				Binders: "∀t:prod(num, num → prod(M, M)).",
				Hypotheses: []string{
					"t ∈ overlap_tuples(C, S, n)",
				},
				Conclusion: "site_cech_map(C', K', image(Θ.map, S), φ', «transported»(c), overlap_image(Θ, t)) = " +
					"τ(overlap_source(C, t), site_cech_map(C, K, S, φ, c, t))",
			},
			Derive(func(d *Argument) {
				t := d.FixAs[overlapTuple]("t")
				tuple := d.Assume()
				u := d.TermAs[overlapTuple]("overlap_image(Θ, t)")
				W := d.TermAs[A]("overlap_source(C, t)")
				imageTuple := d.Have(
					"the image of t is a tuple of the image family over the image of its object",
					"overlap_image(Θ, t) ∈ overlap_tuples(C', image(Θ.map, S), n) ∧ "+
						"overlap_source(C', overlap_image(Θ, t)) = Θ.obj(overlap_source(C, t))",
					By(functor, inMorphisms, tuple, cech_complex.FunctorOverlapTuples.At(C, CPrime, Θ, S, n, t)))
				section := d.Have(
					"c(t) is a section over the object of t",
					"overlap_source(C, t) ∈ C.objects ∧ c(t) ∈ F(overlap_source(C, t)).carrier",
					By(
						category0,
						tuple,
						cochain,
						cech_complex.OverlapSourceObject.At(C, S, n, t),
						cech_complex.InSiteCechTerms.At(C, F, res, S, n, c)))
				d.Show(
					"read both maps and the square at the object of t",
					By(
						tuple,
						imageTuple,
						section,
						values.At(t),
						square.At(W, c.Apply(t)),
						cech_complex.CechMapAtDegree.At(C, K, S, φ, n, c, t),
						cech_complex.CechMapAtDegree.At(CPrime, KPrime, imageS, φPrime, n, transported, u)))
			}))
		a.Show(
			"a cochain of the image family is determined by its values at the images of tuples",
			By(
				iso,
				inMorphisms,
				image,
				agree,
				transportCochainDetermined.At(
					C,
					CPrime,
					KPrime,
					rPrime,
					Θ,
					τ,
					S,
					n,
					a.TermAs[Fun[overlapTuple, I]]("site_cech_map(C, K, S, φ, c)"),
					a.TermAs[Fun[overlapTuple, Z]]("site_cech_map(C', K', image(Θ.map, S), φ', «transported»(c))"))))
	}),
})}

// transportRefinementCochain — the transport commutes with refinements:
// transporting the refinement of α through ρ is refining the transport of
// α through the images of the chosen factors.
var transportRefinementCochain = transportRefinementCochainThm{family.Add(registry.ProofEntry{
	Name: "transportRefinementCochain",
	Key:  "prop_1062abde00d4ec43",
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
			"∀S T:set(M). " +
			"∀ρ:(M → prod(M, M)). " +
			"∀n:num. " +
			"∀α:(prod(num, num → prod(M, M)) → D).",
		Hypotheses: []string{
			"«site transport»",
			"S ⊆ C.morphisms",
			"T ⊆ C.morphisms",
			"site_refinement(C, S, T, ρ)",
			"α ∈ site_cech_terms(C, F, res, S, n)",
		},
		Conclusion: "«transported»(T, site_cech_refinement(C, F, T, ρ, α)) = " +
			"site_cech_refinement(C', F', image(Θ.map, T), «refinement image», «transported»(S, α))",
		Abbrev: Abbrev{
			{Name: "preimage", Text: "λY:set(M). inverse_on(overlap_tuples(C, Y, n), overlap_image(Θ))"},
			{Name: "transported", Text: "λY:set(M). " +
				"λβ:(prod(num, num → prod(M, M)) → D). " +
				"λu:prod(num, num → prod(M, M)). " +
				"    COND(u ∈ overlap_tuples(C', image(Θ.map, Y), n), " +
				"        θ(overlap_source(C, «preimage»(Y, u)), β(«preimage»(Y, u))), " +
				"        F'(overlap_source(C', u)).zero)"},
			{Name: "refinement image", Text: "λh:M. " +
				"    (Θ.map(fst(ρ(inverse_on(C.morphisms, Θ.map, h)))), " +
				"        Θ.map(snd(ρ(inverse_on(C.morphisms, Θ.map, h)))))"},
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
		Θ *Expr[FunctorOps[A, M, A, M]],
		θ *Arrow2[A, D, E],
		S, T *Expr[Set[M]],
		ρ *Arrow[M, Prod[M, M]],
		n *Expr[Nat],
		α *Arrow[overlapTuple, D],
		transport, inS, inT, refinement, cochain Fact,
	) {
		iso := a.Have(
			"Θ is an isomorphism of categories",
			"isomorphism_of_categories(C, C', Θ)",
			By(Read(
				site_isomorphism.IsomorphismOfSitesCategories,
				Read(site_isomorphism.SiteTransportSites, transport))))
		functor := category.IsomorphismOfCategoriesFunctor.Read(iso)
		category0 := category.FunctorSourceCategory.Read(functor)
		categoryPrime := category.FunctorTargetCategory.Read(functor)
		oneToOne := category.IsomorphismOfCategoriesMorphisms.Read(iso)
		push := a.TermAs[Fun[M, M]]("Θ.map")
		morphisms := a.TermAs[Set[M]]("C.morphisms")
		imageS, imageT := a.TermAs[Set[M]]("image(Θ.map, S)"), a.TermAs[Set[M]]("image(Θ.map, T)")
		φ := a.TermAs[Fun[M, Prod[M, M]]]("«refinement image»")
		transportedS := a.TermAs[Fun[overlapTuple, E]]("«transported»(S, α)")
		refined := a.TermAs[Fun[overlapTuple, D]]("site_cech_refinement(C, F, T, ρ, α)")
		images := a.Have(
			"both image families consist of morphisms of C'",
			"image(Θ.map, S) ⊆ C'.morphisms ∧ image(Θ.map, T) ⊆ C'.morphisms",
			By(
				Normalized,
				inS,
				inT,
				category.IsomorphismOfCategoriesMorphismsOnto.Read(iso),
				set_image.ImageSubset.At(push, S, morphisms),
				set_image.ImageSubset.At(push, T, morphisms)))
		imageRefinement := a.Have(
			"the image of T refines the image of S through the images of the chosen factors",
			"site_refinement(C', image(Θ.map, S), image(Θ.map, T), «refinement image»)",
			By(functor, oneToOne, inS, inT, refinement, site.RefinementImage.At(C, CPrime, Θ, S, T, ρ)))
		terms := a.Have(
			"the transport of α is a cochain of the image of S",
			"«transported»(S, α) ∈ site_cech_terms(C', F', res', image(Θ.map, S), n)",
			By(
				transport,
				inS,
				cochain,
				At(
					cechTransportCochainTerms,
					R,
					C,
					J,
					F,
					res,
					CPrime,
					JPrime,
					FPrime,
					resPrime,
					Θ,
					θ,
					S,
					n,
					α)))
		valuesS := a.Conjuncts(
			GroupPremises(
				iso, inS, cechTransportCochainValues.At(C, CPrime, FPrime, Θ, θ, S, n, α)),
			"at the image of a tuple of S",
			"off the image of S")[0]
		valuesT := a.Conjuncts(
			GroupPremises(
				iso, inT, cechTransportCochainValues.At(C, CPrime, FPrime, Θ, θ, T, n, refined)),
			"at the image of a tuple of T",
			"off the image of T")
		inverseT := a.Conjuncts(
			GroupPremises(iso, inT, overlapImageInverse.At(C, CPrime, Θ, T, n)),
			"a tuple of the image of T has its preimage",
			"the preimage of the image of a tuple of T is the tuple")
		a.Do(Funext())
		u := a.FixAs[overlapTuple]("u")
		readTarget := At(
			cech_refinement.CechRefinementAtDegree,
			CPrime,
			FPrime,
			resPrime,
			imageS,
			imageT,
			φ,
			n,
			transportedS,
			u)
		a.Cases(a.Term("u ∈ overlap_tuples(C', image(Θ.map, T), n)"))
		a.When(
			"at a tuple of the image of T both read α at the refinement of its preimage",
			func(b *Argument, tuple Fact) {
				t := b.TermAs[overlapTuple]("«preimage»(T, u)")
				w := b.TermAs[overlapTuple]("overlap_refine(C, ρ, «preimage»(T, u))")
				back := b.Have(
					"u is the image of its preimage, a tuple of T",
					"«preimage»(T, u) ∈ overlap_tuples(C, T, n) ∧ overlap_image(Θ, «preimage»(T, u)) = u",
					By(tuple, inverseT[0].At(u)))
				refinedTuple := b.Have(
					"its refinement is a tuple of S over the same object, whose image is the refinement of u",
					"overlap_refine(C, ρ, «preimage»(T, u)) ∈ overlap_tuples(C, S, n) ∧ "+
						"overlap_source(C, overlap_refine(C, ρ, «preimage»(T, u))) = "+
						"overlap_source(C, «preimage»(T, u)) ∧ "+
						"overlap_image(Θ, overlap_refine(C, ρ, «preimage»(T, u))) = "+
						"overlap_refine(C', «refinement image», u)",
					By(
						back,
						category0,
						inS,
						inT,
						refinement,
						functor,
						oneToOne,
						cech_refinement.OverlapRefineTuple.At(C, T, S, ρ, n, t),
						overlapImageRefine.At(C, CPrime, Θ, S, T, ρ, n, t)))
				left := b.Have(
					"the transport of the refinement at u is θ of α at the refinement of the preimage",
					"«transported»(T, site_cech_refinement(C, F, T, ρ, α), u) = "+
						"θ(overlap_source(C, «preimage»(T, u)), α(overlap_refine(C, ρ, «preimage»(T, u))))",
					By(
						back,
						category0,
						inS,
						inT,
						refinement,
						cochain,
						valuesT[0].At(t),
						cech_refinement.CechRefinementAtDegree.At(C, F, res, S, T, ρ, n, α, t)))
				right := b.Have(
					"the refinement of the transport at u is the transport at the refinement of u",
					"site_cech_refinement(C', F', image(Θ.map, T), «refinement image», «transported»(S, α), u) = "+
						"«transported»(S, α, overlap_refine(C', «refinement image», u))",
					By(tuple, categoryPrime, images, terms, imageRefinement, readTarget))
				b.Show(
					"both are θ of α at the refinement of the preimage",
					By(refinedTuple, left, right, valuesS.At(w)))
			})
		a.Otherwise(
			"off the image of T both are zero",
			func(b *Argument, off Fact) {
				b.Show(
					"the padding",
					By(off, categoryPrime, images, terms, imageRefinement, readTarget, valuesT[1].At(u)))
			})
	}),
})}

// transportCechAugmentation — the transport commutes with the
// augmentation: the transport of the 0-cochain of a section x over U is
// the 0-cochain of θ(U, x) on the image family.
var transportCechAugmentation = transportCechAugmentationThm{family.Add(registry.ProofEntry{
	Name: "transportCechAugmentation",
	Key:  "prop_726bede447c3ce53",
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
			"∀U:A. " +
			"∀S:set(M). " +
			"∀x:D.",
		Hypotheses: []string{
			"coverage(C, J)",
			"module_site_presheaf(R, C, F, res)",
			"«site transport»",
			"U ∈ C.objects",
			"S ∈ J(U)",
			"x ∈ F(U).carrier",
		},
		Conclusion: "«transported»(site_cech_augmentation(C, F, res, S, x)) = " +
			"site_cech_augmentation(C', F', res', image(Θ.map, S), θ(U, x))",
		Abbrev: Abbrev{
			{Name: "preimage", Text: "inverse_on(overlap_tuples(C, S, 0), overlap_image(Θ))"},
			{Name: "transported", Text: "λβ:(prod(num, num → prod(M, M)) → D). " +
				"λu:prod(num, num → prod(M, M)). " +
				"    COND(u ∈ overlap_tuples(C', image(Θ.map, S), 0), " +
				"        θ(overlap_source(C, «preimage»(u)), β(«preimage»(u))), " +
				"        F'(overlap_source(C', u)).zero)"},
			{Name: "composite", Text: "λt:prod(num, num → prod(M, M)). " +
				"    C.compose(fst(snd(t, 0)), snd(snd(t, 0)))"},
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
		Θ *Expr[FunctorOps[A, M, A, M]],
		θ *Arrow2[A, D, E],
		U *Expr[A],
		S *Expr[Set[M]],
		x *Expr[D],
		coverage, presheaf, transport, object, covers, section Fact,
	) {
		sites := Read(site_isomorphism.SiteTransportSites, transport)
		iso := Read(site_isomorphism.IsomorphismOfSitesCategories, sites)
		functor := category.IsomorphismOfCategoriesFunctor.Read(iso)
		siteCategory := a.Have(
			"the site is a category",
			"category(C)",
			By(coverage, site.CoverageCategory.At(C, J)))
		zero := a.Ctx().Nat(0)
		UPrime := a.TermAs[A]("Θ.obj(U)")
		imageS := a.TermAs[Set[M]]("image(Θ.map, S)")
		xPrime := a.TermAs[E]("θ(U, x)")
		augmentation := a.TermAs[Fun[overlapTuple, D]]("site_cech_augmentation(C, F, res, S, x)")
		imageAugmentation := a.TermAs[Fun[overlapTuple, E]](
			"site_cech_augmentation(C', F', res', image(Θ.map, S), θ(U, x))")
		targetCoverage := a.Have(
			"J' is a coverage",
			"coverage(C', J')",
			By(coverage, sites, site_isomorphism.IsomorphismOfSitesCoverage.At(C, J, CPrime, JPrime, Θ)))
		targetPresheaf := a.Have(
			"F' is a presheaf of modules",
			"module_site_presheaf(R, C', F', res')",
			By(
				presheaf,
				transport,
				site_isomorphism.TransportTargetPresheaf.At(
					R, C, J, F, res, CPrime, JPrime, FPrime, resPrime, Θ, θ)))
		imageObject := a.Have(
			"the image of U is an object of C'",
			"Θ.obj(U) ∈ C'.objects",
			By(object, category.FunctorObjectImage.Read(functor).AsFact().At(U)))
		imageSection := a.Have(
			"θ carries x to a section over the image of U",
			"θ(U, x) ∈ F'(Θ.obj(U)).carrier",
			By(
				object,
				section,
				Read(site_isomorphism.SiteTransportSections, transport).At(U),
				module_homomorphism.ModuleIsomorphismDef,
				module_homomorphism.HomIn))
		images := a.Conjuncts(
			GroupPremises(
				coverage,
				sites,
				object,
				site_isomorphism.IsomorphismOfSitesCoverImages.At(C, J, CPrime, JPrime, Θ, U)),
			"the image of a covering family of U covers the image of U",
			"a covering family of the image of U is the image of one of U")
		family0 := a.Have(
			"S consists of morphisms and its image covers the image of U",
			"S ⊆ C.morphisms ∧ image(Θ.map, S) ∈ J'(Θ.obj(U))",
			By(covers, images[0].At(S)))
		terms := a.Have(
			"the augmentation of θ(U, x) is a 0-cochain of the image family",
			"site_cech_augmentation(C', F', res', image(Θ.map, S), θ(U, x)) ∈ "+
				"site_cech_terms(C', F', res', image(Θ.map, S), 0)",
			By(
				targetCoverage,
				targetPresheaf,
				imageObject,
				family0,
				imageSection,
				site.CoveringFamilyArrows.At(CPrime, JPrime, UPrime, imageS),

				cech_complex.CechAugmentationCocycle.At(R, CPrime, FPrime, resPrime, UPrime, imageS, xPrime),
				cech_complex.CechCocycleTerms.At(R, CPrime, FPrime, resPrime, imageS, zero, imageAugmentation)))
		values := a.Have(
			"at the image of a tuple of S it is θ of the restriction of x along the composite of the tuple",
			Statement{
				Binders: "∀t:prod(num, num → prod(M, M)).",
				Hypotheses: []string{
					"t ∈ overlap_tuples(C, S, 0)",
				},
				Conclusion: "site_cech_augmentation(C', " +
					"    F', " +
					"    res', " +
					"    image(Θ.map, S), " +
					"    θ(U, x), " +
					"    overlap_image(Θ, t)) = " +
					"θ(overlap_source(C, t), site_cech_augmentation(C, F, res, S, x, t))",
			},
			Derive(func(c *Argument) {
				t := c.FixAs[overlapTuple]("t")
				tuple := c.Assume()
				member, leg := c.TermAs[M]("fst(snd(t, 0))"), c.TermAs[M]("snd(snd(t, 0))")
				data := c.Conjuncts(
					c.Unfolded(tuple, cech_complex.OverlapTuplesDef),
					"t has degree 0",
					"its entries",
					"its padding")
				first := c.Have(
					"the first entry is active",
					"0 ≤ 0",
					ByArith())
				entries := c.Have(
					"the entry of t composes to a morphism into U",
					"fst(snd(t, 0)) ∈ C.morphisms ∧ "+
						"snd(snd(t, 0)) ∈ C.morphisms ∧ "+
						"C.target(snd(snd(t, 0))) = C.source(fst(snd(t, 0))) ∧ "+
						"C.target(fst(snd(t, 0))) = U",
					By(coverage, object, covers, first, data[1].At(zero), site.CoverageArrows.At(C, J, U, S, member)))
				composite := c.Have(
					"the composite runs from the object of t to U",
					"«composite»(t) ∈ C.morphisms ∧ "+
						"C.source(«composite»(t)) = overlap_source(C, t) ∧ "+
						"C.target(«composite»(t)) = U",
					Simp(Fwd(cech_complex.OverlapSourceDef)),
					By(entries, category.CompositeMorphism.Read(siteCategory).AsFact().At(leg, member)))
				active := c.Have(
					"the entry of t is active",
					"0 ≤ fst(t)",
					ByArith(data[0]))
				mapped := c.Have(
					"the composite of the image of t is the image of the composite",
					"C'.compose(fst(snd(overlap_image(Θ, t), 0)), snd(snd(overlap_image(Θ, t), 0))) = "+
						"Θ.map(«composite»(t))",
					Simp(Fwd(cech_complex.OverlapImageDef), Fwd(pairs.Fst), Fwd(pairs.Snd)),
					By(active, entries, category.FunctorPreservesComposite.Read(functor).AsFact().At(leg, member)))
				imageTuple := c.Have(
					"the image of t is a tuple of the image family",
					"overlap_image(Θ, t) ∈ overlap_tuples(C', image(Θ.map, S), 0)",
					By(functor, family0, tuple, cech_complex.FunctorOverlapTuples.At(C, CPrime, Θ, S, zero, t)))
				c.Show(
					"θ commutes with restricting x along the composite",
					Simp(Fwd(cech_complex.SiteCechAugmentationDef)),
					By(
						tuple,
						imageTuple,
						mapped,
						composite,
						section,
						Read(site_isomorphism.SiteTransportNatural, transport).At(c.TermAs[M]("«composite»(t)"), x)))
			}))
		a.Show(
			"the augmentation of θ(U, x) is determined by its values at the images of tuples",
			By(
				iso,
				family0,
				terms,
				values,
				At(
					transportCochainDetermined,
					C,
					CPrime,
					FPrime,
					resPrime,
					Θ,
					θ,
					S,
					zero,
					augmentation,
					imageAugmentation)))
	}),
})}

// transportCochainComposition — transporting along a composite of two
// transports is transporting along one and then the other.
var transportCochainComposition = transportCochainCompositionThm{family.Add(registry.ProofEntry{
	Name: "transportCochainComposition",
	Key:  "prop_aec2f895233a5a06",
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
			"∀θ':(A → E → H). " +
			"∀S:set(M). " +
			"∀n:num. " +
			"∀c:(prod(num, num → prod(M, M)) → D).",
		Hypotheses: []string{
			"«site transport»",
			"site_transport(R, C', J', F', res', C'', J'', F'', res'', Θ', θ')",
			"S ⊆ C.morphisms",
			"c ∈ site_cech_terms(C, F, res, S, n)",
		},
		Conclusion: "«composite transport»(c) = «second transport»(«first transport»(c))",
		Abbrev: Abbrev{
			{Name: "first preimage", Text: "inverse_on(overlap_tuples(C, S, n), overlap_image(Θ))"},
			{Name: "first transport", Text: "λβ:(prod(num, num → prod(M, M)) → D). " +
				"λu:prod(num, num → prod(M, M)). " +
				"    COND(u ∈ overlap_tuples(C', image(Θ.map, S), n), " +
				"        θ(overlap_source(C, «first preimage»(u)), β(«first preimage»(u))), " +
				"        F'(overlap_source(C', u)).zero)"},
			{Name: "second preimage", Text: "inverse_on(overlap_tuples(C', image(Θ.map, S), n), " +
				"    overlap_image(Θ'))"},
			{Name: "second transport", Text: "λβ:(prod(num, num → prod(M, M)) → E). " +
				"λu:prod(num, num → prod(M, M)). " +
				"    COND(u ∈ overlap_tuples(C'', image(Θ'.map, image(Θ.map, S)), n), " +
				"        θ'(overlap_source(C', «second preimage»(u)), β(«second preimage»(u))), " +
				"        F''(overlap_source(C'', u)).zero)"},
			{Name: "composite preimage", Text: "inverse_on(overlap_tuples(C, S, n), " +
				"    overlap_image(functor_compose(C, Θ', Θ)))"},
			{Name: "composite transport", Text: "λβ:(prod(num, num → prod(M, M)) → D). " +
				"λu:prod(num, num → prod(M, M)). " +
				"    COND(u ∈ overlap_tuples(C'', image(functor_compose(C, Θ', Θ).map, S), n), " +
				"        θ'(Θ.obj(overlap_source(C, «composite preimage»(u))), " +
				"            θ(overlap_source(C, «composite preimage»(u)), β(«composite preimage»(u)))), " +
				"        F''(overlap_source(C'', u)).zero)"},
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
		Θ *Expr[FunctorOps[A, M, A, M]],
		θ *Arrow2[A, D, E],
		CDoublePrime *Expr[CategoryOps[A, M]],
		JDoublePrime *Arrow2[A, Set[M], Bool],
		FDoublePrime *Arrow[A, ModuleOps[B, site.H]],
		resDoublePrime *Arrow2[M, site.H, site.H],
		ΘPrime *Expr[FunctorOps[A, M, A, M]],
		θPrime *Arrow2[A, E, site.H],
		S *Expr[Set[M]],
		n *Expr[Nat],
		c *Arrow[overlapTuple, D],
		first, second, inMorphisms, cochain Fact,
	) {
		firstIso := Read(
			site_isomorphism.IsomorphismOfSitesCategories, Read(site_isomorphism.SiteTransportSites, first))
		secondIso := Read(
			site_isomorphism.IsomorphismOfSitesCategories, Read(site_isomorphism.SiteTransportSites, second))
		functor := category.IsomorphismOfCategoriesFunctor.Read(firstIso)
		imageS := a.TermAs[Set[M]]("image(Θ.map, S)")
		once := a.TermAs[Fun[overlapTuple, E]]("«first transport»(c)")
		composite := a.Have(
			"the composite functor is an isomorphism of categories",
			"isomorphism_of_categories(C, C'', functor_compose(C, Θ', Θ))",
			By(
				firstIso,
				secondIso,
				category.IsomorphismOfCategoriesCompose.At(C, CPrime, CDoublePrime, Θ, ΘPrime)))
		imageMorphisms := a.Have(
			"the image family consists of morphisms of C'",
			"image(Θ.map, S) ⊆ C'.morphisms",
			By(
				Normalized,
				category.IsomorphismOfCategoriesMorphismsOnto.Read(firstIso),
				inMorphisms,
				set_image.ImageSubset.At(a.TermAs[Fun[M, M]]("Θ.map"), S, a.TermAs[Set[M]]("C.morphisms"))))
		twice := a.Have(
			"the composite image of S is the image of its image",
			"image(functor_compose(C, Θ', Θ).map, S) = image(Θ'.map, image(Θ.map, S))",
			By(inMorphisms, category.FunctorComposeImage.At(C, Θ, ΘPrime, S)))
		onceTerms := a.Have(
			"the first transport of c is a cochain of the image family",
			"«first transport»(c) ∈ site_cech_terms(C', F', res', image(Θ.map, S), n)",
			By(
				first,
				inMorphisms,
				cochain,
				At(
					cechTransportCochainTerms,
					R,
					C,
					J,
					F,
					res,
					CPrime,
					JPrime,
					FPrime,
					resPrime,
					Θ,
					θ,
					S,
					n,
					c)))
		twiceTerms := a.Have(
			"the second transport of it is a cochain of the composite image family",
			"«second transport»(«first transport»(c)) ∈ "+
				"site_cech_terms(C'', F'', res'', image(functor_compose(C, Θ', Θ).map, S), n)",
			twice.Rw(),
			By(
				second,
				imageMorphisms,
				onceTerms,
				At(
					cechTransportCochainTerms,
					R,
					CPrime,
					JPrime,
					FPrime,
					resPrime,
					CDoublePrime,
					JDoublePrime,
					FDoublePrime,
					resDoublePrime,
					ΘPrime,
					θPrime,
					imageS,
					n,
					once)))
		onceValues := a.Conjuncts(
			GroupPremises(
				firstIso, inMorphisms, cechTransportCochainValues.At(C, CPrime, FPrime, Θ, θ, S, n, c)),
			"at the image of a tuple of S",
			"off the image of S")[0]
		twiceValues := a.Conjuncts(
			GroupPremises(
				secondIso,
				imageMorphisms,
				At(
					cechTransportCochainValues, CPrime, CDoublePrime, FDoublePrime, ΘPrime, θPrime, imageS, n, once)),
			"at the image of a tuple of the image of S",
			"off the image of the image of S")[0]
		values := a.Have(
			"at the composite image of a tuple t of S the two transports give θ' of θ of c(t)",
			Statement{
				Binders: "∀t:prod(num, num → prod(M, M)).",
				Hypotheses: []string{
					"t ∈ overlap_tuples(C, S, n)",
				},
				Conclusion: "«second transport»(«first transport»(c), " +
					"    overlap_image(functor_compose(C, Θ', Θ), t)) = " +
					"θ'(Θ.obj(overlap_source(C, t)), θ(overlap_source(C, t), c(t)))",
			},
			Derive(func(d *Argument) {
				t := d.FixAs[overlapTuple]("t")
				tuple := d.Assume()
				u := d.TermAs[overlapTuple]("overlap_image(Θ, t)")
				imageTuple := d.Have(
					"the image of t is a tuple of the image family over the image of its object",
					"overlap_image(Θ, t) ∈ overlap_tuples(C', image(Θ.map, S), n) ∧ "+
						"overlap_source(C', overlap_image(Θ, t)) = Θ.obj(overlap_source(C, t))",
					By(tuple, inMorphisms, functor, cech_complex.FunctorOverlapTuples.At(C, CPrime, Θ, S, n, t)))
				same := d.Have(
					"the composite image of t is the image of its image",
					"overlap_image(functor_compose(C, Θ', Θ), t) = overlap_image(Θ', overlap_image(Θ, t))",
					By(inMorphisms, tuple, overlapImageComposite.At(C, Θ, ΘPrime, S, n, t)))
				d.Show(
					"read the two transports in turn",
					By(tuple, imageTuple, same, onceValues.At(t), twiceValues.At(u)))
			}))
		a.Show(
			"a cochain of the composite image family is determined by its values at the images of tuples",
			By(
				composite,
				inMorphisms,
				twiceTerms,
				values,
				transportCochainDetermined.At(
					C,
					CDoublePrime,
					FDoublePrime,
					resDoublePrime,
					a.TermAs[FunctorOps[A, M, A, M]]("functor_compose(C, Θ', Θ)"),
					a.TermAs[Fun2[A, D, site.H]]("λW:A. λx:D. θ'(Θ.obj(W), θ(W, x))"),
					S,
					n,
					c,
					a.TermAs[Fun[overlapTuple, site.H]]("«second transport»(«first transport»(c))"))))
	}),
})}
