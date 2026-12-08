// transported_presheaves.go — what a transport of presheaves of modules
// carries across an isomorphism of sites: the target is a presheaf of
// modules, a sheaf when the source is one, a map of presheaves is carried
// to the map that commutes with the transports, and a short exact
// sequence of sheaves to a short exact sequence.
//
// Each statement is read at the preimages under Θ: an object of C' is
// the image of its preimage, a section of F' over it the image under θ
// of a section of F, and a morphism of C' the image of its preimage.

package site_isomorphism

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/category/category"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// TransportTargetPresheaf — the target of a transport of a presheaf of
// modules is a presheaf of modules: its restriction along a morphism g
// of C' is θ ∘ res(h) ∘ θ⁻¹ for the preimage h of g, linear, and the
// presheaf laws are those of F carried across by θ.
var TransportTargetPresheaf = transportTargetPresheafThm{family.Add(registry.ProofEntry{
	Name: "TransportTargetPresheaf",
	Key:  "prop_d065862b9d45e2c8",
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
			"module_site_presheaf(R, C, F, res)",
			"«site transport»",
		},
		Conclusion: "module_site_presheaf(R, C', F', res')",
		Abbrev: Abbrev{
			{Name: "section preimage", Text: "λV:A. inverse_on(F(V).carrier, θ(V))"},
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
		source, transport Fact,
	) {
		iso := Read(IsomorphismOfSitesCategories, Read(SiteTransportSites, transport))
		functor := category.IsomorphismOfCategoriesFunctor.Read(iso)
		inverseFunctor := category.IsomorphismOfCategoriesFunctor.Read(
			category.IsomorphismOfCategoriesInverse.Read(iso))
		objectBack := Read(category.IsomorphismOfCategoriesObjectPreimage, iso)
		morphismBack := Read(category.IsomorphismOfCategoriesMorphismPreimage, iso)
		sectionsAt := Read(SiteTransportSections, transport)
		naturalAt := Read(SiteTransportNatural, transport)
		restriction := a.Conjuncts(
			a.Unfolded(site.ModulePresheafSets.Read(source), site.SitePresheafDef),
			"C is a category",
			"restriction keeps sections",
			"the identity restricts to the identity",
			"restrictions compose")
		category0 := restriction[0]
		lift := a.Have(
			"θ⁻¹ lifts each section of F' over the image of an object to a section of F",
			Statement{
				Binders: "∀V:A. ∀y:E.",
				Hypotheses: []string{
					"V ∈ C.objects",
					"y ∈ F'(Θ.obj(V)).carrier",
				},
				Conclusion: "«section preimage»(V, y) ∈ F(V).carrier ∧ θ(V, «section preimage»(V, y)) = y",
			},
			Derive(func(c *Argument) {
				V := c.FixAs[A]("V")
				y := c.FixAs[E]("y")
				guard := c.Conjuncts(
					c.Assume(),
					"V is an object of C",
					"y is a section over its image")
				iso := c.Have(
					"θ over V is an isomorphism",
					"module_isomorphism(R, F(V), F'(Θ.obj(V)), θ(V))",
					By(guard[0], sectionsAt.At(V)))
				c.Show(
					"y is in the image of θ over V",
					By(
						guard[1],
						c.Unfolded(iso, module_homomorphism.ModuleIsomorphismDef),
						functions.InverseOnIn.At(c.TermAs[Set[D]]("F(V).carrier"), c.TermAs[Fun[D, E]]("θ(V)"), y),
						functions.InverseOnRight.At(c.TermAs[Set[D]]("F(V).carrier"), c.TermAs[Fun[D, E]]("θ(V)"), y)))
			}))
		linear := a.Have(
			"the restriction of F' along each morphism of C' is linear",
			"∀g:M. g ∈ C'.morphisms ⇒ module_homomorphism(R, F'(C'.target(g)), F'(C'.source(g)), res'(g))",
			Derive(func(c *Argument) {
				g := c.FixAs[M]("g")
				h := c.TermAs[M]("inverse_on(C.morphisms, Θ.map, g)")
				targetObject, sourceObject :=
					c.TermAs[A]("C.target(inverse_on(C.morphisms, Θ.map, g))"),
					c.TermAs[A]("C.source(inverse_on(C.morphisms, Θ.map, g))")
				targetPrime := c.TermAs[ModuleOps[B, E]]("F'(Θ.obj(C.target(inverse_on(C.morphisms, Θ.map, g))))")
				sourcePrime := c.TermAs[ModuleOps[B, E]]("F'(Θ.obj(C.source(inverse_on(C.morphisms, Θ.map, g))))")
				back := c.TermAs[Fun[E, D]]("«section preimage»(C.target(inverse_on(C.morphisms, Θ.map, g)))")
				restrict := c.TermAs[Fun[D, D]]("res(inverse_on(C.morphisms, Θ.map, g))")
				front := c.TermAs[Fun[D, E]]("θ(C.source(inverse_on(C.morphisms, Θ.map, g)))")
				pulled := c.TermAs[Fun[E, D]](
					"res(inverse_on(C.morphisms, Θ.map, g)) ∘ " +
						"«section preimage»(C.target(inverse_on(C.morphisms, Θ.map, g)))")
				conjugate := c.TermAs[Fun[E, E]](
					"θ(C.source(inverse_on(C.morphisms, Θ.map, g))) ∘ " +
						"(res(inverse_on(C.morphisms, Θ.map, g)) ∘ " +
						"    «section preimage»(C.target(inverse_on(C.morphisms, Θ.map, g))))")
				data := c.Have(
					"Θ carries the preimage of g to g and its ends to the ends of g",
					"inverse_on(C.morphisms, Θ.map, g) ∈ C.morphisms ∧ "+
						"Θ.map(inverse_on(C.morphisms, Θ.map, g)) = g ∧ "+
						"Θ.obj(C.source(inverse_on(C.morphisms, Θ.map, g))) = C'.source(g) ∧ "+
						"Θ.obj(C.target(inverse_on(C.morphisms, Θ.map, g))) = C'.target(g)",
					By(c.Assume(), morphismBack.At(g)))
				ends := c.Have(
					"the ends of the preimage are objects of C",
					"C.source(inverse_on(C.morphisms, Θ.map, g)) ∈ C.objects ∧ "+
						"C.target(inverse_on(C.morphisms, Θ.map, g)) ∈ C.objects",
					By(data, category.MorphismEnds.Read(category0).AsFact().At(h)))
				isos := c.Have(
					"θ over the two ends is an isomorphism",
					"module_isomorphism(R, "+
						"    F(C.source(inverse_on(C.morphisms, Θ.map, g))), "+
						"    F'(Θ.obj(C.source(inverse_on(C.morphisms, Θ.map, g)))), "+
						"    θ(C.source(inverse_on(C.morphisms, Θ.map, g)))) ∧ "+
						"module_isomorphism(R, "+
						"    F(C.target(inverse_on(C.morphisms, Θ.map, g))), "+
						"    F'(Θ.obj(C.target(inverse_on(C.morphisms, Θ.map, g)))), "+
						"    θ(C.target(inverse_on(C.morphisms, Θ.map, g))))",
					By(ends, sectionsAt.At(targetObject), sectionsAt.At(sourceObject)))
				inverse := c.Have(
					"θ⁻¹ over the target of the preimage is an isomorphism",
					"module_isomorphism(R, "+
						"    F'(Θ.obj(C.target(inverse_on(C.morphisms, Θ.map, g)))), "+
						"    F(C.target(inverse_on(C.morphisms, Θ.map, g))), "+
						"    «section preimage»(C.target(inverse_on(C.morphisms, Θ.map, g))))",
					By(
						isos,
						module_homomorphism.IsomorphismInverse.At(
							R,
							F.Apply(targetObject),
							targetPrime,
							c.TermAs[Fun[D, E]]("θ(C.target(inverse_on(C.morphisms, Θ.map, g)))"))))
				pull := c.Have(
					"θ⁻¹ then the restriction of F is linear",
					"module_homomorphism(R, "+
						"    F'(Θ.obj(C.target(inverse_on(C.morphisms, Θ.map, g)))), "+
						"    F(C.source(inverse_on(C.morphisms, Θ.map, g))), "+
						"    res(inverse_on(C.morphisms, Θ.map, g)) ∘ "+
						"    «section preimage»(C.target(inverse_on(C.morphisms, Θ.map, g))))",
					By(
						data,
						site.ModulePresheafLinear.Read(source).AsFact().At(h),
						c.Unfolded(inverse, module_homomorphism.ModuleIsomorphismDef),
						module_homomorphism.HomCompose.At(
							R, targetPrime, F.Apply(targetObject), F.Apply(sourceObject), back, restrict)))
				conjugated := c.Have(
					"followed by θ over the source it is linear",
					"module_homomorphism(R, "+
						"    F'(Θ.obj(C.target(inverse_on(C.morphisms, Θ.map, g)))), "+
						"    F'(Θ.obj(C.source(inverse_on(C.morphisms, Θ.map, g)))), "+
						"    θ(C.source(inverse_on(C.morphisms, Θ.map, g))) ∘ "+
						"    (res(inverse_on(C.morphisms, Θ.map, g)) ∘ "+
						"        «section preimage»(C.target(inverse_on(C.morphisms, Θ.map, g)))))",
					By(
						pull,
						isos,
						module_homomorphism.ModuleIsomorphismDef.At(R, F.Apply(sourceObject), sourcePrime, front),
						module_homomorphism.HomCompose.At(
							R, targetPrime, F.Apply(sourceObject), sourcePrime, pulled, front)))
				agrees := c.Have(
					"on the sections over the target of g it is the restriction of F' along g",
					Statement{
						Binders: "∀y:E.",
						Hypotheses: []string{
							"y ∈ F'(Θ.obj(C.target(inverse_on(C.morphisms, Θ.map, g)))).carrier",
						},
						Conclusion: "(θ(C.source(inverse_on(C.morphisms, Θ.map, g))) ∘ " +
							"    (res(inverse_on(C.morphisms, Θ.map, g)) ∘ " +
							"        «section preimage»(C.target(inverse_on(C.morphisms, Θ.map, g)))))(y) = " +
							"res'(g, y)",
					},
					Derive(func(d *Argument) {
						y := d.FixAs[E]("y")
						lifted := d.TermAs[D]("«section preimage»(C.target(inverse_on(C.morphisms, Θ.map, g)), y)")
						preimage := d.Have(
							"θ⁻¹ lifts y to a section over the target of the preimage",
							"«section preimage»(C.target(inverse_on(C.morphisms, Θ.map, g)), y) ∈ "+
								"F(C.target(inverse_on(C.morphisms, Θ.map, g))).carrier ∧ "+
								"θ(C.target(inverse_on(C.morphisms, Θ.map, g)), "+
								"    «section preimage»(C.target(inverse_on(C.morphisms, Θ.map, g)), y)) = "+
								"y",
							By(ends, d.Assume(), lift.At(targetObject, y)))
						d.Show(
							"θ commutes with restricting the lift",
							Simp(Fwd(functions.ComposeApply)),
							By(data, preimage, naturalAt.At(h, lifted)))
					}))
				c.Show(
					"so the restriction of F' along g is linear",
					By(
						data,
						conjugated,
						agrees,
						module_homomorphism.HomCongruence.At(
							R, targetPrime, sourcePrime, conjugate, c.TermAs[Fun[E, E]]("res'(g)"))))
			}))
		modules := a.Have(
			"over each object of C' the sections of F' form a module",
			"∀V:A. V ∈ C'.objects ⇒ module_on(R, F'(V))",
			Derive(func(c *Argument) {
				V := c.FixAs[A]("V")
				W := c.TermAs[A]("inverse_on(C.objects, Θ.obj, V)")
				iso := c.Have(
					"θ over the preimage of V is an isomorphism onto the sections over V",
					"module_isomorphism(R, "+
						"    F(inverse_on(C.objects, Θ.obj, V)), "+
						"    F'(V), "+
						"    θ(inverse_on(C.objects, Θ.obj, V)))",
					By(Normalized, c.Assume(), objectBack.At(V), sectionsAt.At(W)))
				hom := c.Have(
					"so it is linear",
					"module_homomorphism(R, "+
						"    F(inverse_on(C.objects, Θ.obj, V)), "+
						"    F'(V), "+
						"    θ(inverse_on(C.objects, Θ.obj, V)))",
					By(c.Unfolded(iso, module_homomorphism.ModuleIsomorphismDef)))
				c.Show(
					"the target of a linear map is a module",
					By(module_homomorphism.HomTarget.Read(hom)))
			}))
		presheaf := a.Have(
			"the sections of F' are a presheaf of sets",
			"site_presheaf(C', λV:A. F'(V).carrier, res')",
			Simp(Fwd(site.SitePresheafDef)),
			SplitConjAll(
				Case(
					"C' is a category",
					By(category.FunctorTargetCategory.Read(functor))),
				Case(
					"the restriction of F' keeps sections",
					Derive(func(c *Argument) {
						f := c.FixAs[M]("f")
						s := c.FixAs[E]("s")
						guard := c.Conjuncts(
							c.Assume(),
							"f is a morphism of C'",
							"s is a section over its target")
						hom := c.Have(
							"the restriction along f is linear",
							"module_homomorphism(R, F'(C'.target(f)), F'(C'.source(f)), res'(f))",
							By(guard[0], linear.At(f)))
						c.Show(
							"a linear map keeps the carriers",
							By(guard[1], module_homomorphism.HomIn.Read(hom).AsFact().At(s)))
					})),
				Case(
					"the restriction of F' along an identity is the identity",
					Derive(func(c *Argument) {
						V := c.FixAs[A]("U")
						s := c.FixAs[E]("s")
						guard := c.Conjuncts(
							c.Assume(),
							"U is an object of C'",
							"s is a section over it")
						W := c.TermAs[A]("inverse_on(C.objects, Θ.obj, U)")
						x := c.TermAs[D]("«section preimage»(inverse_on(C.objects, Θ.obj, U), s)")
						identity := c.TermAs[M]("C.identity(inverse_on(C.objects, Θ.obj, U))")
						object := c.Have(
							"U is the image of its preimage",
							"inverse_on(C.objects, Θ.obj, U) ∈ C.objects ∧ Θ.obj(inverse_on(C.objects, Θ.obj, U)) = U",
							By(guard[0], objectBack.At(V)))
						preimage := c.Have(
							"θ⁻¹ lifts s to a section over the preimage",
							"«section preimage»(inverse_on(C.objects, Θ.obj, U), s) ∈ "+
								"F(inverse_on(C.objects, Θ.obj, U)).carrier ∧ "+
								"θ(inverse_on(C.objects, Θ.obj, U), «section preimage»(inverse_on(C.objects, Θ.obj, U), s)) = s",
							By(object, guard[1], lift.At(W, s)))
						ends := c.Have(
							"the identity of the preimage is a morphism from it to it",
							"C.identity(inverse_on(C.objects, Θ.obj, U)) ∈ C.morphisms ∧ "+
								"C.source(C.identity(inverse_on(C.objects, Θ.obj, U))) = inverse_on(C.objects, Θ.obj, U) ∧ "+
								"C.target(C.identity(inverse_on(C.objects, Θ.obj, U))) = inverse_on(C.objects, Θ.obj, U)",
							By(object, category.IdentityMorphism.Read(category0).AsFact().At(W)))
						c.Show(
							"θ carries the identity law of F across",
							By(
								object,
								preimage,
								ends,
								restriction[2].At(W, x),
								naturalAt.At(identity, x),
								category.FunctorPreservesIdentity.Read(functor).AsFact().At(W)))
					})),
				Case(
					"the restrictions of F' compose",
					Derive(func(c *Argument) {
						f := c.FixAs[M]("f")
						g := c.FixAs[M]("g")
						s := c.FixAs[E]("s")
						guard := c.Conjuncts(
							c.Assume(),
							"f is a morphism of C'",
							"g is a morphism of C'",
							"f and g are composable",
							"s is a section over the target of g")
						u := c.TermAs[M]("inverse_on(C.morphisms, Θ.map, f)")
						v := c.TermAs[M]("inverse_on(C.morphisms, Θ.map, g)")
						W := c.TermAs[A]("C.target(inverse_on(C.morphisms, Θ.map, g))")
						x := c.TermAs[D]("«section preimage»(C.target(inverse_on(C.morphisms, Θ.map, g)), s)")
						composite := c.TermAs[M](
							"C.compose(inverse_on(C.morphisms, Θ.map, g), inverse_on(C.morphisms, Θ.map, f))")
						preimages := c.Have(
							"the preimages of f and g are composable morphisms of C",
							"inverse_on(C.morphisms, Θ.map, f) ∈ C.morphisms ∧ "+
								"inverse_on(C.morphisms, Θ.map, g) ∈ C.morphisms ∧ "+
								"C.target(inverse_on(C.morphisms, Θ.map, f)) = C.source(inverse_on(C.morphisms, Θ.map, g))",
							By(
								Normalized,
								guard[0],
								guard[1],
								guard[2],
								category.FunctorMapEnds.Read(inverseFunctor).AsFact().At(f),
								category.FunctorMapEnds.Read(inverseFunctor).AsFact().At(g)))
						images := c.Have(
							"Θ carries the preimages and their composite to f, g and their composite",
							"Θ.map(inverse_on(C.morphisms, Θ.map, f)) = f ∧ "+
								"Θ.map(inverse_on(C.morphisms, Θ.map, g)) = g ∧ "+
								"Θ.obj(C.target(inverse_on(C.morphisms, Θ.map, g))) = C'.target(g) ∧ "+
								"Θ.map(C.compose(inverse_on(C.morphisms, Θ.map, g), inverse_on(C.morphisms, Θ.map, f))) = "+
								"C'.compose(g, f)",
							By(
								guard[0],
								guard[1],
								preimages,
								morphismBack.At(f),
								morphismBack.At(g),
								category.FunctorPreservesComposite.Read(functor).AsFact().At(u, v)))
						preimage := c.Have(
							"θ⁻¹ lifts s to a section over the target of the preimage of g",
							"«section preimage»(C.target(inverse_on(C.morphisms, Θ.map, g)), s) ∈ "+
								"F(C.target(inverse_on(C.morphisms, Θ.map, g))).carrier ∧ "+
								"θ(C.target(inverse_on(C.morphisms, Θ.map, g)), "+
								"    «section preimage»(C.target(inverse_on(C.morphisms, Θ.map, g)), s)) = "+
								"s",
							By(
								preimages,
								guard[3],
								images,
								category.MorphismEnds.Read(category0).AsFact().At(v),
								lift.At(W, s)))
						restricted := c.Have(
							"its restriction along the preimage of g is a section over the source of that preimage",
							"res(inverse_on(C.morphisms, Θ.map, g), "+
								"    «section preimage»(C.target(inverse_on(C.morphisms, Θ.map, g)), s)) ∈ "+
								"F(C.source(inverse_on(C.morphisms, Θ.map, g))).carrier",
							By(preimages, preimage, restriction[1].At(v, x)))
						c.Show(
							"θ carries the composition law of F across",
							By(
								preimages,
								images,
								preimage,
								restricted,
								category.CompositeMorphism.Read(category0).AsFact().At(u, v),
								restriction[3].At(u, v, x),
								naturalAt.At(v, x),
								naturalAt.At(
									u,
									c.TermAs[D](
										"res(inverse_on(C.morphisms, Θ.map, g), "+
											"    «section preimage»(C.target(inverse_on(C.morphisms, Θ.map, g)), s))")),
								naturalAt.At(composite, x)))
					}))))
		a.Show(
			"F' is a presheaf of modules",
			site.ModuleSitePresheafDef.Intro(By(
				site.ModulePresheafRing.Read(source),
				presheaf,
				modules,
				linear)))
	}),
})}

// TransportTargetSheaf — the target of a transport of a sheaf of modules
// over a coverage is a sheaf: a covering family of the image of U is the
// image of one of U, so separation and gluing are read on the preimages
// of the sections under θ, which is one-to-one and commutes with the
// restrictions.
var TransportTargetSheaf = transportTargetSheafThm{family.Add(registry.ProofEntry{
	Name: "TransportTargetSheaf",
	Key:  "prop_8e5ed504ad636bd0",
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
			"module_site_sheaf(R, C, J, F, res)",
			"«site transport»",
		},
		Conclusion: "module_site_sheaf(R, C', J', F', res')",
		Abbrev: Abbrev{
			{Name: "section preimage", Text: "λV:A. inverse_on(F(V).carrier, θ(V))"},
			{Name: "matching", Text: "λS:set(M). λσ:(M → D). " +
				"    (∀f f' g g':M. " +
				"        f ∈ S ∧ " +
				"        f' ∈ S ∧ " +
				"        g ∈ C.morphisms ∧ " +
				"        g' ∈ C.morphisms ∧ " +
				"        C.target(g) = C.source(f) ∧ " +
				"        C.target(g') = C.source(f') ∧ " +
				"        C.source(g) = C.source(g') ∧ " +
				"        C.compose(f, g) = C.compose(f', g') ⇒ " +
				"        res(g, σ(f)) = res(g', σ(f')))"},
			{Name: "family preimage", Text: "λτ:(M → E). λf:M. «section preimage»(C.source(f), τ(Θ.map(f)))"},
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
		coverage, sheaf, transport Fact,
	) {
		sites := Read(SiteTransportSites, transport)
		iso := Read(IsomorphismOfSitesCategories, sites)
		functor := category.IsomorphismOfCategoriesFunctor.Read(iso)
		sectionsAt := Read(SiteTransportSections, transport)
		naturalAt := Read(SiteTransportNatural, transport)
		source := a.Conjuncts(
			a.Unfolded(sheaf, site.ModuleSiteSheafDef),
			"F is a presheaf of modules",
			"its sections are a sheaf of sets")
		laws := a.Conjuncts(
			a.Unfolded(source[1], site.SiteSheafDef),
			"the sections are a presheaf",
			"sections are determined by their restrictions",
			"matching families glue")
		restriction := a.Conjuncts(
			a.Unfolded(laws[0], site.SitePresheafDef),
			"C is a category",
			"restriction keeps sections",
			"the identity restricts to the identity",
			"restrictions compose")
		covering := a.Conjuncts(
			a.Unfolded(coverage, site.CoverageDef),
			"C is a category",
			"a covering family of an object consists of morphisms into it",
			"the identity covers",
			"covering families pull back up to refinement",
			"covering families compose")
		push := a.TermAs[Fun[M, M]]("Θ.map")
		presheaf := a.Have(
			"F' is a presheaf of modules",
			"module_site_presheaf(R, C', F', res')",
			By(
				source[0],
				transport,
				At(TransportTargetPresheaf, R, C, J, F, res, CPrime, JPrime, FPrime, resPrime, Θ, θ)))
		members := a.Have(
			"a member of a covering family of U is a morphism into U, carried to a member of the image family",
			Statement{
				Binders: "∀U:A. ∀S:set(M). ∀f:M.",
				Hypotheses: []string{
					"U ∈ C.objects",
					"S ∈ J(U)",
					"f ∈ S",
				},
				Conclusion: "f ∈ C.morphisms ∧ " +
					"C.target(f) = U ∧ " +
					"C.source(f) ∈ C.objects ∧ " +
					"Θ.map(f) ∈ image(Θ.map, S) ∧ " +
					"Θ.map(f) ∈ C'.morphisms ∧ " +
					"C'.source(Θ.map(f)) = Θ.obj(C.source(f)) ∧ " +
					"C'.target(Θ.map(f)) = Θ.obj(U)",
			},
			Derive(func(c *Argument) {
				U, S, f := c.FixAs[A]("U"), c.FixAs[Set[M]]("S"), c.FixAs[M]("f")
				member := c.Assume()
				arrow := c.Have(
					"f is a morphism into U",
					"f ∈ C.morphisms ∧ C.target(f) = U",
					By(member, covering[1].At(U, S, f)))
				c.Show(
					"Θ carries f into the image family, between the images of its ends",
					By(
						member,
						arrow,
						category.MorphismEnds.Read(covering[0]).AsFact().At(f),
						category.FunctorMapEnds.Read(functor).AsFact().At(f),
						set_basic.InImage.At(push, S, c.TermAs[M]("Θ.map(f)"))))
			}))
		lift := a.Have(
			"θ⁻¹ lifts each section of F' over the image of an object to a section of F",
			Statement{
				Binders: "∀W:A. ∀y:E.",
				Hypotheses: []string{
					"W ∈ C.objects",
					"y ∈ F'(Θ.obj(W)).carrier",
				},
				Conclusion: "«section preimage»(W, y) ∈ F(W).carrier ∧ θ(W, «section preimage»(W, y)) = y",
			},
			Derive(func(c *Argument) {
				W, y := c.FixAs[A]("W"), c.FixAs[E]("y")
				guard := c.Assume()
				iso := c.Have(
					"θ over W is an isomorphism",
					"module_isomorphism(R, F(W), F'(Θ.obj(W)), θ(W))",
					By(guard, sectionsAt.At(W)))
				c.Show(
					"y is in the image of θ over W",
					By(
						guard,
						c.Unfolded(iso, module_homomorphism.ModuleIsomorphismDef),
						functions.InverseOnIn.At(c.TermAs[Set[D]]("F(W).carrier"), c.TermAs[Fun[D, E]]("θ(W)"), y),
						functions.InverseOnRight.At(c.TermAs[Set[D]]("F(W).carrier"), c.TermAs[Fun[D, E]]("θ(W)"), y)))
			}))
		oneToOne := a.Have(
			"θ separates the sections of F over each object",
			"∀W:A. ∀x y:D. W ∈ C.objects ∧ x ∈ F(W).carrier ∧ y ∈ F(W).carrier ∧ θ(W, x) = θ(W, y) ⇒ x = y",
			Derive(func(c *Argument) {
				W, x, y := c.FixAs[A]("W"), c.FixAs[D]("x"), c.FixAs[D]("y")
				guard := c.Assume()
				separates := c.Have(
					"θ over W is one-to-one",
					"injective_on(F(W).carrier, θ(W))",
					By(guard, sectionsAt.At(W), module_homomorphism.ModuleIsomorphismDef))
				c.Show(
					"x and y have one image",
					By(guard, c.Unfolded(separates, functions.InjectiveOnDef).At(x, y)))
			}))
		coverBack := func(
			c *Argument,
			V *Expr[A],
			T *Expr[Set[M]],
			guard Fact,
		) (*Expr[A], *Expr[Set[M]], Fact) {
			U, object := c.ObtainAs[A](
				"V is the image of an object U of C",
				"∃U:A. U ∈ C.objects ∧ Θ.obj(U) = V",
				By(
					Normalized,
					guard,
					category.IsomorphismOfCategoriesObjectsOnto.Read(iso),
					set_basic.InImage.At(
						c.TermAs[Fun[A, A]]("Θ.obj"), c.TermAs[Set[A]]("C.objects"), V)))
			images := c.Conjuncts(
				GroupPremises(
					coverage, sites, object, At(IsomorphismOfSitesCoverImages, C, J, CPrime, JPrime, Θ, U)),
				"the image of a covering family of U covers its image",
				"a covering family of the image of U is the image of one of U")
			S, family := c.ObtainAs[Set[M]](
				"T is the image of a covering family S of U",
				"∃S:set(M). S ∈ J(U) ∧ T = image(Θ.map, S)",
				By(guard, object, images[1].At(T)))
			return U, S, c.Have(
				"U and S are preimages of V and T",
				"U ∈ C.objects ∧ Θ.obj(U) = V ∧ S ∈ J(U) ∧ T = image(Θ.map, S)",
				By(object, family))
		}
		separated := a.Have(
			"a section of F' is determined by its restrictions to a covering family",
			Statement{
				Binders: "∀V:A. ∀T:set(M). ∀s t:E.",
				Hypotheses: []string{
					"V ∈ C'.objects",
					"T ∈ J'(V)",
					"s ∈ F'(V).carrier",
					"t ∈ F'(V).carrier",
					"∀f:M. f ∈ T ⇒ res'(f, s) = res'(f, t)",
				},
				Conclusion: "s = t",
			},
			Derive(func(c *Argument) {
				V, T, s, t := c.FixAs[A]("V"), c.FixAs[Set[M]]("T"), c.FixAs[E]("s"), c.FixAs[E]("t")
				guard := c.Assume()
				U, S, preimages := coverBack(c, V, T, guard)
				x, y := c.TermAs[D]("«section preimage»(U, s)"), c.TermAs[D]("«section preimage»(U, t)")
				lifts := c.Have(
					"θ⁻¹ lifts s and t to sections over U",
					"«section preimage»(U, s) ∈ F(U).carrier ∧ "+
						"«section preimage»(U, t) ∈ F(U).carrier ∧ "+
						"θ(U, «section preimage»(U, s)) = s ∧ "+
						"θ(U, «section preimage»(U, t)) = t",
					By(guard, preimages, lift.At(U, s), lift.At(U, t)))
				agree := c.Have(
					"the lifts have one restriction to each member of S",
					"∀f:M. f ∈ S ⇒ res(f, «section preimage»(U, s)) = res(f, «section preimage»(U, t))",
					Derive(func(d *Argument) {
						f := d.FixAs[M]("f")
						member := d.Assume()
						geometry := d.Have(
							"f is a morphism into U carried into T",
							"f ∈ C.morphisms ∧ C.target(f) = U ∧ C.source(f) ∈ C.objects ∧ Θ.map(f) ∈ T",
							By(Normalized, preimages, member, members.At(U, S, f)))
						images := d.Have(
							"θ carries the two restrictions to the restrictions of s and t along the image of f",
							"θ(C.source(f), res(f, «section preimage»(U, s))) = "+
								"θ(C.source(f), res(f, «section preimage»(U, t)))",
							By(guard, geometry, lifts, naturalAt.At(f, x), naturalAt.At(f, y)))
						d.Show(
							"θ separates sections over the source of f",
							By(
								geometry,
								lifts,
								images,
								restriction[1].At(f, x),
								restriction[1].At(f, y),
								oneToOne.At(
									d.TermAs[A]("C.source(f)"),
									d.TermAs[D]("res(f, «section preimage»(U, s))"),
									d.TermAs[D]("res(f, «section preimage»(U, t))"))))
					}))
				c.Show(
					"F is separated, so the lifts agree",
					By(preimages, lifts, agree, laws[1].At(U, S, x, y)))
			}))
		gluing := a.Have(
			"a matching family of sections of F' over a covering family glues",
			Statement{
				Binders: "∀V:A. ∀T:set(M). ∀τ:(M → E).",
				Hypotheses: []string{
					"V ∈ C'.objects",
					"T ∈ J'(V)",
					"(∀f:M. f ∈ T ⇒ τ(f) ∈ F'(C'.source(f)).carrier)",
					"(∀f f' g g':M. " +
						"    f ∈ T ∧ " +
						"    f' ∈ T ∧ " +
						"    g ∈ C'.morphisms ∧ " +
						"    g' ∈ C'.morphisms ∧ " +
						"    C'.target(g) = C'.source(f) ∧ " +
						"    C'.target(g') = C'.source(f') ∧ " +
						"    C'.source(g) = C'.source(g') ∧ " +
						"    C'.compose(f, g) = C'.compose(f', g') ⇒ " +
						"    res'(g, τ(f)) = res'(g', τ(f')))",
				},
				Conclusion: "(∃s:E. s ∈ F'(V).carrier ∧ (∀f:M. f ∈ T ⇒ res'(f, s) = τ(f)))",
			},
			Derive(func(c *Argument) {
				V, T := c.FixAs[A]("V"), c.FixAs[Set[M]]("T")
				c.FixAs[Fun[M, E]]("τ")
				guard := c.Assume()
				parts := c.Conjuncts(
					guard,
					"V is an object of C'",
					"T covers V",
					"τ takes sections",
					"τ matches")
				U, S, preimages := coverBack(c, V, T, guard)
				σ := c.TermAs[Fun[M, D]]("«family preimage»(τ)")
				lifted := c.Have(
					"θ⁻¹ lifts the family to sections of F over the members of S",
					Statement{
						Binders: "∀f:M.",
						Hypotheses: []string{
							"f ∈ S",
						},
						Conclusion: "«family preimage»(τ, f) ∈ F(C.source(f)).carrier ∧ " +
							"θ(C.source(f), «family preimage»(τ, f)) = τ(Θ.map(f))",
					},
					Derive(func(d *Argument) {
						f := d.FixAs[M]("f")
						member := d.Assume()
						geometry := d.Have(
							"the image of f is a member of T, with the image of the source of f as source",
							"C.source(f) ∈ C.objects ∧ Θ.map(f) ∈ T ∧ C'.source(Θ.map(f)) = Θ.obj(C.source(f))",
							By(Normalized, preimages, member, members.At(U, S, f)))
						d.Show(
							"θ⁻¹ lifts the section over the image of f",
							By(
								geometry,
								parts[2].At(d.TermAs[M]("Θ.map(f)")),
								lift.At(d.TermAs[A]("C.source(f)"), d.TermAs[E]("τ(Θ.map(f))"))))
					}))
				matching := c.Have(
					"the lifted family matches",
					"«matching»(S, «family preimage»(τ))",
					Derive(func(d *Argument) {
						f, fPrime := d.FixAs[M]("f"), d.FixAs[M]("f'")
						g, gPrime := d.FixAs[M]("g"), d.FixAs[M]("g'")
						overlap := d.Assume()
						geometry := d.Have(
							"Θ carries the overlap to an overlap of members of T",
							"Θ.map(f) ∈ T ∧ "+
								"Θ.map(f') ∈ T ∧ "+
								"Θ.map(g) ∈ C'.morphisms ∧ "+
								"Θ.map(g') ∈ C'.morphisms ∧ "+
								"C'.target(Θ.map(g)) = C'.source(Θ.map(f)) ∧ "+
								"C'.target(Θ.map(g')) = C'.source(Θ.map(f')) ∧ "+
								"C'.source(Θ.map(g)) = C'.source(Θ.map(g')) ∧ "+
								"C'.compose(Θ.map(f), Θ.map(g)) = C'.compose(Θ.map(f'), Θ.map(g'))",
							By(
								overlap,
								preimages,
								members.At(U, S, f),
								members.At(U, S, fPrime),
								category.FunctorMapEnds.Read(functor).AsFact().At(g),
								category.FunctorMapEnds.Read(functor).AsFact().At(gPrime),
								category.FunctorPreservesComposite.Read(functor).AsFact().At(g, f),
								category.FunctorPreservesComposite.Read(functor).AsFact().At(gPrime, fPrime)))
						x, y := d.TermAs[D]("«family preimage»(τ, f)"), d.TermAs[D]("«family preimage»(τ, f')")
						images := d.Have(
							"θ carries the two restrictions to one section",
							"θ(C.source(g), res(g, «family preimage»(τ, f))) = "+
								"θ(C.source(g), res(g', «family preimage»(τ, f')))",
							By(
								overlap,
								geometry,
								lifted.At(f),
								lifted.At(fPrime),
								parts[3].At(
									d.TermAs[M]("Θ.map(f)"),
									d.TermAs[M]("Θ.map(f')"),
									d.TermAs[M]("Θ.map(g)"),
									d.TermAs[M]("Θ.map(g')")),
								naturalAt.At(g, x),
								naturalAt.At(gPrime, y)))
						d.Show(
							"θ separates sections over the common source",
							By(
								overlap,
								images,
								lifted.At(f),
								lifted.At(fPrime),
								category.MorphismEnds.Read(covering[0]).AsFact().At(g),
								restriction[1].At(g, x),
								restriction[1].At(gPrime, y),
								oneToOne.At(
									d.TermAs[A]("C.source(g)"),
									d.TermAs[D]("res(g, «family preimage»(τ, f))"),
									d.TermAs[D]("res(g', «family preimage»(τ, f'))"))))
					}))
				x, glued := c.ObtainAs[D](
					"F glues the lifted family to a section x over U",
					"∃x:D. x ∈ F(U).carrier ∧ (∀f:M. f ∈ S ⇒ res(f, x) = «family preimage»(τ, f))",
					By(preimages, lifted, matching, laws[2].At(U, S, σ)))
				section := c.Have(
					"θ carries x to a section over V",
					"θ(U, x) ∈ F'(V).carrier",
					By(
						preimages,
						glued,
						sectionsAt.At(U),
						module_homomorphism.ModuleIsomorphismDef,
						module_homomorphism.HomIn))
				restrictions := c.Have(
					"its restriction to each member of T is the given section",
					"∀g:M. g ∈ T ⇒ res'(g, θ(U, x)) = τ(g)",
					Derive(func(d *Argument) {
						g := d.FixAs[M]("g")
						member := d.Assume()
						f, from := d.ObtainAs[M](
							"g is the image of a member f of S",
							"∃f:M. f ∈ S ∧ Θ.map(f) = g",
							By(Normalized, member, preimages, set_basic.InImage.At(push, S, g)))
						arrow := d.Have(
							"f is a morphism into U",
							"f ∈ C.morphisms ∧ C.target(f) = U",
							By(preimages, from, members.At(U, S, f)))
						d.Show(
							"θ commutes with restricting x along f",
							By(from, arrow, glued, lifted.At(f), naturalAt.At(f, x)))
					}))
				c.Take(c.TermAs[E]("θ(U, x)"))
				c.Show(
					"the image of x glues the family",
					By(section, restrictions))
			}))
		carriers := a.Have(
			"the sections of F' are a sheaf of sets",
			"site_sheaf(C', J', λV:A. F'(V).carrier, res')",
			By(
				site.ModulePresheafSets.Read(presheaf),
				separated,
				gluing,
				site.SiteSheafDef.At(CPrime, JPrime, a.TermAs[Fun[A, Set[E]]]("λV:A. F'(V).carrier"), resPrime)))
		a.Show(
			"F' is a sheaf of modules",
			By(presheaf, carriers, site.ModuleSiteSheafDef.At(R, CPrime, JPrime, FPrime, resPrime)))
	}),
})}

// TransportSheafMap — a map of presheaves of modules φ from F to K,
// transported along transports θ of F and τ of K over one isomorphism of
// sites, is a map of presheaves: φ' over the image of W is τ ∘ φ ∘ θ⁻¹
// over W, which is linear, and it commutes with the restrictions because
// θ, φ and τ do.
var TransportSheafMap = transportSheafMapThm{family.Add(registry.ProofEntry{
	Name: "TransportSheafMap",
	Key:  "prop_a82b67b2c511842d",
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
			"∀r:(M → I → I). " +
			"∀K':(A → module_ops(B, Z)). " +
			"∀r':(M → Z → Z). " +
			"∀τ:(A → I → Z). " +
			"∀φ:(A → D → I). " +
			"∀φ':(A → E → Z).",
		Hypotheses: []string{
			"module_site_presheaf(R, C, F, res)",
			"«site transport»",
			"site_transport(R, C, J, K, r, C', J', K', r', Θ, τ)",
			"site_sheaf_map(R, C, F, res, K, r, φ)",
			"∀W:A. ∀s:D. W ∈ C.objects ∧ s ∈ F(W).carrier ⇒ τ(W, φ(W, s)) = φ'(Θ.obj(W), θ(W, s))",
		},
		Conclusion: "site_sheaf_map(R, C', F', res', K', r', φ')",
		Abbrev: Abbrev{
			{Name: "section preimage", Text: "λV:A. inverse_on(F(V).carrier, θ(V))"},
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
		K *Arrow[A, ModuleOps[B, I]],
		r *Arrow2[M, I, I],
		KPrime *Arrow[A, ModuleOps[B, Z]],
		rPrime *Arrow2[M, Z, Z],
		τ *Arrow2[A, I, Z],
		φ *Arrow2[A, D, I],
		phiPrime *Arrow2[A, E, Z],
		presheaf, transportF, transportK, sheafMap, square Fact,
	) {
		iso := Read(IsomorphismOfSitesCategories, Read(SiteTransportSites, transportF))
		objectBack := Read(category.IsomorphismOfCategoriesObjectPreimage, iso)
		morphismBack := Read(category.IsomorphismOfCategoriesMorphismPreimage, iso)
		sectionsF, sectionsK :=
			Read(SiteTransportSections, transportF), Read(SiteTransportSections, transportK)
		naturalF, naturalK := Read(SiteTransportNatural, transportF), Read(SiteTransportNatural, transportK)
		restriction := a.Conjuncts(
			a.Unfolded(site.ModulePresheafSets.Read(presheaf), site.SitePresheafDef),
			"C is a category",
			"restriction keeps sections",
			"the identity restricts to the identity",
			"restrictions compose")
		lift := a.Have(
			"θ⁻¹ lifts each section of F' over the image of an object to a section of F",
			Statement{
				Binders: "∀W:A. ∀y:E.",
				Hypotheses: []string{
					"W ∈ C.objects",
					"y ∈ F'(Θ.obj(W)).carrier",
				},
				Conclusion: "«section preimage»(W, y) ∈ F(W).carrier ∧ θ(W, «section preimage»(W, y)) = y",
			},
			Derive(func(c *Argument) {
				W, y := c.FixAs[A]("W"), c.FixAs[E]("y")
				guard := c.Assume()
				iso := c.Have(
					"θ over W is an isomorphism",
					"module_isomorphism(R, F(W), F'(Θ.obj(W)), θ(W))",
					By(guard, sectionsF.At(W)))
				c.Show(
					"y is in the image of θ over W",
					By(
						guard,
						c.Unfolded(iso, module_homomorphism.ModuleIsomorphismDef),
						functions.InverseOnIn.At(c.TermAs[Set[D]]("F(W).carrier"), c.TermAs[Fun[D, E]]("θ(W)"), y),
						functions.InverseOnRight.At(c.TermAs[Set[D]]("F(W).carrier"), c.TermAs[Fun[D, E]]("θ(W)"), y)))
			}))
		linear := a.Have(
			"over each object of C' the map φ' is linear",
			"∀V:A. V ∈ C'.objects ⇒ module_homomorphism(R, F'(V), K'(V), φ'(V))",
			Derive(func(c *Argument) {
				V := c.FixAs[A]("V")
				W := c.TermAs[A]("inverse_on(C.objects, Θ.obj, V)")
				base := c.Have(
					"V is the image of its preimage",
					"inverse_on(C.objects, Θ.obj, V) ∈ C.objects ∧ Θ.obj(inverse_on(C.objects, Θ.obj, V)) = V",
					By(c.Assume(), objectBack.At(V)))
				isoF := c.Have(
					"θ over the preimage is an isomorphism onto the sections of F' over V",
					"module_isomorphism(R, "+
						"    F(inverse_on(C.objects, Θ.obj, V)), "+
						"    F'(V), "+
						"    θ(inverse_on(C.objects, Θ.obj, V)))",
					By(Normalized, base, sectionsF.At(W)))
				isoK := c.Have(
					"τ over the preimage is an isomorphism onto the sections of K' over V",
					"module_isomorphism(R, "+
						"    K(inverse_on(C.objects, Θ.obj, V)), "+
						"    K'(V), "+
						"    τ(inverse_on(C.objects, Θ.obj, V)))",
					By(Normalized, base, sectionsK.At(W)))
				back := c.Have(
					"θ⁻¹ over the preimage is an isomorphism back",
					"module_isomorphism(R, "+
						"    F'(V), "+
						"    F(inverse_on(C.objects, Θ.obj, V)), "+
						"    inverse_on(F(inverse_on(C.objects, Θ.obj, V)).carrier, θ(inverse_on(C.objects, Θ.obj, V))))",
					By(
						isoF,
						module_homomorphism.IsomorphismInverse.At(
							R, F.Apply(W), FPrime.Apply(V), c.TermAs[Fun[D, E]]("θ(inverse_on(C.objects, Θ.obj, V))"))))
				phiW := c.Have(
					"φ over the preimage is linear",
					"module_homomorphism(R, "+
						"    F(inverse_on(C.objects, Θ.obj, V)), "+
						"    K(inverse_on(C.objects, Θ.obj, V)), "+
						"    φ(inverse_on(C.objects, Θ.obj, V)))",
					By(base, site.SheafMapLinear.Read(sheafMap).AsFact().At(W)))
				inverse := c.TermAs[Fun[E, D]](
					"inverse_on(F(inverse_on(C.objects, Θ.obj, V)).carrier, θ(inverse_on(C.objects, Θ.obj, V)))")
				pulled := c.TermAs[Fun[E, I]](
					"φ(inverse_on(C.objects, Θ.obj, V)) ∘ " +
						"inverse_on(F(inverse_on(C.objects, Θ.obj, V)).carrier, θ(inverse_on(C.objects, Θ.obj, V)))")
				conjugate := c.TermAs[Fun[E, Z]](
					"τ(inverse_on(C.objects, Θ.obj, V)) ∘ " +
						"(φ(inverse_on(C.objects, Θ.obj, V)) ∘ " +
						"    inverse_on(F(inverse_on(C.objects, Θ.obj, V)).carrier, θ(inverse_on(C.objects, Θ.obj, V))))")
				composite := c.Have(
					"τ ∘ φ ∘ θ⁻¹ over the preimage is linear",
					"module_homomorphism(R, "+
						"    F'(V), "+
						"    K'(V), "+
						"    τ(inverse_on(C.objects, Θ.obj, V)) ∘ "+
						"    (φ(inverse_on(C.objects, Θ.obj, V)) ∘ "+
						"        inverse_on(F(inverse_on(C.objects, Θ.obj, V)).carrier, "+
						"            θ(inverse_on(C.objects, Θ.obj, V)))))",
					By(
						c.Unfolded(back, module_homomorphism.ModuleIsomorphismDef),
						c.Unfolded(isoK, module_homomorphism.ModuleIsomorphismDef),
						phiW,
						module_homomorphism.HomCompose.At(
							R,
							FPrime.Apply(V),
							F.Apply(W),
							K.Apply(W),
							inverse,
							c.TermAs[Fun[D, I]]("φ(inverse_on(C.objects, Θ.obj, V))")),
						module_homomorphism.HomCompose.At(
							R,
							FPrime.Apply(V),
							K.Apply(W),
							KPrime.Apply(V),
							pulled,
							c.TermAs[Fun[I, Z]]("τ(inverse_on(C.objects, Θ.obj, V))"))))
				agree := c.Have(
					"on the sections over V it is φ' over V",
					Statement{
						Binders: "∀y:E.",
						Hypotheses: []string{
							"y ∈ F'(V).carrier",
						},
						Conclusion: "φ'(V, y) = " +
							"(τ(inverse_on(C.objects, Θ.obj, V)) ∘ " +
							"    (φ(inverse_on(C.objects, Θ.obj, V)) ∘ " +
							"        inverse_on(F(inverse_on(C.objects, Θ.obj, V)).carrier, " +
							"            θ(inverse_on(C.objects, Θ.obj, V)))))(y)",
					},
					Simp(Fwd(functions.ComposeApply)),
					Derive(func(d *Argument) {
						y := d.FixAs[E]("y")
						preimage := d.Have(
							"θ⁻¹ lifts y to a section over the preimage",
							"«section preimage»(inverse_on(C.objects, Θ.obj, V), y) ∈ "+
								"F(inverse_on(C.objects, Θ.obj, V)).carrier ∧ "+
								"θ(inverse_on(C.objects, Θ.obj, V), «section preimage»(inverse_on(C.objects, Θ.obj, V), y)) = y",
							By(base, d.Assume(), lift.At(W, y)))
						d.Show(
							"the square at the preimage",
							By(
								base,
								preimage,
								square.At(W, d.TermAs[D]("«section preimage»(inverse_on(C.objects, Θ.obj, V), y)"))))
					}))
				c.Show(
					"so φ' over V is linear",
					By(
						composite,
						agree,
						module_homomorphism.HomCongruence.At(
							R, FPrime.Apply(V), KPrime.Apply(V), conjugate, c.TermAs[Fun[E, Z]]("φ'(V)"))))
			}))
		natural := a.Have(
			"φ' commutes with the restrictions",
			Statement{
				Binders: "∀g:M. ∀y:E.",
				Hypotheses: []string{
					"g ∈ C'.morphisms",
					"y ∈ F'(C'.target(g)).carrier",
				},
				Conclusion: "φ'(C'.source(g), res'(g, y)) = r'(g, φ'(C'.target(g), y))",
			},
			Derive(func(c *Argument) {
				g, y := c.FixAs[M]("g"), c.FixAs[E]("y")
				guard := c.Conjuncts(
					c.Assume(),
					"g is a morphism of C'",
					"y is a section over its target")
				h := c.TermAs[M]("inverse_on(C.morphisms, Θ.map, g)")
				target, source :=
					c.TermAs[A]("C.target(inverse_on(C.morphisms, Θ.map, g))"),
					c.TermAs[A]("C.source(inverse_on(C.morphisms, Θ.map, g))")
				x := c.TermAs[D]("«section preimage»(C.target(inverse_on(C.morphisms, Θ.map, g)), y)")
				data := c.Have(
					"Θ carries the preimage of g to g and its ends to the ends of g",
					"inverse_on(C.morphisms, Θ.map, g) ∈ C.morphisms ∧ "+
						"Θ.map(inverse_on(C.morphisms, Θ.map, g)) = g ∧ "+
						"Θ.obj(C.source(inverse_on(C.morphisms, Θ.map, g))) = C'.source(g) ∧ "+
						"Θ.obj(C.target(inverse_on(C.morphisms, Θ.map, g))) = C'.target(g)",
					By(guard[0], morphismBack.At(g)))
				ends := c.Have(
					"the ends of the preimage are objects of C",
					"C.source(inverse_on(C.morphisms, Θ.map, g)) ∈ C.objects ∧ "+
						"C.target(inverse_on(C.morphisms, Θ.map, g)) ∈ C.objects",
					By(data, category.MorphismEnds.Read(restriction[0]).AsFact().At(h)))
				preimage := c.Have(
					"θ⁻¹ lifts y to a section x over the target of the preimage",
					"«section preimage»(C.target(inverse_on(C.morphisms, Θ.map, g)), y) ∈ "+
						"F(C.target(inverse_on(C.morphisms, Θ.map, g))).carrier ∧ "+
						"θ(C.target(inverse_on(C.morphisms, Θ.map, g)), "+
						"    «section preimage»(C.target(inverse_on(C.morphisms, Θ.map, g)), y)) = "+
						"y",
					By(ends, data, guard[1], lift.At(target, y)))
				restricted := c.Have(
					"the restriction of x along the preimage is a section over its source",
					"res(inverse_on(C.morphisms, Θ.map, g), "+
						"    «section preimage»(C.target(inverse_on(C.morphisms, Θ.map, g)), y)) ∈ "+
						"F(C.source(inverse_on(C.morphisms, Θ.map, g))).carrier",
					By(data, preimage, restriction[1].At(h, x)))
				phiTarget := c.Have(
					"φ over the target of the preimage is linear",
					"module_homomorphism(R, "+
						"    F(C.target(inverse_on(C.morphisms, Θ.map, g))), "+
						"    K(C.target(inverse_on(C.morphisms, Θ.map, g))), "+
						"    φ(C.target(inverse_on(C.morphisms, Θ.map, g))))",
					By(ends, site.SheafMapLinear.Read(sheafMap).AsFact().At(target)))
				value := c.Have(
					"φ carries x to a section of K",
					"φ(C.target(inverse_on(C.morphisms, Θ.map, g)), "+
						"    «section preimage»(C.target(inverse_on(C.morphisms, Θ.map, g)), y)) ∈ "+
						"K(C.target(inverse_on(C.morphisms, Θ.map, g))).carrier",
					By(preimage, module_homomorphism.HomIn.Read(phiTarget).AsFact().At(x)))
				c.Show(
					"the squares of θ, φ, τ and of φ' at the two ends compose",
					By(
						data,
						ends,
						preimage,
						restricted,
						value,
						naturalF.At(h, x),
						site.SheafMapNatural.Read(sheafMap).AsFact().At(h, x),
						naturalK.At(
							h,
							c.TermAs[I](
								"φ(C.target(inverse_on(C.morphisms, Θ.map, g)), "+
									"    «section preimage»(C.target(inverse_on(C.morphisms, Θ.map, g)), y))")),
						square.At(
							source,
							c.TermAs[D](
								"res(inverse_on(C.morphisms, Θ.map, g), "+
									"    «section preimage»(C.target(inverse_on(C.morphisms, Θ.map, g)), y))")),
						square.At(target, x)))
			}))
		a.Show(
			"φ' is a map of presheaves of modules",
			site.SiteSheafMapDef.Intro(By(linear, natural)))
	}),
})}

// TransportShortExact — a short exact sequence of sheaves of modules on a
// coverage, transported term by term along transports that commute with
// its maps, is a short exact sequence: the terms are sheaves and the maps
// are maps of presheaves (TransportTargetSheaf, TransportSheafMap); over
// the image of W the sequence is the one over W carried by three
// bijections, so it is exact there (ExactAcrossBijections); and a section
// of L' over the image of W lifts locally along the image of the covering
// family over which its preimage lifts.
var TransportShortExact = transportShortExactThm{family.Add(registry.ProofEntry{
	Name: "TransportShortExact",
	Key:  "prop_a2a42333c50da2b0",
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
			"∀r:(M → I → I). " +
			"∀L:(A → module_ops(B, N)). " +
			"∀v:(M → N → N). " +
			"∀i:(A → D → I). " +
			"∀p:(A → I → N). " +
			"∀K':(A → module_ops(B, Z)). " +
			"∀r':(M → Z → Z). " +
			"∀L':(A → module_ops(B, G)). " +
			"∀v':(M → G → G). " +
			"∀i':(A → E → Z). " +
			"∀p':(A → Z → G). " +
			"∀τ:(A → I → Z). " +
			"∀κ:(A → N → G).",
		Hypotheses: []string{
			"coverage(C, J)",
			"site_short_exact(R, C, J, F, res, K, r, L, v, i, p)",
			"«site transport»",
			"site_transport(R, C, J, K, r, C', J', K', r', Θ, τ)",
			"site_transport(R, C, J, L, v, C', J', L', v', Θ, κ)",
			"∀W:A. ∀s:D. W ∈ C.objects ∧ s ∈ F(W).carrier ⇒ τ(W, i(W, s)) = i'(Θ.obj(W), θ(W, s))",
			"∀W:A. ∀s:I. W ∈ C.objects ∧ s ∈ K(W).carrier ⇒ κ(W, p(W, s)) = p'(Θ.obj(W), τ(W, s))",
		},
		Conclusion: "site_short_exact(R, C', J', F', res', K', r', L', v', i', p')",
	}, func(
		a *Argument,
		R, C, J, F, res, CPrime, JPrime, FPrime, resPrime, Θ, θ Term,
		K, r, L, v, i, p, KPrime, rPrime, LPrime, vPrime, iPrime, pPrime, τ, κ Term,
		coverage, exact, transportF, transportK, transportL, inclusion, projection Fact,
	) {
		sites := Read(SiteTransportSites, transportF)
		iso := Read(IsomorphismOfSitesCategories, sites)
		objectBack := Read(category.IsomorphismOfCategoriesObjectPreimage, iso)
		sectionsF := Read(SiteTransportSections, transportF)
		sectionsK := Read(SiteTransportSections, transportK)
		sectionsL := Read(SiteTransportSections, transportL)
		parts := a.Conjuncts(
			a.Unfolded(exact, site.SiteShortExactDef),
			"F is a sheaf",
			"K is a sheaf",
			"L is a sheaf",
			"i is a map of presheaves",
			"p is a map of presheaves",
			"over each object i is one-to-one with image the kernel of p",
			"p is onto locally")
		presheafF := a.Conjuncts(
			a.Unfolded(parts[0], site.ModuleSiteSheafDef),
			"F is a presheaf of modules",
			"its sections are a sheaf")[0]
		presheafK := a.Conjuncts(
			a.Unfolded(parts[1], site.ModuleSiteSheafDef),
			"K is a presheaf of modules",
			"its sections are a sheaf")[0]
		presheafL := a.Conjuncts(
			a.Unfolded(parts[2], site.ModuleSiteSheafDef),
			"L is a presheaf of modules",
			"its sections are a sheaf")[0]
		covering := a.Conjuncts(
			a.Unfolded(coverage, site.CoverageDef),
			"C is a category",
			"a covering family of an object consists of morphisms into it",
			"the identity covers",
			"covering families pull back up to refinement",
			"covering families compose")
		sheaves := a.Have(
			"the three transported presheaves are sheaves",
			"module_site_sheaf(R, C', J', F', res') ∧ "+
				"module_site_sheaf(R, C', J', K', r') ∧ "+
				"module_site_sheaf(R, C', J', L', v')",
			By(
				coverage,
				parts[0],
				parts[1],
				parts[2],
				transportF,
				transportK,
				transportL,
				At(TransportTargetSheaf, R, C, J, F, res, CPrime, JPrime, FPrime, resPrime, Θ, θ),
				At(TransportTargetSheaf, R, C, J, K, r, CPrime, JPrime, KPrime, rPrime, Θ, τ),
				At(TransportTargetSheaf, R, C, J, L, v, CPrime, JPrime, LPrime, vPrime, Θ, κ)))
		inclusionMap := a.Have(
			"the transported inclusion is a map of presheaves",
			"site_sheaf_map(R, C', F', res', K', r', i')",
			By(
				presheafF,
				transportF,
				transportK,
				parts[3],
				inclusion,
				At(
					TransportSheafMap,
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
					K,
					r,
					KPrime,
					rPrime,
					τ,
					i,
					iPrime)))
		projectionMap := a.Have(
			"the transported projection is a map of presheaves",
			"site_sheaf_map(R, C', K', r', L', v', p')",
			By(
				presheafK,
				transportK,
				transportL,
				parts[4],
				projection,
				At(
					TransportSheafMap,
					R,
					C,
					J,
					K,
					r,
					CPrime,
					JPrime,
					KPrime,
					rPrime,
					Θ,
					τ,
					L,
					v,
					LPrime,
					vPrime,
					κ,
					p,
					pPrime)))
		leftExact := a.Have(
			"over each object of C' the transported inclusion is "+
				"one-to-one with image the kernel of the projection",
			Statement{
				Binders: "∀V:A.",
				Hypotheses: []string{
					"V ∈ C'.objects",
				},
				Conclusion: "injective_on(F'(V).carrier, i'(V)) ∧ " +
					"exact_at(L'(V).zero, F'(V).carrier, K'(V).carrier, i'(V), p'(V))",
			},
			Derive(func(c *Argument) {
				V := c.Fix("V")
				W := c.Term("inverse_on(C.objects, Θ.obj, V)")
				base := c.Have(
					"V is the image of its preimage W",
					"inverse_on(C.objects, Θ.obj, V) ∈ C.objects ∧ Θ.obj(inverse_on(C.objects, Θ.obj, V)) = V",
					By(c.Assume(), objectBack.At(V)))
				isoF := c.Have(
					"θ over W is an isomorphism onto the sections of F' over V",
					"module_isomorphism(R, "+
						"    F(inverse_on(C.objects, Θ.obj, V)), "+
						"    F'(V), "+
						"    θ(inverse_on(C.objects, Θ.obj, V)))",
					By(Normalized, base, sectionsF.At(W)))
				isoK := c.Have(
					"τ over W is an isomorphism onto the sections of K' over V",
					"module_isomorphism(R, "+
						"    K(inverse_on(C.objects, Θ.obj, V)), "+
						"    K'(V), "+
						"    τ(inverse_on(C.objects, Θ.obj, V)))",
					By(Normalized, base, sectionsK.At(W)))
				isoL := c.Have(
					"κ over W is an isomorphism onto the sections of L' over V",
					"module_isomorphism(R, "+
						"    L(inverse_on(C.objects, Θ.obj, V)), "+
						"    L'(V), "+
						"    κ(inverse_on(C.objects, Θ.obj, V)))",
					By(Normalized, base, sectionsL.At(W)))
				kappaW := c.Conjuncts(
					c.Unfolded(isoL, module_homomorphism.ModuleIsomorphismDef),
					"κ over W is linear",
					"κ over W is one-to-one",
					"κ over W is onto")
				moduleL := c.Have(
					"the sections of L over W form a module",
					"module_on(R, L(inverse_on(C.objects, Θ.obj, V)))",
					By(base, site.ModulePresheafModule.Read(presheafL).AsFact().At(W)))
				projectionW := c.Have(
					"p over W is linear",
					"module_homomorphism(R, "+
						"    K(inverse_on(C.objects, Θ.obj, V)), "+
						"    L(inverse_on(C.objects, Θ.obj, V)), "+
						"    p(inverse_on(C.objects, Θ.obj, V)))",
					By(base, site.SheafMapLinear.Read(parts[4]).AsFact().At(W)))
				squareI := c.Have(
					"over W the inclusion square commutes",
					Statement{
						Binders: "∀u:D.",
						Hypotheses: []string{
							"u ∈ F(inverse_on(C.objects, Θ.obj, V)).carrier",
						},
						Conclusion: "τ(inverse_on(C.objects, Θ.obj, V), i(inverse_on(C.objects, Θ.obj, V), u)) = " +
							"i'(V, θ(inverse_on(C.objects, Θ.obj, V), u))",
					},
					Derive(func(d *Argument) {
						u := d.Fix("u")
						d.Show(
							"the square at W",
							By(base, d.Assume(), inclusion.At(W, u)))
					}))
				squareP := c.Have(
					"over W the projection square commutes",
					Statement{
						Binders: "∀u:I.",
						Hypotheses: []string{
							"u ∈ K(inverse_on(C.objects, Θ.obj, V)).carrier",
						},
						Conclusion: "κ(inverse_on(C.objects, Θ.obj, V), p(inverse_on(C.objects, Θ.obj, V), u)) = " +
							"p'(V, τ(inverse_on(C.objects, Θ.obj, V), u))",
					},
					Derive(func(d *Argument) {
						u := d.Fix("u")
						d.Show(
							"the square at W",
							By(base, d.Assume(), projection.At(W, u)))
					}))
				c.Show(
					"the sequence over W, carried by θ, τ and κ",
					By(
						base,
						parts[5].At(W),
						group.OneIn.Read(module.AddGroupOn.Read(moduleL)),
						module_homomorphism.HomIn.Read(projectionW),
						c.Unfolded(isoF, module_homomorphism.ModuleIsomorphismDef),
						c.Unfolded(isoK, module_homomorphism.ModuleIsomorphismDef),
						kappaW[1],
						module_homomorphism.HomZero.Read(kappaW[0]),
						squareI,
						squareP,
						At(module_homomorphism.ExactAcrossBijections,
							c.Term("F(inverse_on(C.objects, Θ.obj, V)).carrier"),
							c.Term("K(inverse_on(C.objects, Θ.obj, V)).carrier"),
							c.Term("L(inverse_on(C.objects, Θ.obj, V)).carrier"),
							c.Term("F'(V).carrier"),
							c.Term("K'(V).carrier"),
							c.Term("L(inverse_on(C.objects, Θ.obj, V)).zero"),
							c.Term("L'(V).zero"),
							c.Term("i(inverse_on(C.objects, Θ.obj, V))"),
							c.Term("p(inverse_on(C.objects, Θ.obj, V))"),
							c.Term("i'(V)"),
							c.Term("p'(V)"),
							c.Term("θ(inverse_on(C.objects, Θ.obj, V))"),
							c.Term("τ(inverse_on(C.objects, Θ.obj, V))"),
							c.Term("κ(inverse_on(C.objects, Θ.obj, V))"))))
			}))
		onto := a.Have(
			"a section of L' lifts to K' over the members of a covering family",
			Statement{
				Binders: "∀V:A. ∀y:G.",
				Hypotheses: []string{
					"V ∈ C'.objects",
					"y ∈ L'(V).carrier",
				},
				Conclusion: "(∃T:set(M). " +
					"    T ∈ J'(V) ∧ " +
					"    (∀g:M. g ∈ T ⇒ (∃u:Z. u ∈ K'(C'.source(g)).carrier ∧ p'(C'.source(g), u) = v'(g, y))))",
			},
			Derive(func(c *Argument) {
				V := c.Fix("V")
				y := c.Fix("y")
				guard := c.Conjuncts(
					c.Assume(),
					"V is an object of C'",
					"y is a section of L' over V")
				W := c.Term("inverse_on(C.objects, Θ.obj, V)")
				base := c.Have(
					"V is the image of its preimage W",
					"inverse_on(C.objects, Θ.obj, V) ∈ C.objects ∧ Θ.obj(inverse_on(C.objects, Θ.obj, V)) = V",
					By(guard[0], objectBack.At(V)))
				isoL := c.Have(
					"κ over W is an isomorphism onto the sections of L' over V",
					"module_isomorphism(R, "+
						"    L(inverse_on(C.objects, Θ.obj, V)), "+
						"    L'(V), "+
						"    κ(inverse_on(C.objects, Θ.obj, V)))",
					By(Normalized, base, sectionsL.At(W)))
				x, preimage := c.Obtain(
					"y is the image under κ of a section x of L over W",
					"∃x:N. x ∈ L(inverse_on(C.objects, Θ.obj, V)).carrier ∧ κ(inverse_on(C.objects, Θ.obj, V), x) = y",
					By(
						guard[1],
						c.Unfolded(isoL, module_homomorphism.ModuleIsomorphismDef),
						At(
							set_basic.InImage,
							c.Term("κ(inverse_on(C.objects, Θ.obj, V))"),
							c.Term("L(inverse_on(C.objects, Θ.obj, V)).carrier"),
							y)))
				S, local := c.Obtain(
					"x lifts to K over the members of a covering family S of W",
					"∃S:set(M). "+
						"    S ∈ J(inverse_on(C.objects, Θ.obj, V)) ∧ "+
						"    (∀f:M. f ∈ S ⇒ (∃u:I. u ∈ K(C.source(f)).carrier ∧ p(C.source(f), u) = v(f, x)))",
					By(base, preimage, parts[6].At(W, x)))
				lifts := c.Conjuncts(
					local,
					"S covers W",
					"x lifts over each member of S")
				images := c.Conjuncts(
					GroupPremises(
						coverage, sites, base, At(IsomorphismOfSitesCoverImages, C, J, CPrime, JPrime, Θ, W)),
					"the image of a covering family of W covers its image",
					"a covering family of the image of W is the image of one of W")
				c.Take(c.Term("image(Θ.map, S)"))
				c.Show(
					"the image of S covers V, and over the image of each member τ carries the lift",
					SplitConjAll(
						Case(
							"the image of S covers V",
							By(base, lifts[0], images[0].At(S))),
						Case(
							"y lifts over the image of each member of S",
							Derive(func(d *Argument) {
								g := d.Fix("g")
								f, from := d.Obtain(
									"g is the image of a member f of S",
									"∃f:M. g = Θ.map(f) ∧ f ∈ S",
									By(d.Assume(), At(set_basic.InImage, d.Term("Θ.map"), S, g)))
								u, lifted := d.Obtain(
									"x restricted along f lifts to a section u of K",
									"∃u:I. u ∈ K(C.source(f)).carrier ∧ p(C.source(f), u) = v(f, x)",
									By(from, lifts[1].At(f)))
								arrow := d.Have(
									"f is a morphism into W, whose source is an object",
									"f ∈ C.morphisms ∧ C.target(f) = inverse_on(C.objects, Θ.obj, V) ∧ C.source(f) ∈ C.objects",
									By(
										base,
										lifts[0],
										from,
										covering[1].At(W, S, f),
										category.MorphismEnds.Read(covering[0]).AsFact().At(f)))
								ends := d.Have(
									"Θ carries the source of f to the source of g",
									"C'.source(Θ.map(f)) = Θ.obj(C.source(f))",
									By(
										arrow,
										category.FunctorMapEnds.Read(category.IsomorphismOfCategoriesFunctor.Read(iso)).AsFact().At(f)))
								isoK := d.Have(
									"τ over the source of f is an isomorphism",
									"module_isomorphism(R, K(C.source(f)), K'(Θ.obj(C.source(f))), τ(C.source(f)))",
									By(arrow, sectionsK.At(d.Term("C.source(f)"))))
								d.Take(d.Term("τ(C.source(f), u)"))
								d.Show(
									"τ carries u to a lift of y along g",
									By(
										from,
										lifted,
										arrow,
										ends,
										preimage,
										d.Unfolded(isoK, module_homomorphism.ModuleIsomorphismDef),
										module_homomorphism.HomIn,
										projection.At(d.Term("C.source(f)"), u),
										Read(SiteTransportNatural, transportL).At(f, x)))
							}))))
			}))
		a.Show(
			"the transported sequence is short exact",
			By(
				sheaves,
				inclusionMap,
				projectionMap,
				leftExact,
				onto,
				At(site.SiteShortExactDef,
					R, CPrime, JPrime, FPrime, resPrime, KPrime, rPrime, LPrime, vPrime, iPrime, pPrime)))
	}),
})}
