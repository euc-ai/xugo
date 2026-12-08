// generic_fibre_covers.go — taking function fields on a covering family: the
// images of the family, its tuples and its decompositions, and the Čech
// cohomology of a presheaf of the field's site and of its pullback to the
// curve's site.

package curve_etale_site

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/category/category"
	"github.com/euc-ai/xugo/library/proofs/category/site/cech/cech_complex"
	"github.com/euc-ai/xugo/library/proofs/category/site/cech/cech_pullback"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/curve/curve_etale_objects"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/field_etale_site"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// GenericFibreCovers — Taking function fields is a functor from the étale site of the geometric curve to the étale site of its function field that carries covering families to covering families, tuples to tuples and, where it is one-to-one on the family, decompositions to decompositions; a presheaf of the field's site read on the curve's site is a presheaf whose Čech complex on a covering family receives the image family's by a cochain map, an isomorphism on cohomology, and on the complexes where the functor is one-to-one on the family. A covering family has a member, so its image is not empty; a functor carries tuples to tuples (FunctorOverlapTuples); and this one, faithful and lifting tuples (EtaleGenericTupleLift), carries decompositions and Čech complexes over by the pullback along a functor (OverlapDecompositionImage, CechPullbackIsomorphism).
var GenericFibreCovers = genericFibreCoversThm{family.Add(registry.ProofEntry{
	Name: "GenericFibreCovers",
	Key:  "prop_dbb38d138e0004ee",
	Build: family.Theorem(Statement{
		Binders: "∀X:geometric_curve_on(A). " +
			"∀U:prod(set(A), prod(set(A), set(A))). " +
			"∀S:set(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A)). " +
			"∀R:ring_ops(B). " +
			"∀G:(set(A) → module_ops(B, D)). " +
			"∀r:(morphism_triple(set(A), A → A) → D → D).",
		Conclusion: "functor(«etaleSite», «fieldSite», «generic») ∧ " +
			"(U ∈ «etaleSite».objects ∧ S ∈ «etaleCovers»(U) ⇒ " +
			"    image(«generic».map, S) ∈ " +
			"    field_etale_coverage(X.ambient, «geometricField», «generic».obj(U)) ∧ " +
			"    (∀p:num. " +
			"    ∀c:prod(num, " +
			"            num → " +
			"            prod(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A), " +
			"                morphism_triple(prod(set(A), prod(set(A), set(A))), A → A))). " +
			"        c ∈ overlap_tuples(«etaleSite», S, p) ⇒ " +
			"        overlap_image(«generic», c) ∈ overlap_tuples(«fieldSite», image(«generic».map, S), p) ∧ " +
			"        overlap_source(«fieldSite», overlap_image(«generic», c)) = " +
			"        «generic».obj(overlap_source(«etaleSite», c))) ∧ " +
			"    (∀p:num. " +
			"    ∀N:set(prod(num, " +
			"                num → " +
			"                prod(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A), " +
			"                    morphism_triple(prod(set(A), prod(set(A), set(A))), A → A)))). " +
			"        injective_on(S, «generic».map) ∧ overlap_decomposition(«etaleSite», S, p, N) ⇒ " +
			"        overlap_decomposition(«fieldSite», " +
			"            image(«generic».map, S), " +
			"            p, " +
			"            image(overlap_image(«generic»), N))) ∧ " +
			"    (module_site_presheaf(R, «fieldSite», G, r) ⇒ " +
			"        module_site_presheaf(R, «etaleSite», «pulledBack», «pulledRestriction») ∧ " +
			"        cochain_map(R, " +
			"            «fieldCech», " +
			"            «curveCech», " +
			"            λn:num. site_cech_pullback(«etaleSite», «generic», G, S)) ∧ " +
			"        (∀n:num. " +
			"            module_isomorphism(R, " +
			"                cohomology_module(«fieldCech», n), " +
			"                cohomology_module(«curveCech», n), " +
			"                cohomology_map(«curveCech», " +
			"                    λm:num. site_cech_pullback(«etaleSite», «generic», G, S), " +
			"                    n))) ∧ " +
			"        (injective_on(S, «generic».map) ⇒ " +
			"            (∀n:num. " +
			"                module_isomorphism(R, " +
			"                    complex_module(«fieldCech», n), " +
			"                    complex_module(«curveCech», n), " +
			"                    site_cech_pullback(«etaleSite», «generic», G, S))))))",
		Abbrev: Abbrev{
			// A presheaf of the field's site read on the curve's site: its modules and its restriction maps.
			{Name: "pulledBack", Text: "λW:prod(set(A), prod(set(A), set(A))). " +
				"    G(etale_chart_field(«separableField», W))"},
			{Name: "pulledRestriction", Text: "λf:morphism_triple(prod(set(A), prod(set(A), set(A))), " +
				"        A → A). " +
				"    r(«generic».map(f))"},
			// The Čech complexes of the presheaf on the field's site and of its pullback on the curve's site.
			{Name: "fieldCech", Text: "site_cech_complex(R, «fieldSite», G, r, image(«generic».map, S))"},
			{Name: "curveCech", Text: "site_cech_complex(R, " +
				"    «etaleSite», " +
				"    «pulledBack», " +
				"    «pulledRestriction», " +
				"    S)"},
		},
	}, func(
		a *Argument,
		x Fact,
		U *Expr[etaleChart],
		S *Expr[Set[etaleArrow]],
		R *Expr[RingOps[B]],
		G *Arrow[Set[A], ModuleOps[B, D]],
		r *Arrow2[fieldArrow, D, D],
	) {
		F := a.TermAs[FieldOps[A]]("«separableField»")
		ambient := a.TermAs[FieldOps[A]]("X.ambient")
		fieldOfX := a.TermAs[Set[A]]("«geometricField»")
		curveSite := a.TermAs[curveCategory]("«etaleSite»")
		fieldSite := a.TermAs[fieldCategory]("«fieldSite»")
		generic := a.TermAs[genericFunctor]("«generic»")
		functorial := a.Have(
			"taking function fields is a functor",
			"functor(«etaleSite», «fieldSite», «generic»)",
			By(EtaleGenericFibreFunctor.Read(x)))
		faithful := a.Have(
			"a faithful one",
			"faithful_functor(«etaleSite», «fieldSite», «generic»)",
			By(etaleGenericFibreFaithful.Read(x)))
		lifting := a.Have(
			"which lifts tuples: a tuple of the image of a family "+
				"into U is the image of one with prescribed members",
			Statement{
				Binders: "∀S':set(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A)). " +
					"∀q:num. " +
					"∀y:prod(num, num → prod(morphism_triple(set(A), A → A), morphism_triple(set(A), A → A))). " +
					"∀u:(num → morphism_triple(prod(set(A), prod(set(A), set(A))), A → A)).",
				Hypotheses: []string{
					"∀f:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A). " +
						"    f ∈ S' ⇒ f ∈ «etaleSite».morphisms ∧ «etaleSite».target(f) = U",
					"y ∈ overlap_tuples(«fieldSite», image(«generic».map, S'), q)",
					"∀j:num. j ≤ q ⇒ u(j) ∈ S' ∧ «generic».map(u(j)) = fst(snd(y, j))",
				},
				Conclusion: "∃d:prod(num, " +
					"        num → " +
					"        prod(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A), " +
					"            morphism_triple(prod(set(A), prod(set(A), set(A))), A → A))). " +
					"    d ∈ overlap_tuples(«etaleSite», S', q) ∧ " +
					"    overlap_image(«generic», d) = y ∧ " +
					"    (∀j:num. j ≤ q ⇒ fst(snd(d, j)) = u(j))",
			},
			By(At(Read(EtaleGenericTupleLift, x), U)))
		pulledBack := a.Have(
			"the presheaf read on the curve's site takes an object to the value of G at its image",
			"«pulledBack» = λW:prod(set(A), prod(set(A), set(A))). G(«generic».obj(W))",
			Funext(),
			By(EtaleGenericFibreDef.At(F)))
		a.Do(SplitConj(
			Case(
				"taking function fields is a functor",
				By(functorial)),
			Case(
				"on a covering family of an object it carries covers, tuples "+
					"and decompositions, and identifies the Čech cohomology",
				Derive(func(b *Argument) {
					given := b.Conjuncts(
						b.Assume(),
						"U is an object",
						"S covers it")
					members := b.Have(
						"the members of S are morphisms into U",
						Statement{
							Binders:    "∀f:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A).",
							Hypotheses: []string{"f ∈ S"},
							Conclusion: "f ∈ «etaleSite».morphisms ∧ «etaleSite».target(f) = U",
						},
						Derive(func(c *Argument) {
							c.FixAs[etaleArrow]("f")
							inS := c.Assume()
							cover := c.Simplified(given[1], Fwd(curve_etale_objects.CurveEtaleCoverageDef))
							c.Show(
								"by the definition of a covering family",
								BySets(inS, cover))
						}))
					morphisms := b.Have(
						"so S consists of morphisms",
						"S ⊆ «etaleSite».morphisms",
						By(members, set_basic.SubsetDef.At(S, b.TermAs[Set[etaleArrow]]("«etaleSite».morphisms"))))
					b.Do(SplitConjAll(
						Case(
							"the image family is not empty, a covering family having a member, so it covers",
							Derive(func(c *Argument) {
								imageMembers := c.Have(
									"the members of the image family are morphisms into the function field of U",
									Statement{
										Binders:    "∀g:morphism_triple(set(A), A → A).",
										Hypotheses: []string{"g ∈ image(«generic».map, S)"},
										Conclusion: "g ∈ «fieldSite».morphisms ∧ g.target = «generic».obj(U)",
									},
									Derive(func(d *Argument) {
										g := d.FixAs[fieldArrow]("g")
										inImage := d.Assume()
										f, preimage := d.ObtainAs[etaleArrow](
											"g is the image of a member f of S",
											"∃f:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A). g = «generic».map(f) ∧ f ∈ S",
											By(inImage, set_basic.InImage.At(d.TermAs[Fun[etaleArrow, fieldArrow]]("«generic».map"), S, g)))
										parts := d.Conjuncts(
											preimage,
											"g is the image of f",
											"f is a member of S")
										d.Show(
											"the functor keeps the morphism f and its target U",
											parts[0].Rw(),
											By(
												parts[1],
												functorial,
												members.At(f),
												category.FunctorMapEnds.At(curveSite, fieldSite, generic, f),
												field_etale_site.FieldEtaleSiteDef.At(ambient, fieldOfX),
												category.CategoryFromHomOperations))
									}))
								_, member := c.ObtainAs[etaleArrow](
									"a covering family has a member",
									"∃f:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A). "+
										"    f ∈ S ∧ f ∈ «etaleSite».morphisms ∧ f.target = U",
									By(given[0], given[1], curve_etale_objects.CoveringFamilyNonempty.Read(x).At(U, S)))
								nonempty := c.Have(
									"so the image family, which holds its image, is not empty",
									"image(«generic».map, S) ≠ ∅",
									BySets(member))
								c.Show(
									"a nonempty family of morphisms into an object covers it",
									Simp(Fwd(field_etale_site.FieldEtaleCoverageDef)),
									BySets(nonempty, imageMembers))
							})),
						Case(
							"a functor carries tuples to tuples",
							Derive(func(c *Argument) {
								p := c.FixAs[Nat]("p")
								t := c.FixAs[etaleOverlap]("c")
								tuple := c.Assume()
								c.Show(
									"by the tuples of the image family",
									By(
										tuple,
										functorial,
										morphisms,
										cech_complex.FunctorOverlapTuples.At(curveSite, fieldSite, generic, S, p, t)))
							})),
						Case(
							"one-to-one on S, a faithful functor that lifts tuples carries decompositions to decompositions",
							Derive(func(c *Argument) {
								p := c.FixAs[Nat]("p")
								N := c.FixAs[Set[etaleOverlap]]("N")
								decomposition := c.Assume()
								c.Show(
									"by the image of a decomposition",
									By(
										decomposition,
										functorial,
										faithful,
										lifting,
										members,
										cech_pullback.OverlapDecompositionImage.At(curveSite, fieldSite, generic, U, S, p, N)))
							})),
						Case(
							"and a presheaf of the field's site read on the curve's has the same Čech cohomology",
							Derive(func(c *Argument) {
								presheaf := c.Assume()
								complexes := c.Have(
									"where the functor is one-to-one on S, the two complexes are isomorphic",
									Statement{
										Hypotheses: []string{"injective_on(S, «generic».map)"},
										Conclusion: "∀n:num. " +
											"    module_isomorphism(R, " +
											"        complex_module(«fieldCech», n), " +
											"        complex_module(site_cech_complex(R, " +
											"                «etaleSite», " +
											"                λW:prod(set(A), prod(set(A), set(A))). G(«generic».obj(W)), " +
											"                «pulledRestriction», " +
											"                S), " +
											"            n), " +
											"        site_cech_pullback(«etaleSite», «generic», G, S))",
									},
									Derive(func(d *Argument) {
										injective := d.Assume()
										n := d.FixAs[Nat]("n")
										d.Show(
											"the pullback along a faithful functor that lifts tuples, one-to-one on S",
											By(
												functorial,
												faithful,
												lifting,
												presheaf,
												members,
												injective,
												cech_pullback.CechPullbackIsomorphism.At(R, curveSite, fieldSite, generic, G, r, S, U, n)))
									}))
								c.Show(
									"by the pullback of the presheaf, the cochain map, and the homotopy equivalence of the complexes",
									pulledBack.Rw(),
									SplitConjAll(
										Case(
											"the presheaf read on the curve's site is a presheaf",
											By(functorial, presheaf, site.ModulePresheafPullback.At(R, curveSite, fieldSite, generic, G, r))),
										Case(
											"the pullback is a cochain map",
											By(
												functorial,
												presheaf,
												morphisms,
												cech_pullback.CechPullbackCochainMap.At(R, curveSite, fieldSite, generic, G, r, S))),
										Case(
											"which induces isomorphisms on cohomology",
											By(
												functorial,
												faithful,
												lifting,
												presheaf,
												members,
												cech_pullback.CechPullbackHomotopyEquivalence.At(R, curveSite, fieldSite, generic, G, r, S, U))),
										Case(
											"and, one-to-one on S, on the complexes",
											By(complexes))))
							})),
					))
				})),
		))
	}),
	Reading: "The functor forgets the chart rings, so it is not injective on objects, and not " +
		"on a covering family either: an object and a basic open of it have the same function " +
		"field and the same map of functions, and the image family, a set, holds them once. For " +
		"the family of the identity of U and such an open the cochains of degree 0 are pairs on " +
		"the curve's site and single values on the field's, so the comparison is not onto in any " +
		"degree; it is an isomorphism on cohomology, which is all that gluing, Hilbert's Theorem " +
		"90 and the vanishing over a quasi-algebraically closed field read. The isomorphisms on " +
		"cohomology and, where the functor is one-to-one on the family, of the complexes hold for " +
		"any presheaf of the field's site and any covering family of the curve's.",
})}
