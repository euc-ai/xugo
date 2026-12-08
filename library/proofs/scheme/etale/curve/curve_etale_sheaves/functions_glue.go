// functions_glue.go — two steps of the gluing of functions on the étale
// site of the geometric curve: a compatible family of functions takes one
// value under two lifts of the generic point that agree after the members'
// maps of functions, and so it is compatible on the étale site of the
// geometric function field, read through the images of its members.

package curve_etale_sheaves

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/category/category"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/curve/curve_etale_objects"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/curve/curve_etale_places"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/curve/curve_etale_site"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/field_etale_site"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/registry"
)

// The objects and morphisms of the étale site of the geometric curve, and
// the morphisms of the étale site of a field.
type (
	siteObject = Prod[Set[A], Prod[Set[A], Set[A]]]
	siteArrow  = MorphismTriple[siteObject, Fun[A, A]]
	fieldArrow = MorphismTriple[Set[A], Fun[A, A]]
)

// functionsAgreeAlongLifts — A compatible family of functions on a covering family takes one value under two lifts of the generic point to the sources of two members that agree after the members' maps of functions: the lifts are the maps of two morphisms from the object the composite chart of their images makes, and these have one composite into the covered object.
var functionsAgreeAlongLifts = functionsAgreeAlongLiftsThm{family.Add(registry.ProofEntry{
	Name: "functionsAgreeAlongLifts",
	Key:  "prop_2f2441c958cea340",
	Build: family.Theorem(Statement{
		Binders: "∀X:geometric_curve_on(A). " +
			"∀U:prod(set(A), prod(set(A), set(A))). " +
			"∀S:set(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A)). " +
			"∀σ:(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A) → A). " +
			"∀f f':morphism_triple(prod(set(A), prod(set(A), set(A))), A → A). " +
			"∀ι ι':(A → A).",
		Hypotheses: []string{
			"S ∈ «etaleCovers»(U)",
			"∀f₁ f₂ g₁ g₂:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A). " +
				"    f₁ ∈ S ∧ " +
				"    f₂ ∈ S ∧ " +
				"    g₁ ∈ «etaleSite».morphisms ∧ " +
				"    g₂ ∈ «etaleSite».morphisms ∧ " +
				"    «etaleSite».target(g₁) = «etaleSite».source(f₁) ∧ " +
				"    «etaleSite».target(g₂) = «etaleSite».source(f₂) ∧ " +
				"    «etaleSite».source(g₁) = «etaleSite».source(g₂) ∧ " +
				"    «etaleSite».compose(f₁, g₁) = «etaleSite».compose(f₂, g₂) ⇒ " +
				"    «pullback»(g₁, σ(f₁)) = «pullback»(g₂, σ(f₂))",
			"f ∈ S",
			"f' ∈ S",
			"ι ∈ «placeLifts»(«separableField».carrier, f.source)",
			"ι' ∈ «placeLifts»(«separableField».carrier, f'.source)",
			"ι ∘ f.map = ι' ∘ f'.map",
		},
		Conclusion: "ι(σ(f)) = ι'(σ(f'))",
	}, func(
		a *Argument,
		curveFact Fact,
		U *Expr[siteObject],
		S *Expr[Set[siteArrow]],
		σ *Arrow[siteArrow, A],
		f, fPrime *Expr[siteArrow],
		ι, ιPrime *Arrow[A, A],
		covering, compatible, member, memberPrime, lift, liftPrime, agree Fact,
	) {
		ambient := a.TermAs[FieldOps[A]]("«separableField»")
		t := a.TermAs[A]("X.coordinate")
		chart0 := a.TermAs[Set[A]]("«geometricChart0»")
		chart1 := a.TermAs[Set[A]]("«geometricChart1»")
		zero := a.TermAs[Nat]("0")
		one := a.TermAs[Nat]("1")
		cover := a.Conjuncts(
			a.Unfolded(covering, curve_etale_objects.CurveEtaleCoverageDef),
			"a finite family",
			"of morphisms into the object",
			"onto on closed points")
		arrows := a.Have(
			"the two members are morphisms into U",
			"f ∈ «etaleSite».morphisms ∧ f.target = U ∧ f' ∈ «etaleSite».morphisms ∧ f'.target = U",
			BySets(member, memberPrime, cover[1].At(f), cover[1].At(fPrime)))
		sources := a.Have(
			"from two objects",
			"f.source ∈ «etaleSite».objects ∧ f'.source ∈ «etaleSite».objects",
			By(
				arrows,
				curve_etale_objects.EtaleCategoryMorphismIff.At(ambient, t, chart0, chart1, f),
				curve_etale_objects.EtaleCategoryMorphismIff.At(ambient, t, chart0, chart1, fPrime)))
		V, VDef := a.LetAs[Fun[Nat, siteObject]]("V", "λj:num. COND(j = 0, f.source, f'.source)")
		κ, κDef := a.LetAs[Fun2[Nat, A, A]]("κ", "λj:num. COND(j = 0, ι, ι')")
		values := a.Conjuncts(
			a.Have(
				"V lists the two sources and κ the two lifts",
				"V(0) = f.source ∧ V(1) = f'.source ∧ κ(0) = ι ∧ κ(1) = ι'",
				κDef.Rw(),
				VDef.Rw(),
				CondRewrite(),
				ByArith()),
			"the first source",
			"the second source",
			"the first lift",
			"the second lift")
		pieces := a.Have(
			"up to 1 the lists hold objects and lifts of the generic point to them",
			"∀j:num. j ≤ 1 ⇒ V(j) ∈ «etaleSite».objects ∧ κ(j) ∈ «placeLifts»(«separableField».carrier, V(j))",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("j")
				bound := b.Assume()
				b.Cases(b.Term("j = 0"))
				b.When(
					"at 0, the first source and its lift",
					func(c *Argument, first Fact) {
						c.Show(
							"the first source is an object with the lift ι",
							By(first, lift, sources, values[0], values[2]))
					})
				b.Otherwise(
					"at 1, the second source and its lift",
					func(c *Argument, notFirst Fact) {
						second := c.Have(
							"j is 1",
							"j = 1",
							ByArith(notFirst, bound))
						c.Show(
							"the second source is an object with the lift ι'",
							By(second, liftPrime, sources, values[1], values[3]))
					})
			}))
		_, WDef := a.LetAs[siteObject](
			"W",
			"(generated_subring(field_ring(«separableField»), "+
				"        «geometricChart0», "+
				"        ⋃{image(κ(j), fst(V(j))):set(A) | j:num | j ≤ 1}), "+
				"    generated_subring(field_ring(«separableField»), "+
				"        «geometricChart1», "+
				"        ⋃{image(κ(j), fst(snd(V(j)))):set(A) | j:num | j ≤ 1}), "+
				"    generated_subring(field_ring(«separableField»), "+
				"        «geometricOverlap», "+
				"        ⋃{image(κ(j), snd(snd(V(j)))):set(A) | j:num | j ≤ 1}))")
		composite := a.Conjuncts(
			a.Have(
				"the rings the images generate are an object W, from which the lifts are morphisms",
				"W ∈ «etaleSite».objects ∧ (∀j:num. j ≤ 1 ⇒ mk_morphism(W, V(j), κ(j)) ∈ «etaleSite».morphisms)",
				By(pieces, WDef, curve_etale_places.CompositeChart.Read(curveFact).At(one, V, κ))),
			"W is an object",
			"the lifts are morphisms from W")
		g := a.TermAs[siteArrow]("mk_morphism(W, f.source, ι)")
		gPrime := a.TermAs[siteArrow]("mk_morphism(W, f'.source, ι')")
		morphisms := a.Have(
			"ι and ι' are the maps of morphisms from W into the two sources",
			"mk_morphism(W, f.source, ι) ∈ «etaleSite».morphisms ∧ "+
				"mk_morphism(W, f'.source, ι') ∈ «etaleSite».morphisms",
			Simp(Rev(values[0]), Rev(values[1]), Rev(values[2]), Rev(values[3])),
			By(composite[1].At(zero), composite[1].At(one)))
		same := a.Have(
			"with one composite into U, since the lifts agree after the members' maps",
			"«etaleSite».compose(f, mk_morphism(W, f.source, ι)) = "+
				"«etaleSite».compose(f', mk_morphism(W, f'.source, ι'))",
			Simp(Fwd(curve_etale_objects.EtaleCategoryOperations)),
			By(agree, arrows))
		a.Show(
			"the family is compatible along the two morphisms from W",
			By(
				compatible.At(f, fPrime, g, gPrime),
				same,
				member,
				memberPrime,
				morphisms,
				curve_etale_objects.EtaleCategoryOperations))
	}),
})}

// functionsCompatibleOnFieldSite — A compatible family of functions on a covering family, moved to the images of its members on the étale site of the geometric function field, is compatible there: two morphisms of that site with one composite after the images of two members are, cut off outside the function fields, lifts of the generic point that agree after the members' maps of functions.
var functionsCompatibleOnFieldSite = functionsCompatibleOnFieldSiteThm{family.Add(registry.ProofEntry{
	Name: "functionsCompatibleOnFieldSite",
	Key:  "prop_58586a6476087f9f",
	Build: family.Theorem(Statement{
		Binders: "∀X:geometric_curve_on(A). " +
			"∀U:prod(set(A), prod(set(A), set(A))). " +
			"∀S:set(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A)). " +
			"∀σ:(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A) → A). " +
			"∀f f':morphism_triple(prod(set(A), prod(set(A), set(A))), A → A). " +
			"∀φ φ' g g':morphism_triple(set(A), A → A).",
		Hypotheses: []string{
			"S ∈ «etaleCovers»(U)",
			"∀f₁:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A). " +
				"    f₁ ∈ S ⇒ σ(f₁) ∈ etale_chart_field(«separableField», «etaleSite».source(f₁))",
			"∀f₁ f₂ g₁ g₂:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A). " +
				"    f₁ ∈ S ∧ " +
				"    f₂ ∈ S ∧ " +
				"    g₁ ∈ «etaleSite».morphisms ∧ " +
				"    g₂ ∈ «etaleSite».morphisms ∧ " +
				"    «etaleSite».target(g₁) = «etaleSite».source(f₁) ∧ " +
				"    «etaleSite».target(g₂) = «etaleSite».source(f₂) ∧ " +
				"    «etaleSite».source(g₁) = «etaleSite».source(g₂) ∧ " +
				"    «etaleSite».compose(f₁, g₁) = «etaleSite».compose(f₂, g₂) ⇒ " +
				"    «pullback»(g₁, σ(f₁)) = «pullback»(g₂, σ(f₂))",
			"f ∈ S",
			"f' ∈ S",
			"«generic».map(f) = φ",
			"«generic».map(f') = φ'",
			"g ∈ «fieldSite».morphisms",
			"g' ∈ «fieldSite».morphisms",
			"«fieldSite».target(g) = «fieldSite».source(φ)",
			"«fieldSite».target(g') = «fieldSite».source(φ')",
			"«fieldSite».compose(φ, g) = «fieldSite».compose(φ', g')",
		},
		Conclusion: "g.map(σ(f)) = g'.map(σ(f'))",
	}, func(
		a *Argument,
		curveFact Fact,
		U *Expr[siteObject],
		S *Expr[Set[siteArrow]],
		σ *Arrow[siteArrow, A],
		f, fPrime *Expr[siteArrow],
		φ, φPrime, g, gPrime *Expr[fieldArrow],
		covering, sections, compatible, member, memberPrime, image, imagePrime Fact,
		arrow, arrowPrime, target, targetPrime, composite Fact,
	) {
		ambient := a.TermAs[FieldOps[A]]("«separableField»")
		t := a.TermAs[A]("X.coordinate")
		chart0 := a.TermAs[Set[A]]("«geometricChart0»")
		chart1 := a.TermAs[Set[A]]("«geometricChart1»")
		carrier := a.TermAs[Set[A]]("«separableField».carrier")
		functionField := a.TermAs[Set[A]]("etale_chart_field(«separableField», U)")
		zero := a.TermAs[A]("«separableField».zero")
		source := a.TermAs[siteObject]("f.source")
		sourcePrime := a.TermAs[siteObject]("f'.source")
		ι := a.TermAs[Fun[A, A]](
			"«lift»(g, f.source)")
		ιPrime := a.TermAs[Fun[A, A]](
			"«lift»(g', f'.source)")
		cover := a.Conjuncts(
			a.Unfolded(covering, curve_etale_objects.CurveEtaleCoverageDef),
			"a finite family",
			"of morphisms into the object",
			"onto on closed points")
		arrows := a.Conjuncts(
			a.Have(
				"the two members are morphisms into U from objects, with their maps of functions",
				"f ∈ «etaleSite».morphisms ∧ "+
					"f.target = U ∧ "+
					"f.source ∈ «etaleSite».objects ∧ "+
					"etale_chart_embedding(«separableField», "+
					"    «geometricChart0», "+
					"    «geometricChart1», "+
					"    f.source, "+
					"    U, "+
					"    f.map) ∧ "+
					"f' ∈ «etaleSite».morphisms ∧ "+
					"f'.target = U ∧ "+
					"f'.source ∈ «etaleSite».objects ∧ "+
					"etale_chart_embedding(«separableField», "+
					"    «geometricChart0», "+
					"    «geometricChart1», "+
					"    f'.source, "+
					"    U, "+
					"    f'.map)",
				BySets(member, memberPrime, cover[1].At(f), cover[1].At(fPrime))),
			"f is a morphism",
			"into U",
			"from an object",
			"with an embedding of function fields as its map",
			"f' is a morphism",
			"into U",
			"from an object",
			"with an embedding of function fields as its map")
		atImage := a.Simplified(target, Rev(image))
		atImagePrime := a.Simplified(targetPrime, Rev(imagePrime))
		targets := a.Have(
			"g and g' arrive at the function fields of the sources of f and f'",
			"g.target = etale_chart_field(«separableField», f.source) ∧ "+
				"g'.target = etale_chart_field(«separableField», f'.source)",
			By(atImage, atImagePrime, curve_etale_site.EtaleGenericFibreDef))
		agree := a.Have(
			"after the maps of f and f' the maps of g and g' agree on the function field of U",
			"∀x:A. x ∈ etale_chart_field(«separableField», U) ⇒ g.map(f.map(x)) = g'.map(f'.map(x))",
			Derive(func(b *Argument) {
				b.FixAs[A]("x")
				inField := b.Assume()
				maps := b.Simplified(
					composite,
					Rev(image),
					Rev(imagePrime),
					Fwd(curve_etale_site.EtaleGenericFibreDef),
					Fwd(field_etale_site.FieldEtaleMorphismDef),
					Fwd(functions.NormalizeOnComposeInner),
					Fwd(category.MorphismTripleData.Inj),
					Fwd(arrows[1]),
					Fwd(arrows[5]),
					Fwd(functions.NormalizeOnEqIff))
				b.Show(
					"the composites have one map on the function field of U",
					By(maps, inField, functions.ComposeApply))
			}))
		lands := a.Have(
			"the maps of f and f' carry the function field of U into those of their sources",
			Statement{
				Binders:    "∀x:A.",
				Hypotheses: []string{"x ∈ etale_chart_field(«separableField», U)"},
				Conclusion: "f.map(x) ∈ etale_chart_field(«separableField», f.source) ∧ " +
					"f'.map(x) ∈ etale_chart_field(«separableField», f'.source)",
			},
			Derive(func(b *Argument) {
				x := b.FixAs[A]("x")
				inField := b.Assume()
				hom := b.Conjuncts(
					b.Unfolded(arrows[3], curve_etale_objects.EtaleChartEmbeddingDef),
					"the map of f vanishes off the function field of U",
					"it is a ring homomorphism",
					"it fixes the base's charts",
					"it keeps the first chart ring",
					"it keeps the second chart ring")[1]
				homPrime := b.Conjuncts(
					b.Unfolded(arrows[7], curve_etale_objects.EtaleChartEmbeddingDef),
					"the map of f' vanishes off the function field of U",
					"it is a ring homomorphism",
					"it fixes the base's charts",
					"it keeps the first chart ring",
					"it keeps the second chart ring")[1]
				b.Show(
					"ring homomorphisms keep their carriers",
					By(
						inField,
						ring_homomorphism.MapIn.Read(hom).AsFact().At(x),
						ring_homomorphism.MapIn.Read(homPrime).AsFact().At(x)))
			}))
		lifts := a.Have(
			"cut off outside those function fields, the maps of g and g' are lifts of the generic point",
			"«lift»(g, f.source) ∈ «placeLifts»(«separableField».carrier, f.source) ∧ "+
				"«lift»(g', f'.source) ∈ «placeLifts»(«separableField».carrier, f'.source)",
			By(
				arrow,
				arrowPrime,
				targets,
				arrows[2],
				arrows[6],
				curve_etale_site.FieldArrowGenericLift.Read(curveFact).At(source, g),
				curve_etale_site.FieldArrowGenericLift.Read(curveFact).At(sourcePrime, gPrime)))
		alongF := a.Conjuncts(
			a.Unfolded(
				a.Have(
					"after the map of f, the first lift is a lift to U",
					"«lift»(g, f.source) ∘ f.map ∈ «placeLifts»(«separableField».carrier, U)",
					By(
						lifts,
						arrows[0],
						arrows[1],
						curve_etale_objects.PlaceLiftAlongMorphism.At(ambient, t, chart0, chart1, carrier, f, ι))),
				curve_etale_objects.EtalePlaceLiftsDef),
			"it vanishes off the function field of U",
			"it is a ring homomorphism",
			"it fixes the base's charts",
			"it carries a chart ring into the separable closure")
		alongFPrime := a.Conjuncts(
			a.Unfolded(
				a.Have(
					"after the map of f', the second lift is a lift to U",
					"«lift»(g', f'.source) ∘ f'.map ∈ «placeLifts»(«separableField».carrier, U)",
					By(
						lifts,
						arrows[4],
						arrows[5],
						curve_etale_objects.PlaceLiftAlongMorphism.At(
							ambient, t, chart0, chart1, carrier, fPrime, ιPrime))),
				curve_etale_objects.EtalePlaceLiftsDef),
			"it vanishes off the function field of U",
			"it is a ring homomorphism",
			"it fixes the base's charts",
			"it carries a chart ring into the separable closure")
		pointwise := a.Have(
			"on the function field of U the two lifts agree after the members' maps",
			Statement{
				Binders:    "∀x:A.",
				Hypotheses: []string{"x ∈ etale_chart_field(«separableField», U)"},
				Conclusion: "«lift»(g, f.source, f.map(x)) = «lift»(g', f'.source, f'.map(x))",
			},
			By(agree, lands, functions.NormalizeOnIn))
		same := a.Have(
			"so they are one map",
			"«lift»(g, f.source) ∘ f.map = «lift»(g', f'.source) ∘ f'.map",
			By(
				alongF[0],
				alongFPrime[0],
				pointwise,
				functions.ComposeApply,
				functions.NormalizedEqIff.At(
					functionField,
					zero,
					a.TermAs[Fun[A, A]]("«lift»(g, f.source) ∘ f.map"),
					a.TermAs[Fun[A, A]]("«lift»(g', f'.source) ∘ f'.map"))))
		values := a.Have(
			"the family takes one value under the two lifts",
			"«lift»(g, f.source, σ(f)) = «lift»(g', f'.source, σ(f'))",
			By(
				covering,
				compatible,
				member,
				memberPrime,
				lifts,
				same,
				At(Read(functionsAgreeAlongLifts, curveFact), U, S, σ, f, fPrime, ι, ιPrime)))
		a.Show(
			"the functions of the members lie in the function fields of their sources",
			By(
				values,
				sections.At(f),
				sections.At(fPrime),
				member,
				memberPrime,
				curve_etale_objects.EtaleCategoryOperations,
				functions.NormalizeOnIn))
	}),
})}
