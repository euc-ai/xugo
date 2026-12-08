// The generated tuples of the étale site of the geometric curve.
//
// A tuple c of degree p over a family S lives over an object W(c), and the
// images of the chart rings of the targets of its legs generate, with the
// charts of the base, a triple of subrings of the rings of W(c): the core of
// c. A tuple is generated when the object it lives over is its own core.
// Every tuple factors into a generated one, a factor into a generated tuple
// is unique, and two generated tuples one tuple factors into are linked by a
// factor; the generated tuples of one degree over a finite family are
// finitely many. cech_complex's criterion then picks one generated tuple from
// each class: a finite decomposition.

package curve_etale_site

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_element"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/category/category"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/curve/curve_etale_objects"
	"github.com/euc-ai/xugo/library/proofs/scheme/smooth_curve"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/registry"
)

type etaleOverlap = Prod[Nat, Fun[Nat, Prod[etaleArrow, etaleArrow]]]

// etaleOverlapCore — Every tuple of common refinements factors into a generated tuple: its legs, read as morphisms from the object their images generate.
var etaleOverlapCore = etaleOverlapCoreThm{family.Add(registry.ProofEntry{
	Name: "etaleOverlapCore",
	Key:  "prop_888d30b1f77839dc",

	Build: family.Theorem(Statement{
		Binders: "∀X:geometric_curve_on(A). " +
			"∀S:set(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A)). " +
			"∀p:num. " +
			"∀c:prod(num, " +
			"        num → " +
			"        prod(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A), " +
			"            morphism_triple(prod(set(A), prod(set(A), set(A))), A → A))).",
		Hypotheses: []string{
			"c ∈ overlap_tuples(«etaleSite», S, p)",
		},
		Conclusion: "∃d:prod(num, " +
			"        num → " +
			"        prod(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A), " +
			"            morphism_triple(prod(set(A), prod(set(A), set(A))), A → A))). " +
			"∃h:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A). " +
			"    d ∈ overlap_tuples(«etaleSite», S, p) ∧ «W»(d) = «core»(d, p) ∧ «factor»(c, d, h)",
	}, func(
		a *Argument,
		x Fact,
		S *Expr[Set[etaleArrow]],
		p *Expr[Nat],
		c *Expr[etaleOverlap],
		tuple Fact,
	) {
		curveX := smooth_curve.ReadGeometricCurve(a, x)
		M := curveX.Ambient
		d, core := a.UnpackAs[etaleOverlap](
			GroupPremises(tuple, etaleOverlapCoreTuple.Read(x).At(S, p, c)),
			"d")
		parts := a.Conjuncts(
			core,
			"d is a tuple of common refinements",
			"it lives over the core of c",
			"its own core is the core of c",
			"its legs are those of c read from the core")
		a.Take(d)
		a.Take(a.TermAs[etaleArrow]("«inclusion»(«W»(c), «core»(c, p))"))
		a.Show(
			"d lives over its own core, and c is its pullback along the inclusion of the core's function field",
			By(M, tuple, parts[0], parts[1], parts[2], parts[3], etaleOverlapCorePull.Read(x).At(S, p, c, d)))
	}),
	Reading: "The members of S are not asked to be morphisms: the targets of the " +
		"legs of a tuple are objects because the legs are morphisms. The core is spelled " +
		"from the legs alone, the triple of CompositeChart at their targets and maps.",
})}

// etaleOverlapFactorUnique — A tuple factors into a generated tuple by at most one morphism: two factors have one source and one target, and their maps agree on the images of the legs, which with the base's charts generate the function field of the generated tuple's object; two embeddings that agree on generators agree.
var etaleOverlapFactorUnique = etaleOverlapFactorUniqueThm{family.Add(registry.ProofEntry{
	Name: "etaleOverlapFactorUnique",
	Key:  "prop_38faa1f085e26bd",

	Build: family.Theorem(Statement{
		Binders: "∀X:geometric_curve_on(A). " +
			"∀S:set(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A)). " +
			"∀p:num. " +
			"∀c d:prod(num, " +
			"        num → " +
			"        prod(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A), " +
			"            morphism_triple(prod(set(A), prod(set(A), set(A))), A → A))). " +
			"∀h l:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A).",
		Hypotheses: []string{
			"c ∈ overlap_tuples(«etaleSite», S, p)",
			"d ∈ overlap_tuples(«etaleSite», S, p)",
			"«W»(d) = «core»(d, p)",
			"«factor»(c, d, h)",
			"«factor»(c, d, l)",
		},
		Conclusion: "h = l",
	}, func(
		a *Argument,
		x Fact,
		S *Expr[Set[etaleArrow]],
		p *Expr[Nat],
		c, d *Expr[etaleOverlap],
		h, l *Expr[etaleArrow],
		cTuple, dTuple, generated, hFactor, lFactor Fact,
	) {
		curveX := smooth_curve.ReadGeometricCurve(a, x)
		M, t := curveX.Ambient, curveX.Coordinate
		site := a.TermAs[FieldOps[A]]("«separableField»")
		ringSite := a.TermAs[RingOps[A]]("field_ring(«separableField»)")
		chart0 := a.TermAs[Set[A]]("«geometricChart0»")
		chart1 := a.TermAs[Set[A]]("«geometricChart1»")
		over := a.TermAs[etaleChart]("«W»(d)")
		fieldOver := a.TermAs[Set[A]]("etale_chart_field(«separableField», «W»(d))")
		hMap := a.TermAs[Fun[A, A]]("h.map")
		lMap := a.TermAs[Fun[A, A]]("l.map")
		siteField := a.Have(
			"the ambient field of the site is a field",
			"field_on(«separableField»)",
			By(M, curve_etale_objects.SeparableFieldOn.Read(x)))
		hParts := a.Conjuncts(
			hFactor,
			"h is a morphism",
			"it starts at the object c lives over",
			"it ends at the object d lives over",
			"c is the pullback of d along h")
		lParts := a.Conjuncts(
			lFactor,
			"l is a morphism",
			"it starts at the object c lives over",
			"it ends at the object d lives over",
			"c is the pullback of d along l")
		ends := a.Conjuncts(
			a.Have(
				"h and l run between the same objects, and their maps "+
					"are lifts of the generic point to the object d lives over",
				"h.source = l.source ∧ "+
					"h.target = l.target ∧ "+
					"h.map ∈ «placeLifts»(«separableField».carrier, «W»(d)) ∧ "+
					"l.map ∈ «placeLifts»(«separableField».carrier, «W»(d))",
				By(
					siteField,
					hParts[0],
					hParts[1],
					hParts[2],
					lParts[0],
					lParts[1],
					lParts[2],
					curve_etale_objects.EtaleCategoryOperations.At(site, t, chart0, chart1, h, h, over),
					curve_etale_objects.EtaleCategoryOperations.At(site, t, chart0, chart1, l, l, over),
					curve_etale_objects.EtaleArrowLift.At(site, t, chart0, chart1, h),
					curve_etale_objects.EtaleArrowLift.At(site, t, chart0, chart1, l))),
			"h and l start at one object",
			"and end at one object",
			"the map of h is a lift to the object d lives over",
			"so is the map of l")
		hLift := a.Conjuncts(
			a.Unfolded(ends[2], curve_etale_objects.EtalePlaceLiftsDef),
			"the map of h is zero off the function field of the object d lives over",
			"it is a ring homomorphism into the ambient field",
			"it fixes the base's charts",
			"it carries a chart ring into the ambient field")
		lLift := a.Conjuncts(
			a.Unfolded(ends[3], curve_etale_objects.EtalePlaceLiftsDef),
			"the map of l is zero off the function field of the object d lives over",
			"it is a ring homomorphism into the ambient field",
			"it fixes the base's charts",
			"it carries a chart ring into the ambient field")
		legsAgree := a.Have(
			"after each leg map of d, the maps of h and l give the leg map of c",
			"∀j:num. ∀x:A. j ≤ p ⇒ h.map(«leg»(d, j).map(x)) = l.map(«leg»(d, j).map(x))",
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				b.FixAs[A]("x")
				bound := b.Assume()
				b.Show(
					"both are the leg map of c at x",
					By(
						cTuple,
						dTuple,
						hParts[3],
						lParts[3],
						bound,
						curve_etale_objects.EtaleOverlapPullLegs.At(site, t, chart0, chart1, S, p, c, d, h, j),
						curve_etale_objects.EtaleOverlapPullLegs.At(site, t, chart0, chart1, S, p, c, d, l, j),
						functions.ComposeApply))
			}))
		G, generators := a.LetAs[Set[A]](
			"G", "⋃{image(«leg»(d, j).map, fst(«leg»(d, j).target)):set(A) | j:num | j ≤ p}")
		onGenerators := a.Have(
			"so the maps of h and l agree on the images G of the "+
				"first chart rings of the targets of the legs of d",
			"∀v:A. v ∈ G ⇒ h.map(v) = l.map(v)",
			BySets(generators, legsAgree))
		legImages := a.Have(
			"the legs of d carry those chart rings into the first chart ring of the object d lives over",
			"G ⊆ fst(«W»(d))",
			BySets(
				generators,
				a.Have(
					"each leg of d is a morphism from the object d lives over",
					"∀j:num. j ≤ p ⇒ image(«leg»(d, j).map, fst(«leg»(d, j).target)) ⊆ fst(«W»(d))",
					Derive(func(b *Argument) {
						j := b.FixAs[Nat]("j")
						bound := b.Assume()
						b.Show(
							"the map of a morphism carries the first chart ring of its target into that of its source",
							By(
								siteField,
								dTuple,
								bound,
								curve_etale_objects.EtaleOverlapLegs.At(site, t, chart0, chart1, S, p, d, j),
								curve_etale_objects.EtaleSiteArrowIff.At(
									site, t, chart0, chart1, b.TermAs[etaleArrow]("«leg»(d, j)")),
								curve_etale_objects.EtaleChartEmbeddingDef))
					}))))
		object := a.Have(
			"d lives over an object, whose first chart ring holds the "+
				"base's first chart, inside its function field, a subfield",
			"«W»(d) ∈ «etaleSite».objects ∧ "+
				"«geometricChart0» ⊆ fst(«W»(d)) ∧ "+
				"fst(«W»(d)) ⊆ etale_chart_field(«separableField», «W»(d)) ∧ "+
				"subfield(«separableField», etale_chart_field(«separableField», «W»(d)))",
			BySets(
				M,
				hParts[0],
				hParts[2],
				curve_etale_objects.EtaleCategoryMorphismIff.At(site, t, chart0, chart1, h),
				curve_etale_objects.EtaleCategoryOperations.At(site, t, chart0, chart1, h, h, over),
				curve_etale_objects.PlaceChartRings.Read(x).At(over)))
		inField := a.Have(
			"the base's first chart and G lie in the function field "+
				"of the object d lives over, inside the ambient field",
			"«geometricChart0» ⊆ etale_chart_field(«separableField», «W»(d)) ∧ "+
				"G ⊆ etale_chart_field(«separableField», «W»(d)) ∧ "+
				"«geometricChart0» ⊆ «separableField».carrier ∧ "+
				"G ⊆ «separableField».carrier",
			BySets(object, legImages, field.SubfieldSubset.At(site, fieldOver)))
		E, adjoin := a.LetAs[Set[A]]("E", "field_adjoin(«separableField», «geometricChart0», G)")
		adjoined := a.Have(
			"E, the field the base's first chart and G generate, is a subfield holding both",
			"subfield(«separableField», E) ∧ «geometricChart0» ∪ G ⊆ E",
			BySets(siteField, adjoin, inField, algebraic_element.AdjoinSubfield.At(site, chart0, G)))
		firstInE := a.Have(
			"the first chart ring of the object d lives over, "+
				"generated by the base's first chart and G, lies in E",
			"fst(«W»(d)) ⊆ E",
			generated.Rw(),
			Simp(Fwd(pairs.Fst)),
			By(
				siteField,
				adjoined,
				field.SubfieldSubring.At(site, E),
				algebraic_element.GeneratedSubringLeast.At(ringSite, chart0, G, E)))
		fieldInE := a.Have(
			"so does its function field",
			"etale_chart_field(«separableField», «W»(d)) ⊆ E",
			By(M, object, adjoined, firstInE, curve_etale_objects.EtaleChartFieldLeast.Read(x).At(over, E)))
		onChart := a.Have(
			"the maps of h and l agree on the base's first chart, which both fix",
			"∀u:A. u ∈ «geometricChart0» ⇒ h.map(u) = l.map(u)",
			BySets(hLift[2], lLift[2]))
		agree := a.Have(
			"so they agree on the function field of the object d lives over, which E holds",
			"∀z:A. z ∈ etale_chart_field(«separableField», «W»(d)) ⇒ h.map(z) = l.map(z)",
			Derive(func(b *Argument) {
				z := b.FixAs[A]("z")
				member := b.Assume()
				inE := b.Have(
					"z lies in the field the base's first chart and G generate",
					"z ∈ field_adjoin(«separableField», «geometricChart0», G)",
					BySets(member, fieldInE, adjoin))
				b.Show(
					"two embeddings that agree on the generators of a field agree on it",
					By(
						siteField,
						member,
						inE,
						object,
						inField,
						hLift[1],
						lLift[1],
						onChart,
						onGenerators,
						algebraic_element.SubfieldMapsAgreeOnAdjoin.At(site, site, fieldOver, chart0, G, hMap, lMap, z)))
			}))
		same := a.Have(
			"both zero off that function field, the two maps are one",
			"h.map = l.map",
			By(
				agree,
				hLift[0],
				lLift[0],
				functions.NormalizeOnEqIff.At(fieldOver, a.TermAs[A]("«separableField».zero"), hMap, lMap)))
		a.Show(
			"two morphisms with the same ends and the same map are one",
			By(ends[0], ends[1], same, At(category.MorphismTripleData.Ext, h, l)))
	}),
	Reading: "Only d is asked to be generated. The statement is the uniqueness " +
		"half of the decomposition criterion of cech_complex at the generated tuples.",
})}

// etaleOverlapFactorsLinked — A tuple that factors into a tuple d and into a generated tuple e links them by a factor: the factor l into e passes through the factor h into d by a morphism n, and d is the pullback of e along n, each of its legs and the leg of e after n agreeing after h.
var etaleOverlapFactorsLinked = etaleOverlapFactorsLinkedThm{family.Add(registry.ProofEntry{
	Name: "etaleOverlapFactorsLinked",
	Key:  "prop_1937c03c6dfa7e6a",
	Build: family.Theorem(Statement{
		Binders: "∀X:geometric_curve_on(A). " +
			"∀S:set(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A)). " +
			"∀p:num. " +
			"∀c d e:prod(num, " +
			"        num → " +
			"        prod(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A), " +
			"            morphism_triple(prod(set(A), prod(set(A), set(A))), A → A))). " +
			"∀h l:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A).",
		Hypotheses: []string{
			"c ∈ overlap_tuples(«etaleSite», S, p)",
			"d ∈ overlap_tuples(«etaleSite», S, p)",
			"e ∈ overlap_tuples(«etaleSite», S, p)",
			"«W»(e) = «core»(e, p)",
			"«factor»(c, d, h)",
			"«factor»(c, e, l)",
		},
		Conclusion: "∃n:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A). «factor»(d, e, n)",
	}, func(
		a *Argument,
		x Fact,
		S *Expr[Set[etaleArrow]],
		p *Expr[Nat],
		c, d, e *Expr[etaleOverlap],
		h, l *Expr[etaleArrow],
		cTuple, dTuple, eTuple, eGenerated, hFactor, lFactor Fact,
	) {
		curveX := smooth_curve.ReadGeometricCurve(a, x)
		M := curveX.Ambient
		n, through := a.UnpackAs[etaleArrow](
			GroupPremises(
				cTuple,
				dTuple,
				eTuple,
				eGenerated,
				hFactor,
				lFactor,
				etaleOverlapFactorThrough.Read(x).At(S, p, c, d, e, h, l)),
			"n")
		links := a.Conjuncts(
			through,
			"n is a morphism of the site",
			"from the object d lives over",
			"to the object e lives over",
			"and l is h followed by n")
		a.Take(n)
		a.Show(
			"n is a factor of d into e: d is the pullback of e along n",
			By(
				links[0],
				links[1],
				links[2],
				etaleOverlapPullThrough.Read(x).At(S, p, c, d, e, h, l, n),
				M,
				cTuple,
				dTuple,
				eTuple,
				hFactor,
				lFactor,
				links[3]))
	}),
	Reading: "Only e need be generated. When d is generated too, the factor found " +
		"is an isomorphism, its inverse being the factor found with the two tuples " +
		"exchanged; the statement is the linking clause of the criterion of cech_complex.",
})}

// etaleOverlapGeneratedFinite — The generated tuples of one degree over a finite family are finitely many: a generated tuple is determined by its members and the maps of its legs, and so by a map from the indices up to p to the pairs of a member of the family, whose source is an object, and a lift of the generic point to that source, of which an object has finitely many.
var etaleOverlapGeneratedFinite = etaleOverlapGeneratedFiniteThm{family.Add(registry.ProofEntry{
	Name: "etaleOverlapGeneratedFinite",
	Key:  "prop_58aa3c7dcb96ba1c",
	Build: family.Theorem(Statement{
		Binders: "∀X:geometric_curve_on(A). " +
			"∀S:set(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A)). " +
			"∀p:num.",
		Hypotheses: []string{
			"finite(S)",
		},
		Conclusion: "finite({c:prod(num, " +
			"            num → " +
			"            prod(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A), " +
			"                morphism_triple(prod(set(A), prod(set(A), set(A))), A → A))) | " +
			"        c ∈ overlap_tuples(«etaleSite», S, p) ∧ «W»(c) = «core»(c, p)})",
	}, func(
		a *Argument,
		x Fact,
		S *Expr[Set[etaleArrow]],
		p *Expr[Nat],
		finiteS Fact,
	) {
		curveX := smooth_curve.ReadGeometricCurve(a, x)
		M, t := curveX.Ambient, curveX.Coordinate
		site := a.TermAs[FieldOps[A]]("«separableField»")
		chart0 := a.TermAs[Set[A]]("«geometricChart0»")
		chart1 := a.TermAs[Set[A]]("«geometricChart1»")
		siteField := a.Have(
			"the ambient field of the site is a field",
			"field_on(«separableField»)",
			By(M, curve_etale_objects.SeparableFieldOn.Read(x)))
		D, generatedDef := a.LetAs[Set[etaleOverlap]](
			"D",
			"{c:prod(num, "+
				"        num → "+
				"        prod(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A), "+
				"            morphism_triple(prod(set(A), prod(set(A), set(A))), A → A))) | "+
				"    c ∈ overlap_tuples(«etaleSite», S, p) ∧ «W»(c) = «core»(c, p)}")
		T, membersDef := a.LetAs[Set[etaleArrow]](
			"T",
			"{f:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A) | "+
				"    f ∈ S ∧ f.source ∈ «etaleSite».objects}")
		finiteT := a.Have(
			"the members T of S whose source is an object are finitely many",
			"finite(T)",
			membersDef.Rw(),
			By(
				finiteS,
				finite_set.FiniteRestrict.At(S, a.TermAs[Set[etaleArrow]](
					"λf:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A). f.source ∈ «etaleSite».objects"))))
		P, pairsDef := a.LetAs[Set[Prod[etaleArrow, Fun[A, A]]]](
			"P",
			"{(f, σ) | "+
				"    f:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A), "+
				"    σ:A → A | "+
				"    f ∈ T ∧ σ ∈ «placeLifts»(«separableField».carrier, f.source)}")
		finiteP := a.Have(
			"the pairs P of a member in T and a lift to its source are finitely many",
			"finite(P)",
			pairsDef.Rw(),
			By(
				finiteT,
				a.Have(
					"a member in T has finitely many lifts to its source, an object",
					Statement{
						Binders:    "∀f:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A).",
						Hypotheses: []string{"f ∈ T"},
						Conclusion: "finite(«placeLifts»(«separableField».carrier, f.source))",
					},
					Derive(func(b *Argument) {
						b.FixAs[etaleArrow]("f")
						object := b.Have(
							"its source is an object",
							"f.source ∈ «etaleSite».objects",
							BySets(b.Assume(), membersDef))
						b.Show(
							"an object has finitely many lifts",
							By(M, object, etaleLiftsFinite.Read(x).At(b.TermAs[etaleChart]("f.source"))))
					})),
				finite_set.FiniteProductDependent.At(a.TermAs[Fun[etaleArrow, Fun[Fun[A, A], Prod[etaleArrow, Fun[A, A]]]]](
					"λf:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A). λσ:A → A. "+
						"    (f, σ)"), T, a.TermAs[Fun[etaleArrow, Set[Fun[A, A]]]](
					"λf:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A). "+
						"    «placeLifts»(«separableField».carrier, f.source)"))))
		J, indicesDef := a.LetAs[Set[Nat]]("J", "{j:num | j ≤ p}")
		F, valuesDef := a.LetAs[Set[Fun[Nat, Prod[etaleArrow, Fun[A, A]]]]](
			"F",
			"{φ:num → prod(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A), A → A) | "+
				"    (∀j:num. j ∈ J ⇒ φ(j) ∈ P) ∧ (∀j:num. j ∉ J ⇒ φ(j) = junk)}")
		finiteF := a.Have(
			"the maps F from J to P, junk off J, are finitely many",
			"finite(F)",
			By(
				valuesDef,
				finiteP,
				a.Have(
					"the indices J up to p are finitely many",
					"finite(J)",
					By(indicesDef, num_segment.FiniteBelow.At(p))),
				cardinality.FiniteFunspace.At(J, P, a.TermAs[Prod[etaleArrow, Fun[A, A]]]("junk"))))
		Φ, readDef := a.LetAs[Fun[etaleOverlap, Fun[Nat, Prod[etaleArrow, Fun[A, A]]]]](
			"Φ",
			"λc:prod(num, "+
				"        num → "+
				"        prod(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A), "+
				"            morphism_triple(prod(set(A), prod(set(A), set(A))), A → A))). "+
				"λj:num. "+
				"    COND(j ≤ p, (fst(snd(c, j)), «leg»(c, j).map), junk)")
		entries := a.Have(
			"up to p, the member of an entry of a tuple lies in "+
				"T, and the map of its leg is a lift to its source",
			Statement{
				Binders: "∀c:prod(num, " +
					"        num → " +
					"        prod(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A), " +
					"            morphism_triple(prod(set(A), prod(set(A), set(A))), A → A))). " +
					"∀j:num.",
				Hypotheses: []string{"c ∈ overlap_tuples(«etaleSite», S, p)", "j ≤ p"},
				Conclusion: "(fst(snd(c, j)), «leg»(c, j).map) ∈ P",
			},
			Derive(func(b *Argument) {
				c := b.FixAs[etaleOverlap]("c")
				j := b.FixAs[Nat]("j")
				given := b.Conjuncts(
					b.Assume(),
					"c is a tuple",
					"j is at most p")
				leg := b.TermAs[etaleArrow]("«leg»(c, j)")
				entry := b.Have(
					"the leg is a morphism into the source of the member, "+
						"which is so an object, and its map is a lift to it",
					"fst(snd(c, j)) ∈ S ∧ "+
						"fst(snd(c, j)).source ∈ «etaleSite».objects ∧ "+
						"«leg»(c, j).map ∈ «placeLifts»(«separableField».carrier, fst(snd(c, j)).source)",
					By(
						siteField,
						given[0],
						given[1],
						curve_etale_objects.EtaleOverlapLegs.At(site, t, chart0, chart1, S, p, c, j),
						curve_etale_objects.EtaleCategoryMorphismIff.At(site, t, chart0, chart1, leg),
						curve_etale_objects.EtaleArrowLift.At(site, t, chart0, chart1, leg)))
				b.Show(
					"so the pair lies in P",
					BySets(entry, pairsDef, membersDef))
			}))
		into := a.Have(
			"each generated tuple is read as a map in F",
			"D ⊆ preimage_on(D, Φ, F)",
			BySets(a.Have(
				"the reading of a generated tuple is a pair in P up to p, and junk past p",
				Statement{
					Binders: "∀c:prod(num, " +
						"        num → " +
						"        prod(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A), " +
						"            morphism_triple(prod(set(A), prod(set(A), set(A))), A → A))).",
					Hypotheses: []string{"c ∈ D"},
					Conclusion: "Φ(c) ∈ F",
				},
				Derive(func(b *Argument) {
					b.FixAs[etaleOverlap]("c")
					tuple := b.Have(
						"c is a tuple",
						"c ∈ overlap_tuples(«etaleSite», S, p)",
						BySets(b.Assume(), generatedDef))
					b.Show(
						"up to p by the pairs of its entries",
						readDef.Rw(),
						valuesDef.Rw(),
						BySets(indicesDef, tuple, entries))
				}))))
		determined := a.Have(
			"two generated tuples with one reading are one",
			Statement{
				Binders: "∀c d:prod(num, " +
					"        num → " +
					"        prod(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A), " +
					"            morphism_triple(prod(set(A), prod(set(A), set(A))), A → A))).",
				Hypotheses: []string{"c ∈ D", "d ∈ D", "Φ(c) = Φ(d)"},
				Conclusion: "c = d",
			},
			Derive(func(b *Argument) {
				c := b.FixAs[etaleOverlap]("c")
				d := b.FixAs[etaleOverlap]("d")
				given := b.Conjuncts(
					b.Assume(),
					"c is generated",
					"so is d",
					"they have one reading")
				generated := b.Have(
					"c and d are generated tuples",
					"c ∈ overlap_tuples(«etaleSite», S, p) ∧ "+
						"«W»(c) = «core»(c, p) ∧ "+
						"d ∈ overlap_tuples(«etaleSite», S, p) ∧ "+
						"«W»(d) = «core»(d, p)",
					BySets(given[0], given[1], generatedDef))
				reading := b.Simplified(given[2], Fwd(readDef))
				agree := b.Have(
					"their members and leg maps agree up to p",
					"∀j:num. j ≤ p ⇒ fst(snd(c, j)) = fst(snd(d, j)) ∧ «leg»(c, j).map = «leg»(d, j).map",
					Derive(func(r *Argument) {
						r.FixAs[Nat]("j")
						bound := r.Assume()
						atJ := r.Have(
							"at j the two readings are the pairs of member and leg map",
							"COND(j ≤ p, (fst(snd(c, j)), «leg»(c, j).map), junk) = "+
								"COND(j ≤ p, (fst(snd(d, j)), «leg»(d, j).map), junk)",
							By(Normalized, reading))
						r.Show(
							"equal pairs have equal components",
							By(bound, atJ, pairs.Fst, pairs.Snd))
					}))
				b.Show(
					"a generated tuple is determined by its members and leg maps",
					By(M, generated, agree, etaleOverlapGeneratedDetermined.Read(x).At(S, p, c, d)))
			}))
		a.Show(
			"so the reading is one-to-one on the generated tuples, which it sends into the finite F",
			By(
				generatedDef,
				into,
				finiteF,
				a.Have(
					"the reading is one-to-one on D",
					"injective_on(D, Φ)",
					Simp(Fwd(functions.InjectiveOnDef)),
					By(determined)),
				finite_set.FiniteImageInjGeneral.At(Φ, D, F),
				finite_set.FiniteSubset.At(D, a.TermAs[Set[etaleOverlap]]("preimage_on(D, Φ, F)"))))
	}),
	Reading: "The count is the sum over the (p + 1)-tuples of members of the products of the " +
		"numbers of embeddings, and no bound is stated. The members are not asked to be " +
		"morphisms: a member that is the member of an entry of a tuple has an object as its source.",
})}
