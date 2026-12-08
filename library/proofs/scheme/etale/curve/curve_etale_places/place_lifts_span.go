// place_lifts_span.go — two lifts of a place have a pointed common
// refinement: the object their images generate, with the inclusion of
// its function field as lift.

package curve_etale_places

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_element"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/category/site/site_points"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/curve/curve_etale_objects"
	"github.com/euc-ai/xugo/library/proofs/scheme/smooth_curve"
	"github.com/euc-ai/xugo/library/registry"
)

// PlaceLiftsSpan — Two lifts of a place have a pointed common refinement: the object their images generate, with the inclusion of its function field as lift.
var PlaceLiftsSpan = placeLiftsSpanThm{family.Add(registry.ProofEntry{
	Name: "PlaceLiftsSpan",
	Key:  "prop_32588d863080fb58",
	Build: family.Theorem(Statement{
		Binders: "∀X:geometric_curve_on(A). " +
			"∀O:set(A). " +
			"∀U W:prod(set(A), prod(set(A), set(A))). " +
			"∀x y:(A → A).",
		Hypotheses: []string{
			"O ∈ «places»",
			"U ∈ «etaleSite».objects ∧ " +
				"W ∈ «etaleSite».objects ∧ " +
				"x ∈ «placeLifts»(O, U) ∧ " +
				"y ∈ «placeLifts»(O, W)",
		},
		Conclusion: "∃g h:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A). ∃z:(A → A). " +
			"    site_point_span(«etaleSite», «placeLifts»(O), «liftImage»(O), U, x, W, y, g, h, z)",
		Abbrev: Abbrev{
			// The two objects and the two lifts as families indexed by 0 and 1.
			{Name: "pairObjects", Text: "λj:num. COND(j = 0, U, W)"},
			{Name: "pairLifts", Text: "λj:num. COND(j = 0, x, y)"},
			// The object the images of the two generate, chart by chart, and the inclusion of its function field.
			{Name: "span", Text: "(generated_subring(field_ring(«separableField»), " +
				"        «geometricChart0», " +
				"        ⋃{image(«pairLifts»(j), fst(«pairObjects»(j))):set(A) | j:num | j ≤ 1}), " +
				"    generated_subring(field_ring(«separableField»), " +
				"        «geometricChart1», " +
				"        ⋃{image(«pairLifts»(j), fst(snd(«pairObjects»(j)))):set(A) | j:num | j ≤ 1}), " +
				"    generated_subring(field_ring(«separableField»), " +
				"        «geometricOverlap», " +
				"        ⋃{image(«pairLifts»(j), snd(snd(«pairObjects»(j)))):set(A) | j:num | j ≤ 1}))"},
			{Name: "spanInclusion", Text: "normalize_on(etale_chart_field(«separableField», «span»), " +
				"    «separableField».zero, " +
				"    λa:A. a)"},
		},
	}, func(
		a *Argument,
		curveFact Fact,
		O *Expr[Set[A]],
		isPlace Fact,
		U, W *Expr[etaleChart],
		x, y *Arrow[A, A],
		lifts Fact,
	) {
		curveX := smooth_curve.ReadGeometricCurve(a, curveFact)
		t := curveX.Coordinate
		F := a.TermAs[FieldOps[A]]("«separableField»")
		chart0 := a.TermAs[Set[A]]("«geometricChart0»")
		chart1 := a.TermAs[Set[A]]("«geometricChart1»")
		span := a.TermAs[etaleChart]("«span»")
		toU := a.TermAs[etaleArrow]("mk_morphism(«span», U, x)")
		toW := a.TermAs[etaleArrow]("mk_morphism(«span», W, y)")
		given := a.Conjuncts(
			lifts,
			"U is an object",
			"W is an object",
			"x is a lift of O to U",
			"y is a lift of O to W")
		ambient := a.Have(
			"the ambient field is a field",
			"field_on(«separableField»)",
			By(curve_etale_objects.SeparableFieldOn.Read(curveFact)))
		generic := a.Have(
			"both are lifts of the generic point",
			"x ∈ «placeLifts»(«separableField».carrier, U) ∧ y ∈ «placeLifts»(«separableField».carrier, W)",
			By(
				given[0],
				given[1],
				given[2],
				given[3],
				curve_etale_objects.PlaceLiftGeneric.Read(ambient).At(t, chart0, chart1, O, U, x),
				curve_etale_objects.PlaceLiftGeneric.Read(ambient).At(t, chart0, chart1, O, W, y)))
		either := a.Have(
			"each member of the family of two is U with x or W with y",
			"∀j:num. «pairObjects»(j) = U ∧ «pairLifts»(j) = x ∨ «pairObjects»(j) = W ∧ «pairLifts»(j) = y",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("j")
				b.Cases(b.Term("j = 0"))
				b.When(
					"the member at 0",
					func(c *Argument, zero Fact) {
						c.Show(
							"is U with x",
							By(zero))
					})
				b.Otherwise(
					"the member at any other index",
					func(c *Argument, other Fact) {
						c.Show(
							"is W with y",
							By(other))
					})
			}))
		members := a.Have(
			"so each is an object with a lift of the generic point",
			Statement{
				Binders:    "∀j:num.",
				Hypotheses: []string{"j ≤ 1"},
				Conclusion: "«pairObjects»(j) ∈ «etaleSite».objects ∧ " +
					"«pairLifts»(j) ∈ «placeLifts»(«separableField».carrier, «pairObjects»(j))",
			},
			By(either, given[0], given[1], generic))
		composite := a.Conjuncts(
			GroupPremises(members, CompositeChart.Read(curveFact).At(
				a.TermAs[Nat]("1"),
				a.TermAs[Fun[Nat, etaleChart]]("«pairObjects»"),
				a.TermAs[Fun2[Nat, A, A]]("«pairLifts»"))),
			"the rings the images generate form an object",
			"each lift gives a morphism from it to its object")
		arrows := a.Have(
			"the two lifts give morphisms from it to U and to W",
			"mk_morphism(«span», U, x) ∈ «etaleSite».morphisms ∧ "+
				"mk_morphism(«span», W, y) ∈ «etaleSite».morphisms",
			By(DenotedAs("C", span), composite[1].At(a.TermAs[Nat]("0")), composite[1].At(a.TermAs[Nat]("1"))))
		centreX := a.Conjuncts(
			GroupPremises(isPlace, given[0], given[2], PlaceLiftCentre.Read(curveFact).At(O, U, x)),
			"O holds t or its inverse",
			"when O holds t, x carries the first chart ring of U and the base's first chart into O",
			"when O holds the inverse of t, x carries the second "+
				"chart ring of U and the base's second chart into O")
		centreY := a.Conjuncts(
			GroupPremises(isPlace, given[1], given[3], PlaceLiftCentre.Read(curveFact).At(O, W, y)),
			"O holds t or its inverse",
			"when O holds t, y carries the first chart ring of W into O",
			"when O holds the inverse of t, y carries the second chart ring of W into O")
		subringO := a.Have(
			"a place is a subring of the ambient field",
			"subring(field_ring(«separableField»), O)",
			By(isPlace, curve_etale_objects.EtalePlaceDef))
		held := a.Have(
			"O holds one of the chart rings of the composite",
			"fst(«span») ⊆ O ∨ fst(snd(«span»)) ⊆ O",
			centreX[0].SplitDisj(
				LeftHolds(
					"O holds t, and with it the first chart rings of both images",
					Given(func(b *Argument, tHeld Fact) {
						images := b.Have(
							"the two lifts carry the first chart rings of the family into O",
							"∀j:num. image(«pairLifts»(j), fst(«pairObjects»(j))) ⊆ O",
							By(either, tHeld, centreX[1], centreY[1]))
						generators := b.Have(
							"so the base's first chart and those images lie in O",
							"«geometricChart0» ∪ ⋃{image(«pairLifts»(j), fst(«pairObjects»(j))):set(A) | j:num | j ≤ 1} ⊆ O",
							BySets(images, tHeld, centreX[1]))
						b.Show(
							"and so does the ring they generate, the first chart ring of the composite",
							Left(),
							Simp(Fwd(pairs.Fst), Fwd(algebraic_element.GeneratedSubringDef)),
							BySets(subringO, generators))
					})),
				RightHolds(
					"O holds the inverse of t, and with it the second chart rings of both images",
					Given(func(b *Argument, inverseHeld Fact) {
						images := b.Have(
							"the two lifts carry the second chart rings of the family into O",
							"∀j:num. image(«pairLifts»(j), fst(snd(«pairObjects»(j)))) ⊆ O",
							By(either, inverseHeld, centreX[2], centreY[2]))
						generators := b.Have(
							"so the base's second chart and those images lie in O",
							"«geometricChart1» ∪ "+
								"⋃{image(«pairLifts»(j), fst(snd(«pairObjects»(j)))):set(A) | j:num | j ≤ 1} ⊆ "+
								"O",
							BySets(images, inverseHeld, centreX[2]))
						b.Show(
							"and so does the ring they generate, the second chart ring of the composite",
							Right(),
							Simp(Fwd(pairs.Fst), Fwd(pairs.Snd), Fwd(algebraic_element.GeneratedSubringDef)),
							BySets(subringO, generators))
					}))))
		lift := a.Have(
			"the inclusion of the function field of the composite is a lift of O to it",
			"«spanInclusion» ∈ «placeLifts»(O, «span»)",
			By(composite[0], held, PlaceInclusionLift.Read(curveFact).At(span, O)))
		unit := a.Have(
			"the inclusion after either lift is the lift",
			"«spanInclusion» ∘ x = x ∧ «spanInclusion» ∘ y = y",
			By(
				DenotedAs("C", span),
				arrows,
				curve_etale_objects.EtaleSiteRightUnit.At(F, t, chart0, chart1, toU),
				curve_etale_objects.EtaleSiteRightUnit.At(F, t, chart0, chart1, toW)))
		a.Take(toU)
		a.Take(toW)
		a.Take(a.TermAs[Fun[A, A]]("«spanInclusion»"))
		a.Show(
			"the two morphisms out of the composite carry its lift to x and to y",
			Simp(Fwd(site_points.SitePointSpanDef)),
			By(DenotedAs("C", span), arrows, lift, unit, curve_etale_objects.EtaleCategoryOperations))
	}),
	Reading: "The span is the one site_point_span names: two morphisms out of one object " +
		"and a lift to it that they carry to the two given lifts. O is asked to be a place " +
		"because the argument reads that it is a subring; the valuation property is not used.",
})}
