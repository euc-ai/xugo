// places_conservative.go — the valuation rings of the ambient field that
// hold a chart of the geometric curve are points of its étale site and
// form a conservative family: their lifts are a filtering copresheaf that
// covering families reach, and a family of morphisms that reaches every
// lift of every place is refined by a covering family.

package curve_etale_site

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/category/category"
	"github.com/euc-ai/xugo/library/proofs/category/site/site_points"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/curve/curve_etale_objects"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/curve/curve_etale_places"
	"github.com/euc-ai/xugo/library/proofs/scheme/smooth_curve"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/registry"
)

// PlaceOverClosedPoint — Every closed point of an object is the centre of a place: a place to which the inclusion of the function field lifts, such that every lift of it along a morphism into the object has a closed point over the given one. P lies on a chart, where its ideal is maximal; that chart and its ideal give a valuation ring of the ambient field centred at P (PointValuationRing), on the first chart or, with the charts and t and its inverse exchanged, on the second; it holds a chart ring of U and so one of the base's charts, a place, with the inclusion as a lift (PlaceInclusionLift); and the centre of a lift along a morphism is a closed point of the source over P (LiftCentrePoint).
var PlaceOverClosedPoint = placeOverClosedPointThm{family.Add(registry.ProofEntry{
	Name: "PlaceOverClosedPoint",
	Key:  "prop_7df1e390c71fb92b",
	Build: family.Theorem(Statement{
		Binders: "∀X:geometric_curve_on(A). " +
			"∀U:prod(set(A), prod(set(A), set(A))). " +
			"∀P:prod(set(A), set(A)).",
		Hypotheses: []string{
			"U ∈ «etaleSite».objects",
			"P ∈ etale_chart_points(«separableField», U)",
		},
		Conclusion: "∃V:set(A). " +
			"    V ∈ «places» ∧ " +
			"    «embed» ∈ «placeLifts»(V, U) ∧ " +
			"    (∀f:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A). ∀y:(A → A). " +
			"        f ∈ «etaleSite».morphisms ∧ " +
			"        f.target = U ∧ " +
			"        y ∈ «placeLifts»(V, f.source) ∧ " +
			"        y ∘ f.map = «embed» ⇒ " +
			"        (∃Q:prod(set(A), set(A)). " +
			"            Q ∈ etale_chart_points(«separableField», f.source) ∧ etale_point_image(f, Q) = P))",
		Abbrev: Abbrev{
			// The inclusion of the function field of U in the ambient field, zero off it.
			{Name: "embed", Text: "normalize_on(etale_chart_field(«separableField», U), " +
				"    «separableField».zero, " +
				"    λa:A. a)"},
			// The non-units of a subring V of the ambient field.
			{Name: "nonUnits", Text: "λV:set(A). " +
				"    {x:A | x ∈ V ∧ ¬ring_unit(restrict_ring(field_ring(«separableField»), V), x)}"},
		},
	}, func(
		a *Argument,
		x Fact,
		U *Expr[etaleChart],
		P *Expr[etalePoint],
		isObject, isPoint Fact,
	) {
		curveX := smooth_curve.ReadGeometricCurve(a, x)
		t := curveX.Coordinate
		inverse := a.TermAs[A]("X.ambient.inv(X.coordinate)")
		first := a.TermAs[Set[A]]("fst(U)")
		second := a.TermAs[Set[A]]("fst(snd(U))")
		overlap := a.TermAs[Set[A]]("snd(snd(U))")
		firstIdeal := a.TermAs[Set[A]]("fst(P)")
		secondIdeal := a.TermAs[Set[A]]("snd(P)")
		rings := a.Conjuncts(
			GroupPremises(isObject, curve_etale_objects.PlaceChartRings.Read(x).At(U)),
			"the ambient field is a field",
			"the first chart ring is a subring",
			"the second chart ring is a subring",
			"the overlap ring is a subring",
			"the first chart ring holds the base's first chart",
			"the second chart ring holds the base's second chart",
			"the first chart ring lies in the overlap ring",
			"the second chart ring lies in the overlap ring",
			"t lies in the first chart ring",
			"its inverse lies in the second",
			"the two are inverse to one another",
			"the overlap ring is the first chart ring with t inverted",
			"and the second with the inverse of t inverted",
			"the function field is a subfield of the ambient field",
			"the function field holds the overlap ring")
		closed := a.Conjuncts(
			a.Unfolded(
				a.Unfolded(isPoint, curve_etale_objects.EtaleChartPointsDef), smooth_curve.CurveClosedPointDef),
			"the first ideal of P is the first chart ring or a maximal ideal of it",
			"the second ideal of P is the second chart ring or a maximal ideal of it",
			"they are not both the whole ring",
			"they span one ideal of the overlap ring",
			"which is proper when both are")
		centred := a.Have(
			"a valuation ring of the ambient field is centred at P",
			"∃V:set(A). "+
				"    subring(field_ring(«separableField»), V) ∧ "+
				"    (∀x:A. "+
				"        x ∈ «separableField».carrier ∧ x ≠ «separableField».zero ⇒ "+
				"        x ∈ V ∨ «separableField».inv(x) ∈ V) ∧ "+
				"    (fst(P) ≠ fst(U) ⇒ fst(U) ⊆ V) ∧ "+
				"    (fst(U) ⊆ V ⇒ fst(P) = fst(U) ∩ «nonUnits»(V)) ∧ "+
				"    (snd(P) ≠ fst(snd(U)) ⇒ fst(snd(U)) ⊆ V) ∧ "+
				"    (fst(snd(U)) ⊆ V ⇒ snd(P) = fst(snd(U)) ∩ «nonUnits»(V))",
			Derive(func(b *Argument) {
				b.Cases(b.Term("fst(P) = fst(U)"))
				b.When(
					"P is not on the first chart: it lies on the second, and the "+
						"second chart, with the inverse of t, gives the valuation ring",
					func(c *Argument, offFirst Fact) {
						inAmbient := c.Have(
							"the function field of U lies in the ambient field",
							"etale_chart_field(«separableField», U) ⊆ «separableField».carrier",
							By(
								rings[13],
								At(
									field.SubfieldDef.Inst[A](),
									c.TermAs[FieldOps[A]]("«separableField»"),
									c.TermAs[Set[A]]("etale_chart_field(«separableField», U)"))))
						members := c.Have(
							"t and its inverse lie in the ambient field",
							"X.coordinate ∈ «separableField».carrier ∧ X.ambient.inv(X.coordinate) ∈ «separableField».carrier",
							BySets(rings[8], rings[9], rings[6], rings[7], rings[14], inAmbient))
						commuted := c.Have(
							"the inverse of t times t is one",
							"X.ambient.inv(X.coordinate) * X.coordinate = «separableField».one",
							ByArith(rings[0], members, rings[10]))
						maximal := c.Have(
							"the second ideal of P is maximal, P being on the second chart",
							"maximal_ideal(restrict_ring(field_ring(«separableField»), fst(snd(U))), snd(P))",
							By(offFirst, closed[1], closed[2]))
						spans := c.Have(
							"the second and first ideals of P span one ideal of the overlap ring",
							"ideal_span(restrict_ring(field_ring(«separableField»), snd(snd(U))), snd(P)) = "+
								"ideal_span(restrict_ring(field_ring(«separableField»), snd(snd(U))), fst(P))",
							By(closed[3]))
						W, centredW := c.UnpackAs[Set[A]](
							GroupPremises(
								rings[2],
								rings[1],
								rings[9],
								rings[8],
								commuted,
								rings[12],
								rings[11],
								maximal,
								closed[0],
								spans,
								c.Have(
									"P is not on the first chart, so nothing is asked of the span there",
									Statement{
										Hypotheses: []string{
											"fst(P) ≠ fst(U)",
										},
										Conclusion: "«separableField».one ∉ " +
											"ideal_span(restrict_ring(field_ring(«separableField»), snd(snd(U))), snd(P))",
									},
									By(offFirst)),
								Read(curve_etale_places.PointValuationRing, rings[0]).At(
									second, first, overlap, inverse, t, secondIdeal, firstIdeal)),
							"W")
						props := c.Conjuncts(
							centredW,
							"W is a subring of the ambient field",
							"a valuation ring",
							"holding the second chart ring",
							"where its non-units are the second ideal of P",
							"holding the first chart ring when P lies on it",
							"where its non-units are the first ideal of P")
						c.Take(W)
						c.Show(
							"W is centred at P",
							By(props[0], props[1], props[2], props[3], props[4], props[5]))
					})
				b.Otherwise(
					"P lies on the first chart: the first chart, with t, gives the valuation ring",
					func(c *Argument, onFirst Fact) {
						maximal := c.Have(
							"the first ideal of P is maximal",
							"maximal_ideal(restrict_ring(field_ring(«separableField»), fst(U)), fst(P))",
							By(onFirst, closed[0]))
						W, centredW := c.UnpackAs[Set[A]](
							GroupPremises(
								rings[1],
								rings[2],
								rings[8],
								rings[9],
								rings[10],
								rings[11],
								rings[12],
								maximal,
								closed[1],
								closed[3],
								c.Have(
									"when P lies on the second chart too, one is not in the span of the first ideal",
									Statement{
										Hypotheses: []string{
											"snd(P) ≠ fst(snd(U))",
										},
										Conclusion: "«separableField».one ∉ " +
											"ideal_span(restrict_ring(field_ring(«separableField»), snd(snd(U))), fst(P))",
									},
									By(onFirst, closed[4])),
								Read(curve_etale_places.PointValuationRing, rings[0]).At(
									first, second, overlap, t, inverse, firstIdeal, secondIdeal)),
							"W")
						props := c.Conjuncts(
							centredW,
							"W is a subring of the ambient field",
							"a valuation ring",
							"holding the first chart ring",
							"where its non-units are the first ideal of P",
							"holding the second chart ring when P lies on it",
							"where its non-units are the second ideal of P")
						c.Take(W)
						c.Show(
							"W is centred at P",
							By(props[0], props[1], props[2], props[3], props[4], props[5]))
					})
			}))
		V, valuation := a.UnpackAs[Set[A]](centred, "V")
		parts := a.Conjuncts(
			valuation,
			"V is a subring of the ambient field",
			"a valuation ring",
			"holding the first chart ring when P lies on it",
			"where its non-units are the first ideal of P",
			"holding the second chart ring when P lies on it",
			"where its non-units are the second ideal of P")
		holdsChart := a.Have(
			"V holds a chart ring of U, P lying on one of the charts",
			"fst(U) ⊆ V ∨ fst(snd(U)) ⊆ V",
			By(Normalized, closed[2], parts[2], parts[4]))
		place := a.Have(
			"so V holds one of the base's charts, and is a place",
			"V ∈ «places»",
			BySets(
				a.Have(
					"V is a valuation ring holding one of the base's charts",
					"etale_place(«separableField», «geometricChart0», «geometricChart1», V)",
					Unfold(curve_etale_objects.EtalePlaceDef),
					BySets(parts[0], parts[1], holdsChart, rings[4], rings[5]))))
		a.Take(V)
		a.Show(
			"V is a place, the inclusion is a lift of it, and a lift of it "+
				"through a morphism into U is centred at a closed point over P",
			SplitConj(
				Case(
					"V is a place with the inclusion as a lift",
					By(place, isObject, holdsChart, curve_etale_places.PlaceInclusionLift.Read(x).At(U, V))),
				Case(
					"the centre of a lift through a morphism into U is a closed point over P",
					Derive(func(b *Argument) {
						f := b.FixAs[etaleArrow]("f")
						y := b.FixAs[Fun[A, A]]("y")
						lifted := b.Assume()
						b.Show(
							"the centre of y on the source of f",
							By(
								isObject,
								isPoint,
								place,
								b.Have(
									"V is centred at P on the first chart",
									"(fst(P) ≠ fst(U) ⇒ fst(U) ⊆ V) ∧ (fst(U) ⊆ V ⇒ fst(P) = fst(U) ∩ «nonUnits»(V))",
									By(parts[2], parts[3])),
								b.Have(
									"and on the second",
									"(snd(P) ≠ fst(snd(U)) ⇒ fst(snd(U)) ⊆ V) ∧ "+
										"(fst(snd(U)) ⊆ V ⇒ snd(P) = fst(snd(U)) ∩ «nonUnits»(V))",
									By(parts[4], parts[5])),
								lifted,
								Read(curve_etale_places.LiftCentrePoint, x).At(U, P, V, f, y)))
					}))))
	}),
	Reading: "The statement names no centre: the place is produced with the one property " +
		"conservativity reads, that a lift of it through a morphism has a closed point over P. The " +
		"inclusion, the abbreviation, is the identity on the function field of U and zero off it.",
})}

// PlaceLiftsFiltering — the lifts of a place are a filtering copresheaf: a covariant functor to sets with a lift to the base, a pointed common refinement of any two lifts, and, a lift being faithful, the identity of their source as equalizer of two morphisms that agree at a lift.
var PlaceLiftsFiltering = placeLiftsFilteringThm{family.Add(registry.ProofEntry{
	Name: "PlaceLiftsFiltering",
	Key:  "prop_b6eb752a7818e395",
	Build: family.Theorem(Statement{
		Binders: "∀X:geometric_curve_on(A). ∀O:set(A).",
		Hypotheses: []string{
			"O ∈ «places»",
		},
		Conclusion: "filtering_copresheaf(«etaleSite», «placeLifts»(O), «liftImage»(O))",
	}, func(
		a *Argument,
		curveFact Fact,
		O *Expr[Set[A]],
		isPlace Fact,
	) {
		functor := a.Have(
			"the lifts are a covariant functor to sets",
			"site_copresheaf(«etaleSite», «placeLifts»(O), «liftImage»(O))",
			By(PlaceLiftsCopresheaf.Read(curveFact).At(O)))
		a.Show(
			"the four clauses of a filtering copresheaf",
			Unfold(site_points.FilteringCopresheaf),
			SplitConjAll(
				Case(
					"the lifts are a covariant functor",
					By(functor)),
				Case(
					"the base has a lift",
					By(isPlace, PlaceLiftsInhabited.Read(curveFact).At(O))),
				Case(
					"two lifts have a pointed common refinement",
					Derive(func(b *Argument) {
						U := b.FixAs[etaleChart]("U")
						W := b.FixAs[etaleChart]("W")
						x := b.FixAs[Fun[A, A]]("x")
						y := b.FixAs[Fun[A, A]]("y")
						lifts := b.Assume()
						b.Show(
							"the object their images generate, with the inclusion as lift",
							By(isPlace, lifts, curve_etale_places.PlaceLiftsSpan.Read(curveFact).At(O, U, W, x, y)))
					})),
				Case(
					"two parallel morphisms that agree at a lift are equalized by the identity of their source",
					Derive(func(b *Argument) {
						f := b.FixAs[etaleArrow]("f")
						g := b.FixAs[etaleArrow]("g")
						y := b.FixAs[Fun[A, A]]("y")
						agree := b.Assume()
						source := b.TermAs[etaleChart]("f.source")
						same := b.Have(
							"a lift is faithful, so the two morphisms are equal",
							"f = g",
							By(agree, curve_etale_places.PlaceLiftFaithful.Read(curveFact).At(O, f, g, y)))
						given := b.Conjuncts(
							agree,
							"f is a morphism",
							"g is a morphism",
							"they have one source",
							"they have one target",
							"y is a lift of O to the source",
							"they agree after y")
						ends := b.Conjuncts(
							given[0],
							"the source of f is an object",
							"its target is an object",
							"its map is an embedding")
						laws := b.Conjuncts(
							b.Unfolded(functor, site_points.SiteCopresheafDef),
							"the site is a category",
							"a pushed lift is a lift",
							"the identity of an object leaves a lift unchanged",
							"pushing along a composite is pushing twice")
						b.Take(b.TermAs[etaleArrow]("«etaleSite».identity(f.source)"))
						b.Take(y)
						arrow := b.Have(
							"the identity of the source, with the lift itself, is a pointed arrow into it",
							"site_point_arrow(«etaleSite», "+
								"    «placeLifts»(O), "+
								"    «liftImage»(O), "+
								"    f.source, "+
								"    y, "+
								"    «etaleSite».identity(f.source), "+
								"    y)",
							Unfold(site_points.SitePointArrowDef),
							By(
								given[4],
								ends[0],
								laws[2].At(source, y),
								category.IdentityMorphism.Read(laws[0]).AsFact().At(source)))
						b.Show(
							"and the composites of one morphism with it are one morphism",
							By(arrow, same))
					}))))
	}),
})}

// PlacesDetectCover — a family of morphisms into an object that reaches every lift of every place holds a covering family: each closed point is the centre of a place, whose lift through a member has a closed point over it, so the family is onto closed points; one member misses finitely many, and one more member for each of those makes a finite family that is onto.
var PlacesDetectCover = placesDetectCoverThm{family.Add(registry.ProofEntry{
	Name: "PlacesDetectCover",
	Key:  "prop_542ae12fcee01537",
	Build: family.Theorem(Statement{
		Binders: "∀X:geometric_curve_on(A). " +
			"∀U:prod(set(A), prod(set(A), set(A))). " +
			"∀S:set(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A)).",
		Hypotheses: []string{
			"U ∈ «etaleSite».objects",
			"∀f:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A). " +
				"    f ∈ S ⇒ f ∈ «etaleSite».morphisms ∧ f.target = U",
			"∀V:set(A). ∀x:(A → A). " +
				"    V ∈ «places» ∧ x ∈ «placeLifts»(V, U) ⇒ " +
				"    (∃f:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A). ∃y:(A → A). " +
				"        f ∈ S ∧ y ∈ «placeLifts»(V, f.source) ∧ y ∘ f.map = x)",
		},
		Conclusion: "∃T:set(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A)). " +
			"    T ∈ «etaleCovers»(U) ∧ T ⊆ S",
	}, func(
		a *Argument,
		x Fact,
		U *Expr[etaleChart],
		isObject Fact,
		S *Expr[Set[etaleArrow]],
		into, reaches Fact,
	) {
		reach := a.Have(
			"S reaches every closed point of U",
			Statement{
				Binders: "∀P:prod(set(A), set(A)).",
				Hypotheses: []string{
					"P ∈ etale_chart_points(«separableField», U)",
				},
				Conclusion: "∃f:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A). " +
					"    f ∈ S ∧ " +
					"    (∃Q:prod(set(A), set(A)). " +
					"        Q ∈ etale_chart_points(«separableField», f.source) ∧ etale_point_image(f, Q) = P)",
			},
			Derive(func(b *Argument) {
				P := b.FixAs[etalePoint]("P")
				isPoint := b.Assume()
				V, centred := b.UnpackAs[Set[A]](
					GroupPremises(isObject, isPoint, PlaceOverClosedPoint.Read(x).At(U, P)),
					"V")
				place := b.Conjuncts(
					centred,
					"V is a place",
					"the inclusion of the function field of U is a lift of V",
					"a lift of V through a morphism into U has a closed point over P")
				f, y, lifted := b.Unpack2As[etaleArrow, Fun[A, A]](
					GroupPremises(
						place[0],
						place[1],
						reaches.At(
							V,
							b.TermAs[Fun[A, A]](
								"normalize_on(etale_chart_field(«separableField», U), «separableField».zero, λa:A. a)"))),
					"f",
					"y")
				member := b.Conjuncts(
					lifted,
					"f is a member of S",
					"y is a lift of V to its source",
					"y after the map of f is the inclusion")
				b.Take(f)
				b.Show(
					"the lift through f has a closed point over P",
					By(member[0], member[1], member[2], into.At(f), place[2].At(f, y)))
			}))
		infinite := a.Have(
			"U has infinitely many closed points",
			"infinite(etale_chart_points(«separableField», U))",
			By(isObject, curve_etale_objects.EtaleChartIsCurve.Read(x).At(U)))
		nonempty := a.Have(
			"an infinite set is not empty",
			"¬(etale_chart_points(«separableField», U) = ∅)",
			By(infinite, finite_set.InfiniteDef, finite_set.FiniteRules))
		P1, isPoint := a.ObtainAs[etalePoint](
			"a closed point of U",
			"∃P₁:prod(set(A), set(A)). P₁ ∈ etale_chart_points(«separableField», U)",
			BySets(nonempty))
		φ, chosen := a.ObtainAs[Fun[etalePoint, etaleArrow]](
			"a member of S over each closed point",
			"∃φ:(prod(set(A), set(A)) → morphism_triple(prod(set(A), prod(set(A), set(A))), A → A)). "+
				"∀P:prod(set(A), set(A)). "+
				"    P ∈ etale_chart_points(«separableField», U) ⇒ "+
				"    φ(P) ∈ S ∧ "+
				"    (∃Q:prod(set(A), set(A)). "+
				"        Q ∈ etale_chart_points(«separableField», φ(P).source) ∧ etale_point_image(φ(P), Q) = P)",
			By(reach))
		first := a.TermAs[etaleArrow]("φ(P₁)")
		firstIn := a.Have(
			"the member chosen for that point is a morphism of S into U",
			"φ(P₁) ∈ S ∧ φ(P₁) ∈ «etaleSite».morphisms ∧ φ(P₁).target = U",
			By(chosen.At(P1), isPoint, into.At(first)))
		miss, missDef := a.LetAs[Set[etalePoint]](
			"miss",
			"{P:prod(set(A), set(A)) | "+
				"    P ∈ etale_chart_points(«separableField», U) ∧ "+
				"    ¬(∃Q:prod(set(A), set(A)). "+
				"            Q ∈ etale_chart_points(«separableField», φ(P₁).source) ∧ "+
				"            etale_point_image(φ(P₁), Q) = P)}")
		missFinite := a.Have(
			"it misses finitely many closed points",
			"finite(miss)",
			By(firstIn, missDef, curve_etale_objects.EtaleMorphismKeepsOrders.Read(x).At(U, first)))
		finite := a.Have(
			"with the members chosen for the missed points it is a finite family",
			"finite(insert(φ(P₁), image(φ, miss)))",
			By(
				missFinite,
				finite_set.FiniteInsert.At(first, a.TermAs[Set[etaleArrow]]("image(φ, miss)")),
				finite_set.FiniteImage.At(φ, miss)))
		inside := a.Have(
			"which lies in S",
			"insert(φ(P₁), image(φ, miss)) ⊆ S",
			BySets(chosen, firstIn, missDef))
		onto := a.Have(
			"and is onto the closed points of U",
			Statement{
				Binders: "∀P:prod(set(A), set(A)).",
				Hypotheses: []string{
					"P ∈ etale_chart_points(«separableField», U)",
				},
				Conclusion: "∃f:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A). " +
					"∃Q:prod(set(A), set(A)). " +
					"    f ∈ insert(φ(P₁), image(φ, miss)) ∧ " +
					"    Q ∈ etale_chart_points(«separableField», f.source) ∧ " +
					"    etale_point_image(f, Q) = P",
			},
			Derive(func(b *Argument) {
				R := b.FixAs[etalePoint]("R")
				onU := b.Assume()
				b.Cases(b.Term("R ∈ miss"))
				b.When(
					"the first member misses the point: the member chosen for it reaches it",
					func(c *Argument, missed Fact) {
						own := c.Conjuncts(
							GroupPremises(onU, chosen.At(R)),
							"the member chosen for the point lies in S",
							"its source has a closed point over it")
						Q, over := c.UnpackAs[etalePoint](own[1], "Q")
						c.Take(c.TermAs[etaleArrow]("φ(R)"))
						c.Take(Q)
						c.Show(
							"it is one of the members added for the missed points",
							BySets(missed, over))
					})
				b.Otherwise(
					"the first member reaches the point",
					func(c *Argument, reached Fact) {
						Q, over := c.ObtainAs[etalePoint](
							"a closed point of its source over the point",
							"∃Q:prod(set(A), set(A)). "+
								"    Q ∈ etale_chart_points(«separableField», φ(P₁).source) ∧ etale_point_image(φ(P₁), Q) = R",
							BySets(reached, missDef, onU))
						c.Take(first)
						c.Take(Q)
						c.Show(
							"it is the first member of the family",
							BySets(over))
					})
			}))
		a.Take(a.TermAs[Set[etaleArrow]]("insert(φ(P₁), image(φ, miss))"))
		a.Show(
			"a finite family of morphisms into U that is onto "+
				"closed points is a covering family, and it lies in S",
			Unfold(curve_etale_objects.CurveEtaleCoverageDef),
			BySets(finite, inside, into, onto))
	}),
})}

// EtalePlacesConservative — The valuation rings of the ambient field that contain a chart of the geometric curve are points of its étale site, and they form a conservative family: the lifts of a place are a filtering copresheaf that covering families reach, and a family that reaches every lift of every place holds a covering family, each member of which factors through itself by an identity.
var EtalePlacesConservative = etalePlacesConservativeThm{family.Add(registry.ProofEntry{
	Name: "EtalePlacesConservative",
	Key:  "prop_6ff00db0c226b9ca",
	Build: family.Theorem(
		"∀X:geometric_curve_on(A). "+
			"    conservative_points(«etaleSite», «etaleCovers», «places», «placeLifts», «liftImage»)",
		func(
			a *Argument,
			curveFact Fact,
		) {
			cat := siteCategory(a, curveFact)
			a.Show(
				"the two clauses of a conservative family of points",
				Unfold(site_points.ConservativePointsDef),
				SplitConjAll(
					Case(
						"every place is a point of the site",
						Derive(func(b *Argument) {
							V := b.FixAs[Set[A]]("V")
							isPlace := b.Assume()
							b.Show(
								"its lifts are a filtering copresheaf that covering families reach",
								Unfold(site_points.SitePointDef),
								SplitConjAll(
									Case(
										"the lifts of a place are a filtering copresheaf",
										By(isPlace, PlaceLiftsFiltering.Read(curveFact).At(V))),
									Case(
										"a lift comes from a lift to a member of each covering family",
										Derive(func(c *Argument) {
											U := c.FixAs[etaleChart]("U")
											S := c.FixAs[Set[etaleArrow]]("S")
											x := c.FixAs[Fun[A, A]]("x")
											covered := c.Assume()
											c.Show(
												"the lift extends along a member of the covering family",
												By(isPlace, covered, curve_etale_places.PlaceLiftExtends.Read(curveFact).At(V, U, S, x)))
										}))))
						})),
					Case(
						"a family that reaches every lift of every place is refined by a covering family",
						Derive(func(b *Argument) {
							U := b.FixAs[etaleChart]("U")
							S := b.FixAs[Set[etaleArrow]]("S")
							given := b.Conjuncts(
								b.Assume(),
								"U is an object",
								"S consists of morphisms into U",
								"S reaches every lift of every place")
							T, cover := b.UnpackAs[Set[etaleArrow]](
								GroupPremises(given[0], given[1], given[2], PlacesDetectCover.Read(curveFact).At(U, S)),
								"T")
							parts := b.Conjuncts(
								cover,
								"T is a covering family of U",
								"T lies in S")
							b.Take(T)
							b.Show(
								"the covering subfamily refines the family",
								SplitConjAll(
									Case(
										"it is a covering family",
										By(parts[0])),
									Case(
										"each member factors through itself by the identity of its source",
										Derive(func(c *Argument) {
											h := c.FixAs[etaleArrow]("h")
											member := c.Assume()
											inS := c.Have(
												"a member of the subfamily is a morphism of S",
												"h ∈ S ∧ h ∈ «etaleSite».morphisms",
												BySets(member, parts[1], given[1]))
											c.Take(h)
											c.Take(c.TermAs[etaleArrow]("«etaleSite».identity(h.source)"))
											c.Show(
												"the identity of its source is a morphism, and composing with it changes nothing",
												By(
													inS,
													category.IdentityMorphism.Read(cat).AsFact().At(c.TermAs[etaleChart]("h.source")),
													category.RightUnit.Read(cat).AsFact().At(h),
													category.MorphismEnds.Read(cat).AsFact().At(h)))
										}))))
						}))))
		}),
	Reading: "The points are indexed by valuation rings and a lift is an " +
		"embedding, so the generic point, the whole field, and the points over closed " +
		"points are one family on one type. A valuation ring of the ambient field " +
		"that contains the geometric function field gives the generic point again.",
})}
