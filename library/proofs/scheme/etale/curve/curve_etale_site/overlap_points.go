// The closed points of the objects of the étale site of the geometric curve
// that lie over one point of the curve are a point of the site.

package curve_etale_site

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/etale_algebra"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_ideal"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/category/site/site_points"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/curve/curve_etale_objects"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/curve/curve_etale_places"
	"github.com/euc-ai/xugo/library/proofs/scheme/smooth_curve"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/registry"
)

// PointedCompositeChart — Two closed points of two objects that lie over one point of the geometric curve are the images of one closed point of an object that maps to both: on a chart where z lies, a place O is centred at z with the inclusion of the function field of W as lift (ChartIdealPlace); the ideal of Q there meets the base's chart where that of z does, so O lifts to V centred at Q (PlaceLiftAtChartIdeal); the two lifts span an object with a lift ζ of O (PlaceLiftsSpan), and the centre of ζ on that chart is a closed point over z and Q.
var PointedCompositeChart = pointedCompositeChartThm{family.Add(registry.ProofEntry{
	Name: "PointedCompositeChart",
	Key:  "prop_4572c7244beab753",
	Build: family.Sections(Statement{
		Binders: "∀X:geometric_curve_on(A). " +
			"∀W V:prod(set(A), prod(set(A), set(A))). " +
			"∀z Q:prod(set(A), set(A)).",
		Hypotheses: []string{
			"W ∈ «etaleSite».objects",
			"V ∈ «etaleSite».objects",
			"z ∈ etale_chart_points(«separableField», W)",
			"Q ∈ etale_chart_points(«separableField», V)",
			"fst(z) ∩ «geometricChart0» = fst(Q) ∩ «geometricChart0»",
			"snd(z) ∩ «geometricChart1» = snd(Q) ∩ «geometricChart1»",
		},
		Conclusion: "∃a b:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A). " +
			"∃x:prod(set(A), set(A)). " +
			"    a ∈ «etaleSite».morphisms ∧ " +
			"    b ∈ «etaleSite».morphisms ∧ " +
			"    a.source = b.source ∧ " +
			"    a.target = W ∧ " +
			"    b.target = V ∧ " +
			"    x ∈ etale_chart_points(«separableField», a.source) ∧ " +
			"    etale_point_image(a, x) = z ∧ " +
			"    etale_point_image(b, x) = Q",
		Abbrev: Abbrev{
			// The inclusion of the function field of W in the ambient field, zero off it.
			{Name: "embed", Text: "normalize_on(etale_chart_field(«separableField», W), " +
				"    «separableField».zero, " +
				"    λa:A. a)"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		centreOverBoth := ctx.Lemma(Statement{
			Binders: "∀X:geometric_curve_on(A). " +
				"∀O:set(A). " +
				"∀W V:prod(set(A), prod(set(A), set(A))). " +
				"∀τ:(A → A). " +
				"∀z Q:prod(set(A), set(A)). " +
				"∀g h:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A). " +
				"∀ζ:(A → A).",
			Hypotheses: []string{
				"O ∈ «places»",
				"W ∈ «etaleSite».objects ∧ V ∈ «etaleSite».objects",
				"z ∈ etale_chart_points(«separableField», W) ∧ Q ∈ etale_chart_points(«separableField», V)",
				"fst(z) ≠ fst(W) ∧ " +
					"fst(Q) ≠ fst(V) ∧ " +
					"fst(W) ⊆ O ∧ " +
					"fst(z) = fst(W) ∩ «nonUnits»(«separableField», O) ∧ " +
					"fst(Q) = preimage_on(fst(V), τ, «nonUnits»(«separableField», O)) ∨ " +
					"snd(z) ≠ fst(snd(W)) ∧ " +
					"snd(Q) ≠ fst(snd(V)) ∧ " +
					"fst(snd(W)) ⊆ O ∧ " +
					"snd(z) = fst(snd(W)) ∩ «nonUnits»(«separableField», O) ∧ " +
					"snd(Q) = preimage_on(fst(snd(V)), τ, «nonUnits»(«separableField», O))",
				"g ∈ «etaleSite».morphisms ∧ " +
					"h ∈ «etaleSite».morphisms ∧ " +
					"g.source = h.source ∧ " +
					"g.target = W ∧ " +
					"h.target = V",
				"ζ ∈ «placeLifts»(O, g.source) ∧ ζ ∘ g.map = «embed» ∧ ζ ∘ h.map = τ",
			},
			Conclusion: "∃x:prod(set(A), set(A)). " +
				"    x ∈ etale_chart_points(«separableField», g.source) ∧ " +
				"    etale_point_image(g, x) = z ∧ " +
				"    etale_point_image(h, x) = Q",
			Abbrev: Abbrev{
				// The centre of ζ on a ring S: the members sent to non-units of O when ζ carries S into O, else S.
				{Name: "centre", Text: "λS:set(A). " +
					"    {c:A | c ∈ S ∧ (image(ζ, S) ⊆ O ⇒ ζ(c) ∈ «nonUnits»(«separableField», O))}"},
			},
		}, func(
			a *Argument,
			curveFact Fact,
			O *Expr[Set[A]],
			isPlace Fact,
			W, V *Expr[etaleChart],
			objects Fact,
			τ *Arrow[A, A],
			z, Q *Expr[etalePoint],
			points, chartData Fact,
			g, h *Expr[etaleArrow],
			arrows Fact,
			ζ *Arrow[A, A],
			lifting Fact,
		) {
			etale := curve_etale_objects.ReadEtaleBase(a, curveFact)
			F, fieldRing, t := etale.Separable, etale.Ring, etale.Coordinate
			chart0, chart1 := etale.Chart0, etale.Chart1
			Z := a.TermAs[etaleChart]("g.source")
			sourceField := a.TermAs[Set[A]]("etale_chart_field(«separableField», g.source)")
			gMap := a.TermAs[Fun[A, A]]("g.map")
			ends := a.Conjuncts(
				objects,
				"W is an object",
				"so is V")
			pts := a.Conjuncts(
				points,
				"z is a closed point of W",
				"Q is a closed point of V")
			legs := a.Conjuncts(
				arrows,
				"g is a morphism",
				"so is h",
				"with the same source",
				"g goes to W",
				"h goes to V")
			lift := a.Conjuncts(
				lifting,
				"ζ is a lift of O to the source",
				"which g carries to the inclusion of the function field of W",
				"and h to τ")
			place := a.Conjuncts(
				a.Unfolded(
					a.Have(
						"O is a place",
						"etale_place(«separableField», «geometricChart0», «geometricChart1», O)",
						BySets(isPlace)),
					curve_etale_objects.EtalePlaceDef),
				"O is a subring of the ambient field",
				"of a nonzero member of the field or its inverse one lies in O",
				"and O holds one of the base's charts")
			ringsW := a.Conjuncts(
				GroupPremises(ends[0], curve_etale_objects.PlaceChartRings.Read(curveFact).At(W)),
				"the ambient field is a field",
				"the first chart ring of W is a subring",
				"the second chart ring of W is a subring",
				"the overlap ring of W is a subring",
				"the first chart ring of W holds the base's first chart",
				"the second chart ring of W holds the base's second chart",
				"the first chart ring of W lies in its overlap ring",
				"the second chart ring of W lies in its overlap ring",
				"t lies in the first chart ring of W",
				"its inverse lies in the second",
				"the two are inverse to one another",
				"the overlap ring of W is its first chart ring with t inverted",
				"and its second with the inverse of t inverted",
				"the function field of W is a subfield of the ambient field",
				"the function field of W holds its overlap ring")
			source := a.Conjuncts(
				a.Have(
					"the source of g and h is an object, and their maps "+
						"embed the function fields of W and V in its own",
					"g.source ∈ «etaleSite».objects ∧ "+
						"etale_chart_embedding(«separableField», "+
						"    «geometricChart0», "+
						"    «geometricChart1», "+
						"    g.source, "+
						"    W, "+
						"    g.map) ∧ "+
						"etale_chart_embedding(«separableField», «geometricChart0», «geometricChart1», g.source, V, h.map)",
					By(
						legs[0],
						legs[1],
						legs[2],
						legs[3],
						legs[4],
						curve_etale_objects.EtaleCategoryMorphismIff.At(F, t, chart0, chart1, g),
						curve_etale_objects.EtaleCategoryMorphismIff.At(F, t, chart0, chart1, h))),
				"the source is an object",
				"the map of g embeds the function field of W in that of the source",
				"the map of h embeds the function field of V in that of the source")
			embeddingG := a.Conjuncts(
				a.Unfolded(source[1], curve_etale_objects.EtaleChartEmbeddingDef),
				"the map of g is zero off the function field of W",
				"it is a ring homomorphism of the function fields",
				"it fixes the base's charts",
				"it carries the first chart ring of W into that of the source",
				"and the second into the second")
			embeddingH := a.Conjuncts(
				a.Unfolded(source[2], curve_etale_objects.EtaleChartEmbeddingDef),
				"the map of h is zero off the function field of V",
				"it is a ring homomorphism of the function fields",
				"it fixes the base's charts",
				"it carries the first chart ring of V into that of the source",
				"and the second into the second")
			ringsZ := a.Conjuncts(
				GroupPremises(source[0], curve_etale_objects.PlaceChartRings.Read(curveFact).At(Z)),
				"the ambient field is a field",
				"the first chart ring of the source is a subring",
				"the second chart ring of the source is a subring",
				"the overlap ring of the source is a subring",
				"the first chart ring of the source holds the base's first chart",
				"the second chart ring of the source holds the base's second chart",
				"the first chart ring of the source lies in its overlap ring",
				"the second chart ring of the source lies in its overlap ring",
				"t lies in the first chart ring of the source",
				"its inverse lies in the second",
				"the two are inverse to one another in the source",
				"the overlap ring of the source is its first chart ring with t inverted",
				"and its second with the inverse of t inverted",
				"the function field of the source is a subfield of the ambient field",
				"the function field of the source holds its overlap ring")
			liftZ := a.Conjuncts(
				a.Unfolded(lift[0], curve_etale_objects.EtalePlaceLiftsDef),
				"ζ is zero off the function field of the source",
				"it is a ring homomorphism of the function field of the source",
				"it fixes the base's charts",
				"it carries one of the chart rings of the source into O")
			hom := a.Have(
				"ζ is a ring homomorphism on each subring of the function field of the source",
				Statement{
					Binders: "∀S:set(A).",
					Hypotheses: []string{
						"subring(field_ring(«separableField»), S)",
						"S ⊆ etale_chart_field(«separableField», g.source)",
					},
					Conclusion: "ring_homomorphism(restrict_ring(field_ring(«separableField»), S), " +
						"    field_ring(«separableField»), " +
						"    ζ)",
				},
				Derive(func(b *Argument) {
					S := b.FixAs[Set[A]]("S")
					inside := b.Conjuncts(
						b.Assume(),
						"S is a subring of the ambient field",
						"inside the function field of the source")
					b.Show(
						"the restriction of ζ to S",
						By(
							liftZ[1],
							inside[0],
							inside[1],
							comm_ring.SubringRestrict.At(fieldRing, S, sourceField),
							ring_homomorphism.RingHomRestrictSource.At(
								b.TermAs[RingOps[A]](
									"restrict_ring(field_ring(«separableField»), etale_chart_field(«separableField», g.source))"),
								fieldRing,
								ζ,
								S),
							module_record.RestrictRingTwice.At(fieldRing, sourceField, S)))
				}))
			undoes := a.Have(
				"ζ undoes g on the function field of W, where the inclusion is the identity",
				"∀w:A. w ∈ etale_chart_field(«separableField», W) ⇒ ζ(g.map(w)) = w",
				Derive(func(b *Argument) {
					w := b.FixAs[A]("w")
					member := b.Assume()
					b.Show(
						"ζ after the map of g is the inclusion",
						By(
							lift[1],
							member,
							functions.NormalizeOnIn.At(
								b.TermAs[Set[A]]("etale_chart_field(«separableField», W)"),
								b.TermAs[A]("«separableField».zero"),
								b.TermAs[Fun[A, A]]("λa:A. a"),
								w),
							functions.ComposeApply))
				}))
			twisted := a.Have(
				"ζ after the map of h is τ",
				"∀v:A. ζ(h.map(v)) = τ(v)",
				By(lift[2], functions.ComposeApply))
			nonzero := a.Conjuncts(
				GroupPremises(ends[0], pts[0], curve_etale_objects.PointIdealsNonzero.Read(curveFact).At(W, z)),
				"the first ideal of z is not zero",
				"the second ideal of z is not zero")
			a.Show(
				"on the chart where O is centred at z the centre of ζ is a closed point over z and Q",
				chartData.SplitDisj(
					LeftHolds(
						"z and Q lie on the first chart, where O holds the ring of W",
						Given(func(b *Argument, first Fact) {
							data := b.Conjuncts(
								first,
								"z lies on the first chart",
								"so does Q",
								"O holds the first chart ring of W",
								"where its non-units are the first ideal of z",
								"and τ pulls them back to the first ideal of Q")
							ring := b.TermAs[Set[A]]("fst(g.source)")
							centre := b.TermAs[Set[A]]("«centre»(fst(g.source))")
							carried := b.Have(
								"O holds t, so ζ carries the first chart ring of the source into O",
								"image(ζ, fst(g.source)) ⊆ O",
								By(
									isPlace,
									source[0],
									lift[0],
									b.Have(
										"t lies in O",
										"X.coordinate ∈ O",
										BySets(ringsW[8], data[2])),
									curve_etale_places.PlaceLiftCentre.Read(curveFact).At(O, Z, ζ)))
							pulled := b.Conjuncts(
								b.Have(
									"g pulls the centre of ζ on the first chart ring of the source back "+
										"to the first ideal of z, and the centre is a nonzero prime ideal",
									"{x:A | x ∈ fst(W) ∧ g.map(x) ∈ «centre»(fst(g.source))} = fst(z) ∧ "+
										"prime_ideal(restrict_ring(field_ring(«separableField»), fst(g.source)), "+
										"    «centre»(fst(g.source))) ∧ "+
										"«centre»(fst(g.source)) ≠ {«separableField».zero}",
									By(
										place[0],
										place[1],
										ringsW[1],
										b.Have(
											"ζ is a ring homomorphism on the first chart ring of the source",
											"ring_homomorphism(restrict_ring(field_ring(«separableField»), fst(g.source)), "+
												"    field_ring(«separableField»), "+
												"    ζ)",
											BySets(ringsZ[1], ringsZ[6], ringsZ[14], hom.At(ring))),
										b.Have(
											"ζ undoes g on the first chart ring of W, which g carries into that of the source",
											"∀w:A. w ∈ fst(W) ⇒ g.map(w) ∈ fst(g.source) ∧ ζ(g.map(w)) = w",
											BySets(undoes, embeddingG[3], ringsW[6], ringsW[14])),
										data[2],
										data[3],
										carried,
										nonzero[0],
										Read(curve_etale_places.ChartCentre, ringsW[0]).At(
											O,
											b.TermAs[Set[A]]("fst(W)"),
											ring,
											b.TermAs[Set[A]]("fst(z)"),
											gMap,
											ζ))),
								"g pulls the centre back to the first ideal of z",
								"the centre is a prime ideal",
								"which is not zero")
							x, at := b.ObtainAs[etalePoint](
								"the centre, a nonzero prime ideal of a chart ring of an object and "+
									"so maximal, is the first ideal of a closed point x of the source",
								"∃x:prod(set(A), set(A)). "+
									"    x ∈ etale_chart_points(«separableField», g.source) ∧ fst(x) = «centre»(fst(g.source))",
								By(
									source[0],
									pulled[1],
									pulled[2],
									curve_etale_objects.ChartPrimeResidues.Read(curveFact).At(Z, centre),
									curve_etale_objects.ChartIdealPoint.Read(curveFact).At(Z, ring, centre)))
							point := b.Conjuncts(
								at,
								"x is a closed point of the source",
								"whose first ideal is the centre")
							overZ := b.Have(
								"g carries x to z: their first ideals are one, and z lies on the first chart",
								"etale_point_image(g, x) = z",
								By(
									ends[0],
									pts[0],
									data[0],
									legs[0],
									legs[3],
									point[0],
									curve_etale_objects.EtaleMorphismKeepsOrders.Read(curveFact).At(W, g),
									b.Have(
										"the first ideal of the image of x is that of z",
										"fst(etale_point_image(g, x)) = fst(z)",
										Simp(Fwd(curve_etale_objects.EtalePointImageDef), Fwd(pairs.Fst)),
										BySets(legs[3], point[1], pulled[0])),
									Read(curve_etale_objects.PointDeterminedOnChart, curveFact).At(
										W,
										z,
										b.TermAs[etalePoint]("etale_point_image(g, x)"))))
							overQ := b.Have(
								"h carries x to Q: h pulls the centre back to the first ideal of Q, ζ after h being τ",
								"etale_point_image(h, x) = Q",
								By(
									ends[1],
									pts[1],
									data[1],
									legs[1],
									legs[2],
									legs[4],
									point[0],
									curve_etale_objects.EtaleMorphismKeepsOrders.Read(curveFact).At(V, h),
									b.Have(
										"the first ideal of the image of x is that of Q",
										"fst(etale_point_image(h, x)) = fst(Q)",
										Simp(Fwd(curve_etale_objects.EtalePointImageDef), Fwd(pairs.Fst)),
										BySets(legs[2], legs[4], point[1], carried, embeddingH[3], twisted, data[4])),
									Read(curve_etale_objects.PointDeterminedOnChart, curveFact).At(
										V,
										Q,
										b.TermAs[etalePoint]("etale_point_image(h, x)"))))
							b.Take(x)
							b.Show(
								"x is a closed point of the source over z and Q",
								By(point[0], overZ, overQ))
						})),
					RightHolds(
						"z and Q lie on the second chart, where O holds the ring of W",
						Given(func(b *Argument, second Fact) {
							data := b.Conjuncts(
								second,
								"z lies on the second chart",
								"so does Q",
								"O holds the second chart ring of W",
								"where its non-units are the second ideal of z",
								"and τ pulls them back to the second ideal of Q")
							ring := b.TermAs[Set[A]]("fst(snd(g.source))")
							centre := b.TermAs[Set[A]]("«centre»(fst(snd(g.source)))")
							carried := b.Have(
								"O holds the inverse of t, so ζ carries the second chart ring of the source into O",
								"image(ζ, fst(snd(g.source))) ⊆ O",
								By(
									isPlace,
									source[0],
									lift[0],
									b.Have(
										"the inverse of t lies in O",
										"X.ambient.inv(X.coordinate) ∈ O",
										BySets(ringsW[9], data[2])),
									curve_etale_places.PlaceLiftCentre.Read(curveFact).At(O, Z, ζ)))
							pulled := b.Conjuncts(
								b.Have(
									"g pulls the centre of ζ on the second chart ring of the source back "+
										"to the second ideal of z, and the centre is a nonzero prime ideal",
									"{x:A | x ∈ fst(snd(W)) ∧ g.map(x) ∈ «centre»(fst(snd(g.source)))} = snd(z) ∧ "+
										"prime_ideal(restrict_ring(field_ring(«separableField»), fst(snd(g.source))), "+
										"    «centre»(fst(snd(g.source)))) ∧ "+
										"«centre»(fst(snd(g.source))) ≠ {«separableField».zero}",
									By(
										place[0],
										place[1],
										ringsW[2],
										b.Have(
											"ζ is a ring homomorphism on the second chart ring of the source",
											"ring_homomorphism(restrict_ring(field_ring(«separableField»), fst(snd(g.source))), "+
												"    field_ring(«separableField»), "+
												"    ζ)",
											BySets(ringsZ[2], ringsZ[7], ringsZ[14], hom.At(ring))),
										b.Have(
											"ζ undoes g on the second chart ring of W, which g carries into that of the source",
											"∀w:A. w ∈ fst(snd(W)) ⇒ g.map(w) ∈ fst(snd(g.source)) ∧ ζ(g.map(w)) = w",
											BySets(undoes, embeddingG[4], ringsW[7], ringsW[14])),
										data[2],
										data[3],
										carried,
										nonzero[1],
										Read(curve_etale_places.ChartCentre, ringsW[0]).At(
											O,
											b.TermAs[Set[A]]("fst(snd(W))"),
											ring,
											b.TermAs[Set[A]]("snd(z)"),
											gMap,
											ζ))),
								"g pulls the centre back to the second ideal of z",
								"the centre is a prime ideal",
								"which is not zero")
							x, at := b.ObtainAs[etalePoint](
								"the centre, a nonzero prime ideal of a chart ring of an object and "+
									"so maximal, is the second ideal of a closed point x of the source",
								"∃x:prod(set(A), set(A)). "+
									"    x ∈ etale_chart_points(«separableField», g.source) ∧ snd(x) = «centre»(fst(snd(g.source)))",
								By(
									source[0],
									pulled[1],
									pulled[2],
									curve_etale_objects.ChartPrimeResidues.Read(curveFact).At(Z, centre),
									curve_etale_objects.ChartIdealPoint.Read(curveFact).At(Z, ring, centre)))
							point := b.Conjuncts(
								at,
								"x is a closed point of the source",
								"whose second ideal is the centre")
							overZ := b.Have(
								"g carries x to z: their second ideals are one, and z lies on the second chart",
								"etale_point_image(g, x) = z",
								By(
									ends[0],
									pts[0],
									data[0],
									legs[0],
									legs[3],
									point[0],
									curve_etale_objects.EtaleMorphismKeepsOrders.Read(curveFact).At(W, g),
									b.Have(
										"the second ideal of the image of x is that of z",
										"snd(etale_point_image(g, x)) = snd(z)",
										Simp(Fwd(curve_etale_objects.EtalePointImageDef), Fwd(pairs.Snd)),
										BySets(legs[3], point[1], pulled[0])),
									Read(curve_etale_objects.PointDeterminedOnChart, curveFact).At(
										W,
										z,
										b.TermAs[etalePoint]("etale_point_image(g, x)"))))
							overQ := b.Have(
								"h carries x to Q: h pulls the centre back to the second ideal of Q, ζ after h being τ",
								"etale_point_image(h, x) = Q",
								By(
									ends[1],
									pts[1],
									data[1],
									legs[1],
									legs[2],
									legs[4],
									point[0],
									curve_etale_objects.EtaleMorphismKeepsOrders.Read(curveFact).At(V, h),
									b.Have(
										"the second ideal of the image of x is that of Q",
										"snd(etale_point_image(h, x)) = snd(Q)",
										Simp(Fwd(curve_etale_objects.EtalePointImageDef), Fwd(pairs.Snd)),
										BySets(legs[2], legs[4], point[1], carried, embeddingH[4], twisted, data[4])),
									Read(curve_etale_objects.PointDeterminedOnChart, curveFact).At(
										V,
										Q,
										b.TermAs[etalePoint]("etale_point_image(h, x)"))))
							b.Take(x)
							b.Show(
								"x is a closed point of the source over z and Q",
								By(point[0], overZ, overQ))
						}))))
		})

		return ctx.Theorem(headline, func(
			a *Argument,
			curveFact Fact,
			W, V *Expr[etaleChart],
			z, Q *Expr[etalePoint],
			given Fact,
		) {
			etale := curve_etale_objects.ReadEtaleBase(a, curveFact)
			parts := a.Conjuncts(
				given,
				"W is an object",
				"so is V",
				"z is a closed point of W",
				"Q is a closed point of V",
				"z and Q meet the base's first chart in one ideal",
				"and its second chart in one ideal")
			closedZ := a.Conjuncts(
				a.Unfolded(
					a.Unfolded(parts[2], curve_etale_objects.EtaleChartPointsDef), smooth_curve.CurveClosedPointDef),
				"the first ideal of z is the first chart ring of W or a maximal ideal of it",
				"the second ideal of z is the second chart ring of W or a maximal ideal of it",
				"they are not both the whole ring",
				"they span one ideal of the overlap ring",
				"which is proper when both are")
			closedQ := a.Conjuncts(
				a.Unfolded(
					a.Unfolded(parts[3], curve_etale_objects.EtaleChartPointsDef), smooth_curve.CurveClosedPointDef),
				"the first ideal of Q is the first chart ring of V or a maximal ideal of it",
				"the second ideal of Q is the second chart ring of V or a maximal ideal of it",
				"they are not both the whole ring",
				"they span one ideal of the overlap ring",
				"which is proper when both are")
			charts := a.Have(
				"the chart rings of W and V hold the base's charts",
				"«geometricChart0» ⊆ fst(W) ∧ "+
					"«geometricChart1» ⊆ fst(snd(W)) ∧ "+
					"«geometricChart0» ⊆ fst(V) ∧ "+
					"«geometricChart1» ⊆ fst(snd(V))",
				By(
					parts[0],
					parts[1],
					curve_etale_objects.PlaceChartRings.Read(curveFact).At(W),
					curve_etale_objects.PlaceChartRings.Read(curveFact).At(V)))
			base := a.Conjuncts(
				GroupPremises(curve_etale_objects.BaseChartsRegular.Read(curveFact)),
				"the closed constants are a subfield of the ambient field",
				"they are algebraically closed",
				"the base's first chart holds them",
				"so does its second chart",
				"the base's first chart is a Dedekind chart over them",
				"so is its second chart")
			ringsV := a.Conjuncts(
				a.Have(
					"the chart rings of V, subrings of the ambient field, are commutative rings",
					"comm_ring_on(restrict_ring(field_ring(«separableField»), fst(V))) ∧ "+
						"comm_ring_on(restrict_ring(field_ring(«separableField»), fst(snd(V))))",
					By(
						parts[1],
						curve_etale_objects.PlaceChartRings.Read(curveFact).At(V),
						comm_ring.SubringRingOn.Read(Read(field.RingOn, etale.Field)).At(a.TermAs[Set[A]]("fst(V)")),
						comm_ring.SubringRingOn.Read(Read(field.RingOn, etale.Field)).At(a.TermAs[Set[A]]("fst(snd(V))")))),
				"the first chart ring of V is a commutative ring",
				"so is its second")
			one := a.Have(
				"one lies in both charts of the base",
				"«separableField».one ∈ «geometricChart0» ∧ «separableField».one ∈ «geometricChart1»",
				BySets(base[0], base[2], base[3], field.SubfieldOne.At(etale.Separable, etale.ClosedConstants)))
			nonzeroQ := a.Conjuncts(
				GroupPremises(parts[1], parts[3], curve_etale_objects.PointIdealsNonzero.Read(curveFact).At(V, Q)),
				"the first ideal of Q is not zero",
				"the second ideal of Q is not zero")
			centred := a.Have(
				"on a chart where z lies a place O is centred at z "+
					"through the inclusion, and lifts to V centred at Q",
				"∃O:set(A). ∃τ:(A → A). "+
					"    O ∈ «places» ∧ "+
					"    «embed» ∈ «placeLifts»(O, W) ∧ "+
					"    τ ∈ «placeLifts»(O, V) ∧ "+
					"    (fst(z) ≠ fst(W) ∧ "+
					"        fst(Q) ≠ fst(V) ∧ "+
					"        fst(W) ⊆ O ∧ "+
					"        fst(z) = fst(W) ∩ «nonUnits»(«separableField», O) ∧ "+
					"        fst(Q) = preimage_on(fst(V), τ, «nonUnits»(«separableField», O)) ∨ "+
					"        snd(z) ≠ fst(snd(W)) ∧ "+
					"        snd(Q) ≠ fst(snd(V)) ∧ "+
					"        fst(snd(W)) ⊆ O ∧ "+
					"        snd(z) = fst(snd(W)) ∩ «nonUnits»(«separableField», O) ∧ "+
					"        snd(Q) = preimage_on(fst(snd(V)), τ, «nonUnits»(«separableField», O)))",
				Derive(func(b *Argument) {
					b.Cases(b.Term("fst(z) = fst(W)"))
					b.When(
						"z is not on the first chart, so it lies on the second",
						func(c *Argument, offFirst Fact) {
							onSecond := c.Have(
								"z lies on the second chart",
								"snd(z) ≠ fst(snd(W))",
								By(Normalized, offFirst, closedZ[2]))
							maximalZ := c.Have(
								"the second ideal of z is maximal",
								"maximal_ideal(restrict_ring(field_ring(«separableField»), fst(snd(W))), snd(z))",
								By(closedZ[1], onSecond))
							O, placed := c.ObtainAs[Set[A]](
								"a place O is centred at the second ideal of z, with "+
									"the inclusion of the function field of W as lift",
								"∃O:set(A). "+
									"    O ∈ «places» ∧ "+
									"    «embed» ∈ «placeLifts»(O, W) ∧ "+
									"    fst(snd(W)) ⊆ O ∧ "+
									"    snd(z) = fst(snd(W)) ∩ «nonUnits»(«separableField», O)",
								By(
									parts[0],
									maximalZ,
									Read(curve_etale_places.ChartIdealPlace, curveFact).At(
										W,
										c.TermAs[Set[A]]("fst(snd(W))"),
										c.TermAs[Set[A]]("snd(z)"))))
							place := c.Conjuncts(
								placed,
								"O is a place",
								"to which the inclusion of the function field of W lifts",
								"holding the second chart ring of W",
								"where its non-units are the second ideal of z")
							onChartQ := c.Have(
								"Q lies on the second chart too: its ideal there meets the "+
									"base's second chart, which holds one, where that of z does",
								"snd(Q) ≠ fst(snd(V))",
								BySets(
									parts[5],
									charts,
									one,
									maximalZ,
									ring_ideal.MaximalIdealProper.At(
										c.TermAs[RingOps[A]]("restrict_ring(field_ring(«separableField»), fst(snd(W)))"),
										c.TermAs[Set[A]]("snd(z)"))))
							maximalQ := c.Have(
								"so the second ideal of Q is maximal",
								"maximal_ideal(restrict_ring(field_ring(«separableField»), fst(snd(V))), snd(Q))",
								By(closedQ[1], onChartQ))
							τ, lifted := c.ObtainAs[Fun[A, A]](
								"O lifts to V centred at Q on the second chart",
								"∃τ:(A → A). "+
									"    τ ∈ «placeLifts»(O, V) ∧ "+
									"    image(τ, fst(snd(V))) ⊆ O ∧ "+
									"    (∀v:A. "+
									"        v ∈ fst(snd(V)) ⇒ "+
									"        (ring_unit(restrict_ring(field_ring(«separableField»), O), τ(v)) ⇔ v ∉ snd(Q)))",
								By(
									place[0],
									parts[1],
									maximalQ,
									ring_ideal.MaximalIsPrime.Read(ringsV[1]).At(c.TermAs[Set[A]]("snd(Q)")),
									nonzeroQ[1],
									c.Have(
										"O holds the base's second chart",
										"«geometricChart1» ⊆ O",
										BySets(charts, place[2])),
									c.Have(
										"on the base's second chart the units of O are what lies off the second ideal of Q",
										Statement{
											Binders: "∀u:A.",
											Hypotheses: []string{
												"u ∈ «geometricChart1»",
											},
											Conclusion: "ring_unit(restrict_ring(field_ring(«separableField»), O), u) ⇔ u ∉ snd(Q)",
										},
										BySets(place[2], place[3], charts, parts[5])),
									curve_etale_places.PlaceLiftAtChartIdeal.Read(curveFact).At(
										O,
										V,
										c.TermAs[Set[A]]("fst(snd(V))"),
										etale.Chart1,
										c.TermAs[Set[A]]("snd(Q)"))))
							twist := c.Conjuncts(
								lifted,
								"τ is a lift of O to V",
								"carrying the second chart ring of V into O",
								"where it sends to units exactly what lies off the second ideal of Q")
							c.Take(O)
							c.Take(τ)
							c.Show(
								"O is centred at z on the second chart, and τ at Q",
								By(
									place[0],
									place[1],
									twist[0],
									onSecond,
									onChartQ,
									place[2],
									place[3],
									c.Have(
										"τ pulls the non-units of O back to the second ideal of Q",
										"snd(Q) = preimage_on(fst(snd(V)), τ, «nonUnits»(«separableField», O))",
										BySets(
											twist[1],
											twist[2],
											maximalQ,
											ring_ideal.MaximalIdealIdeal.At(
												c.TermAs[RingOps[A]]("restrict_ring(field_ring(«separableField»), fst(snd(V)))"),
												c.TermAs[Set[A]]("snd(Q)")),
											ring_ideal.IdealSubset.At(
												c.TermAs[RingOps[A]]("restrict_ring(field_ring(«separableField»), fst(snd(V)))"),
												c.TermAs[Set[A]]("snd(Q)"))))))
						})
					b.Otherwise(
						"z lies on the first chart",
						func(c *Argument, onFirst Fact) {
							maximalZ := c.Have(
								"the first ideal of z is maximal",
								"maximal_ideal(restrict_ring(field_ring(«separableField»), fst(W)), fst(z))",
								By(closedZ[0], onFirst))
							O, placed := c.ObtainAs[Set[A]](
								"a place O is centred at the first ideal of z, with "+
									"the inclusion of the function field of W as lift",
								"∃O:set(A). "+
									"    O ∈ «places» ∧ "+
									"    «embed» ∈ «placeLifts»(O, W) ∧ "+
									"    fst(W) ⊆ O ∧ "+
									"    fst(z) = fst(W) ∩ «nonUnits»(«separableField», O)",
								By(
									parts[0],
									maximalZ,
									Read(curve_etale_places.ChartIdealPlace, curveFact).At(
										W,
										c.TermAs[Set[A]]("fst(W)"),
										c.TermAs[Set[A]]("fst(z)"))))
							place := c.Conjuncts(
								placed,
								"O is a place",
								"to which the inclusion of the function field of W lifts",
								"holding the first chart ring of W",
								"where its non-units are the first ideal of z")
							onChartQ := c.Have(
								"Q lies on the first chart too: its ideal there meets the "+
									"base's first chart, which holds one, where that of z does",
								"fst(Q) ≠ fst(V)",
								BySets(
									parts[4],
									charts,
									one,
									maximalZ,
									ring_ideal.MaximalIdealProper.At(
										c.TermAs[RingOps[A]]("restrict_ring(field_ring(«separableField»), fst(W))"),
										c.TermAs[Set[A]]("fst(z)"))))
							maximalQ := c.Have(
								"so the first ideal of Q is maximal",
								"maximal_ideal(restrict_ring(field_ring(«separableField»), fst(V)), fst(Q))",
								By(closedQ[0], onChartQ))
							τ, lifted := c.ObtainAs[Fun[A, A]](
								"O lifts to V centred at Q on the first chart",
								"∃τ:(A → A). "+
									"    τ ∈ «placeLifts»(O, V) ∧ "+
									"    image(τ, fst(V)) ⊆ O ∧ "+
									"    (∀v:A. "+
									"        v ∈ fst(V) ⇒ "+
									"        (ring_unit(restrict_ring(field_ring(«separableField»), O), τ(v)) ⇔ v ∉ fst(Q)))",
								By(
									place[0],
									parts[1],
									maximalQ,
									ring_ideal.MaximalIsPrime.Read(ringsV[0]).At(c.TermAs[Set[A]]("fst(Q)")),
									nonzeroQ[0],
									c.Have(
										"O holds the base's first chart",
										"«geometricChart0» ⊆ O",
										BySets(charts, place[2])),
									c.Have(
										"on the base's first chart the units of O are what lies off the first ideal of Q",
										Statement{
											Binders: "∀u:A.",
											Hypotheses: []string{
												"u ∈ «geometricChart0»",
											},
											Conclusion: "ring_unit(restrict_ring(field_ring(«separableField»), O), u) ⇔ u ∉ fst(Q)",
										},
										BySets(place[2], place[3], charts, parts[4])),
									curve_etale_places.PlaceLiftAtChartIdeal.Read(curveFact).At(
										O,
										V,
										c.TermAs[Set[A]]("fst(V)"),
										etale.Chart0,
										c.TermAs[Set[A]]("fst(Q)"))))
							twist := c.Conjuncts(
								lifted,
								"τ is a lift of O to V",
								"carrying the first chart ring of V into O",
								"where it sends to units exactly what lies off the first ideal of Q")
							c.Take(O)
							c.Take(τ)
							c.Show(
								"O is centred at z on the first chart, and τ at Q",
								By(
									place[0],
									place[1],
									twist[0],
									onFirst,
									onChartQ,
									place[2],
									place[3],
									c.Have(
										"τ pulls the non-units of O back to the first ideal of Q",
										"fst(Q) = preimage_on(fst(V), τ, «nonUnits»(«separableField», O))",
										BySets(
											twist[1],
											twist[2],
											maximalQ,
											ring_ideal.MaximalIdealIdeal.At(
												c.TermAs[RingOps[A]]("restrict_ring(field_ring(«separableField»), fst(V))"),
												c.TermAs[Set[A]]("fst(Q)")),
											ring_ideal.IdealSubset.At(
												c.TermAs[RingOps[A]]("restrict_ring(field_ring(«separableField»), fst(V))"),
												c.TermAs[Set[A]]("fst(Q)"))))))
						})
				}))
			O, τ, data := a.Unpack2As[Set[A], Fun[A, A]](centred, "O", "τ")
			place := a.Conjuncts(
				data,
				"O is a place",
				"the inclusion of the function field of W lifts it to W",
				"τ lifts it to V",
				"O, the inclusion and τ are centred at z and Q on one chart")
			g, h, ζ, spanned := a.Unpack3As[etaleArrow, etaleArrow, Fun[A, A]](
				GroupPremises(
					place[0],
					parts[0],
					parts[1],
					place[1],
					place[2],
					curve_etale_places.PlaceLiftsSpan.Read(curveFact).At(O, W, V, a.TermAs[Fun[A, A]]("«embed»"), τ)),
				"g",
				"h",
				"ζ")
			span := a.Have(
				"g and h are morphisms from one object to W and V, and ζ a "+
					"lift of O to it that they carry to the inclusion and to τ",
				"g ∈ «etaleSite».morphisms ∧ "+
					"h ∈ «etaleSite».morphisms ∧ "+
					"g.source = h.source ∧ "+
					"g.target = W ∧ "+
					"h.target = V ∧ "+
					"ζ ∈ «placeLifts»(O, g.source) ∧ "+
					"ζ ∘ g.map = «embed» ∧ "+
					"ζ ∘ h.map = τ",
				By(
					a.Simplified(spanned, Fwd(site_points.SitePointSpanDef)),
					curve_etale_objects.EtaleCategoryOperations))
			x, over := a.UnpackAs[etalePoint](
				GroupPremises(
					place[0],
					parts[0],
					parts[1],
					parts[2],
					parts[3],
					place[3],
					span,
					Read(centreOverBoth, curveFact).At(O, W, V, τ, z, Q, g, h, ζ)),
				"x")
			a.Take(g)
			a.Take(h)
			a.Take(x)
			a.Show(
				"g and h carry the closed point x of their source to z and Q",
				By(span, over))
		})
	}),
	Reading: "The object is a connected component of the fibre product of W and V " +
		"over the curve, the one that holds the pair of points; the site has no fibre " +
		"products of its own. The two points are asked to lie over one point of the base " +
		"through their ideals in the base's two charts, and nothing else relates W and V.",
})}

// MorphismDeterminedAtPoint — two morphisms between the same objects of the étale site that carry one closed point to the same point are equal: on a chart where the point is proper its ideal is a nonzero prime with the closed constants as residues, both maps pull it back to one set, so by the rigidity of a standard étale tower at a rational ideal they agree on that chart ring of the target, and so everywhere.
var MorphismDeterminedAtPoint = morphismDeterminedAtPointThm{family.Add(registry.ProofEntry{
	Name: "MorphismDeterminedAtPoint",
	Key:  "prop_aad702a36cf162ac",
	Build: family.Theorem(Statement{
		Binders: "∀X:geometric_curve_on(A). " +
			"∀f g:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A). " +
			"∀y:prod(set(A), set(A)).",
		Hypotheses: []string{
			"f ∈ «etaleSite».morphisms",
			"g ∈ «etaleSite».morphisms",
			"f.source = g.source",
			"f.target = g.target",
			"y ∈ etale_chart_points(«separableField», f.source)",
			"etale_point_image(f, y) = etale_point_image(g, y)",
		},
		Conclusion: "f = g",
	}, func(
		a *Argument,
		curveFact Fact,
		f, g *Expr[etaleArrow],
		y *Expr[etalePoint],
		given Fact,
	) {
		etale := curve_etale_objects.ReadEtaleBase(a, curveFact)
		site, t, constants := etale.Separable, etale.Coordinate, etale.ClosedConstants
		chart0, chart1 := etale.Chart0, etale.Chart1
		source := a.TermAs[etaleChart]("f.source")
		target := a.TermAs[etaleChart]("f.target")
		sourceField := a.TermAs[Set[A]]("etale_chart_field(«separableField», f.source)")
		targetField := a.TermAs[Set[A]]("etale_chart_field(«separableField», f.target)")
		fMap := a.TermAs[Fun[A, A]]("f.map")
		gMap := a.TermAs[Fun[A, A]]("g.map")
		parts := a.Conjuncts(
			given,
			"f is a morphism",
			"g is a morphism",
			"they have one source",
			"they have one target",
			"y is a closed point of the source",
			"f and g carry y to one point")
		arrows := a.Conjuncts(
			a.Have(
				"f has objects as ends, and f and g have embeddings between them as maps",
				"f.source ∈ «etaleSite».objects ∧ "+
					"f.target ∈ «etaleSite».objects ∧ "+
					"etale_chart_embedding(«separableField», "+
					"    «geometricChart0», "+
					"    «geometricChart1», "+
					"    f.source, "+
					"    f.target, "+
					"    f.map) ∧ "+
					"etale_chart_embedding(«separableField», "+
					"    «geometricChart0», "+
					"    «geometricChart1», "+
					"    f.source, "+
					"    f.target, "+
					"    g.map)",
				By(
					parts[0],
					parts[1],
					parts[2],
					parts[3],
					curve_etale_objects.EtaleCategoryMorphismIff.At(site, t, chart0, chart1, f),
					curve_etale_objects.EtaleCategoryMorphismIff.At(site, t, chart0, chart1, g))),
			"the source is an object",
			"the target is an object",
			"the map of f is an embedding",
			"so is the map of g")
		fParts := a.Conjuncts(
			a.Unfolded(arrows[2], curve_etale_objects.EtaleChartEmbeddingDef),
			"the map of f is zero off the function field of the target",
			"it is a ring homomorphism into the function field of the source",
			"it fixes the base's charts",
			"it carries the first chart ring of the target into that of the source",
			"it carries the second chart ring of the target into that of the source")
		gParts := a.Conjuncts(
			a.Unfolded(arrows[3], curve_etale_objects.EtaleChartEmbeddingDef),
			"the map of g is zero off the function field of the target",
			"it is a ring homomorphism into the function field of the source",
			"it fixes the base's charts",
			"it carries the first chart ring of the target into that of the source",
			"it carries the second chart ring of the target into that of the source")
		targetRings := a.Conjuncts(
			GroupPremises(arrows[1], curve_etale_objects.PlaceChartRings.Read(curveFact).At(target)),
			"the ambient field is a field",
			"the first chart ring of the target is a subring",
			"its second chart ring is a subring",
			"its overlap ring is a subring",
			"its first chart ring holds the base's first chart",
			"its second chart ring holds the base's second chart",
			"its first chart ring lies in its overlap ring",
			"its second chart ring lies in its overlap ring",
			"t lies in its first chart ring",
			"the inverse of t lies in its second chart ring",
			"the two are inverse to one another",
			"its overlap ring is its first chart ring with t inverted",
			"its overlap ring is its second chart ring with the inverse of t inverted",
			"its function field is a subfield of the ambient field",
			"its function field holds its overlap ring")
		sourceRings := a.Conjuncts(
			GroupPremises(arrows[0], curve_etale_objects.PlaceChartRings.Read(curveFact).At(source)),
			"the ambient field is a field",
			"the first chart ring of the source is a subring",
			"its second chart ring is a subring",
			"its overlap ring is a subring",
			"its first chart ring holds the base's first chart",
			"its second chart ring holds the base's second chart",
			"its first chart ring lies in its overlap ring",
			"its second chart ring lies in its overlap ring",
			"t lies in its first chart ring",
			"the inverse of t lies in its second chart ring",
			"the two are inverse to one another",
			"its overlap ring is its first chart ring with t inverted",
			"its overlap ring is its second chart ring with the inverse of t inverted",
			"its function field is a subfield of the ambient field",
			"its function field holds its overlap ring")
		towers := a.Conjuncts(
			a.Unfolded(
				a.Have(
					"the target is a chart pair over the base",
					"etale_chart_pair(«separableField», X.coordinate, «geometricChart0», «geometricChart1», f.target)",
					By(arrows[1], curve_etale_objects.EtaleCategoryObjectIff.At(site, t, chart0, chart1, target))),
				curve_etale_objects.EtaleChartPairDef),
			"its overlap ring lies in the ambient field",
			"it is biaffine at t",
			"its first chart ring is a tower of standard étale extensions of the base's first chart",
			"its second chart ring is one of the base's second chart")
		base := a.Conjuncts(
			GroupPremises(curve_etale_objects.BaseChartsRegular.Read(curveFact)),
			"the closed constants are a subfield of the ambient field",
			"they are algebraically closed",
			"the base's first chart holds them",
			"so does its second chart",
			"the base's first chart is a Dedekind chart over them",
			"so is its second chart")
		fixed := a.Conjuncts(
			a.Have(
				"both maps fix each chart of the base",
				"(∀z:A. z ∈ «geometricChart0» ⇒ f.map(z) = z ∧ g.map(z) = z) ∧ "+
					"(∀z:A. z ∈ «geometricChart1» ⇒ f.map(z) = z ∧ g.map(z) = z)",
				BySets(fParts[2], gParts[2])),
			"both maps fix the base's first chart",
			"and its second")
		inField := a.Have(
			"the chart rings of the target lie in its function field",
			"fst(f.target) ⊆ etale_chart_field(«separableField», f.target) ∧ "+
				"fst(snd(f.target)) ⊆ etale_chart_field(«separableField», f.target)",
			BySets(targetRings[6], targetRings[7], targetRings[14]))
		closed := a.Conjuncts(
			a.Have(
				"y is a closed point of the chart rings of the source",
				"(fst(y) = fst(f.source) ∨ "+
					"    maximal_ideal(restrict_ring(field_ring(«separableField»), fst(f.source)), fst(y))) ∧ "+
					"(snd(y) = fst(snd(f.source)) ∨ "+
					"    maximal_ideal(restrict_ring(field_ring(«separableField»), fst(snd(f.source))), snd(y))) ∧ "+
					"(fst(y) ≠ fst(f.source) ∨ snd(y) ≠ fst(snd(f.source)))",
				By(a.Unfolded(
					a.Unfolded(parts[4], curve_etale_objects.EtaleChartPointsDef), smooth_curve.CurveClosedPointDef))),
			"on the first chart ring of the source y is the whole ring or a maximal ideal",
			"and on the second",
			"it is proper on one of them")
		nonzero := a.Have(
			"neither ideal of y is zero",
			"fst(y) ≠ {«separableField».zero} ∧ snd(y) ≠ {«separableField».zero}",
			By(GroupPremises(
				arrows[0], parts[4], curve_etale_objects.PointIdealsNonzero.Read(curveFact).At(source, y))))
		preimages := a.Conjuncts(
			a.Simplified(
				parts[5],
				Fwd(curve_etale_objects.EtalePointImageDef),
				Fwd(pairs.PairEq),
				Rev(parts[3])),
			"f and g pull the first ideal of y back to one set",
			"and the second")
		agreeing := a.Have(
			"so f and g agree on a chart ring of their target",
			"(∀x:A. x ∈ fst(f.target) ⇒ f.map(x) = g.map(x)) ∨ "+
				"(∀x:A. x ∈ fst(snd(f.target)) ⇒ f.map(x) = g.map(x))",
			closed[2].SplitDisj(
				LeftHolds(
					"y is proper on the first chart ring of the source",
					Given(func(b *Argument, proper Fact) {
						ideal := b.TermAs[Set[A]]("fst(y)")
						commutative := b.Have(
							"the first chart ring of the source is a commutative ring",
							"comm_ring_on(restrict_ring(field_ring(«separableField»), fst(f.source)))",
							By(
								sourceRings[1],
								comm_ring.SubringRingOn.Read(Read(field.RingOn, sourceRings[0])).At(
									b.TermAs[Set[A]]("fst(f.source)"))))
						rational := b.Have(
							"the first ideal of y is a nonzero maximal ideal there, so its residues are the closed constants",
							"rational_ideal(field_ring(«separableField»), "+
								"    algebraic_elements(X.ambient, X.constants), "+
								"    fst(f.source), "+
								"    fst(y))",
							By(
								closed[0],
								proper,
								nonzero,
								ring_ideal.MaximalIsPrime.Read(commutative).At(ideal),
								GroupPremises(arrows[0], curve_etale_objects.ChartPrimeResidues.Read(curveFact).At(source, ideal))))
						first := b.Have(
							"so f and g, fixing the base's first chart, agree on the tower over it",
							"∀x:A. x ∈ fst(f.target) ⇒ f.map(x) = g.map(x)",
							Derive(func(c *Argument) {
								x := c.FixAs[A]("x")
								inChart := c.Assume()
								c.Show(
									"by rigidity at the rational ideal of y",
									By(
										base[0],
										targetRings[13],
										sourceRings[13],
										towers[2],
										base[2],
										inField,
										fParts[1],
										gParts[1],
										fixed[0],
										sourceRings[1],
										fParts[3],
										gParts[3],
										rational,
										preimages[0],
										inChart,
										etale_algebra.StandardEtaleTowerRationalRigid.Read(targetRings[0]).At(
											constants,
											chart0,
											c.TermAs[Set[A]]("fst(f.target)"),
											targetField,
											sourceField,
											c.TermAs[Set[A]]("fst(f.source)"),
											ideal,
											fMap,
											gMap,
											x)))
							}))
						b.Show(
							"they agree on the first chart ring",
							By(first))
					})),
				RightHolds(
					"y is proper on the second chart ring of the source",
					Given(func(b *Argument, proper Fact) {
						ideal := b.TermAs[Set[A]]("snd(y)")
						commutative := b.Have(
							"the second chart ring of the source is a commutative ring",
							"comm_ring_on(restrict_ring(field_ring(«separableField»), fst(snd(f.source))))",
							By(
								sourceRings[2],
								comm_ring.SubringRingOn.Read(Read(field.RingOn, sourceRings[0])).At(
									b.TermAs[Set[A]]("fst(snd(f.source))"))))
						rational := b.Have(
							"the second ideal of y is a nonzero maximal ideal there, so its residues are the closed constants",
							"rational_ideal(field_ring(«separableField»), "+
								"    algebraic_elements(X.ambient, X.constants), "+
								"    fst(snd(f.source)), "+
								"    snd(y))",
							By(
								closed[1],
								proper,
								nonzero,
								ring_ideal.MaximalIsPrime.Read(commutative).At(ideal),
								GroupPremises(arrows[0], curve_etale_objects.ChartPrimeResidues.Read(curveFact).At(source, ideal))))
						second := b.Have(
							"so f and g, fixing the base's second chart, agree on the tower over it",
							"∀x:A. x ∈ fst(snd(f.target)) ⇒ f.map(x) = g.map(x)",
							Derive(func(c *Argument) {
								x := c.FixAs[A]("x")
								inChart := c.Assume()
								c.Show(
									"by rigidity at the rational ideal of y",
									By(
										base[0],
										targetRings[13],
										sourceRings[13],
										towers[3],
										base[3],
										inField,
										fParts[1],
										gParts[1],
										fixed[1],
										sourceRings[2],
										fParts[4],
										gParts[4],
										rational,
										preimages[1],
										inChart,
										etale_algebra.StandardEtaleTowerRationalRigid.Read(targetRings[0]).At(
											constants,
											chart1,
											c.TermAs[Set[A]]("fst(snd(f.target))"),
											targetField,
											sourceField,
											c.TermAs[Set[A]]("fst(snd(f.source))"),
											ideal,
											fMap,
											gMap,
											x)))
							}))
						b.Show(
							"they agree on the second chart ring",
							By(second))
					}))))
		a.Show(
			"so they are equal",
			By(
				parts[0],
				parts[1],
				parts[2],
				parts[3],
				agreeing,
				GroupPremises(curve_etale_objects.EtaleMorphismsAgreeOnChart.Read(curveFact).At(f, g))))
	}),
	Reading: "This is the rigidity of morphisms into an étale scheme from a connected " +
		"one, at a point whose residue field is algebraically closed. No object under the " +
		"two morphisms is named: every morphism of the site is one over the curve.",
})}
