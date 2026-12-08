// Two tuples of common refinements of the étale site of the geometric curve
// that one tuple factors into are linked: the factor into the second tuple
// passes through the factor into the first, along a morphism between the
// objects they live over, and the first tuple is then the pullback of the
// second along that morphism.

package curve_etale_site

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_element"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_automorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/symmetric_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/category/category"
	"github.com/euc-ai/xugo/library/proofs/category/site/cech/cech_complex"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/curve/curve_etale_objects"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/curve/curve_etale_places"
	"github.com/euc-ai/xugo/library/proofs/scheme/smooth_curve"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/registry"
)

// etaleOverlapPullThrough — when a tuple c is the pullback of a tuple d along h and of a tuple e along l, and l is a morphism n from the object d lives over to that of e followed by h, then d is the pullback of e along n: each leg of d and the leg of e after n agree once followed by h, whose map is a lift of the generic point and so tells morphisms apart.
var etaleOverlapPullThrough = etaleOverlapPullThroughThm{family.Add(registry.ProofEntry{
	Name: "etaleOverlapPullThrough",
	Key:  "prop_ed3d226a9131f846",
	Build: family.Theorem(Statement{
		Binders: "∀X:geometric_curve_on(A). " +
			"∀S:set(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A)). " +
			"∀p:num. " +
			"∀c d e:prod(num, " +
			"        num → " +
			"        prod(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A), " +
			"            morphism_triple(prod(set(A), prod(set(A), set(A))), A → A))). " +
			"∀h l n:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A).",
		Hypotheses: []string{
			"c ∈ overlap_tuples(«etaleSite», S, p)",
			"d ∈ overlap_tuples(«etaleSite», S, p)",
			"e ∈ overlap_tuples(«etaleSite», S, p)",
			"«factor»(c, d, h)",
			"«factor»(c, e, l)",
			"n ∈ «etaleSite».morphisms",
			"«etaleSite».source(n) = «W»(d)",
			"«etaleSite».target(n) = «W»(e)",
			"«etaleSite».compose(n, h) = l",
		},
		Conclusion: "d = overlap_pull(«etaleSite», e, n)",
	}, func(
		a *Argument,
		x Fact,
		S *Expr[Set[etaleArrow]],
		p *Expr[Nat],
		c, d, e *Expr[etaleOverlap],
		h, l, n *Expr[etaleArrow],
		cTuple, dTuple, eTuple, hFactor, lFactor, arrow, from, to, through Fact,
	) {
		curveX := smooth_curve.ReadGeometricCurve(a, x)
		M, t := curveX.Ambient, curveX.Coordinate
		site := a.TermAs[FieldOps[A]]("«separableField»")
		chart0 := a.TermAs[Set[A]]("«geometricChart0»")
		chart1 := a.TermAs[Set[A]]("«geometricChart1»")
		C := a.TermAs[category.CategoryOps[etaleChart, etaleArrow]]("«etaleSite»")
		over := a.TermAs[etaleChart]("«W»(d)")
		siteField := a.Have(
			"the ambient field of the site is a field",
			"field_on(«separableField»)",
			By(M, curve_etale_objects.SeparableFieldOn.Read(x)))
		cat := a.Have(
			"the site is a category",
			"category(«etaleSite»)",
			By(M, curve_etale_objects.EtaleSiteCategory.Read(x)))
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
			"it ends at the object e lives over",
			"c is the pullback of e along l")
		hLift := a.Have(
			"the map of h is a lift of the generic point to the object d lives over",
			"h.map ∈ «placeLifts»(«separableField».carrier, «W»(d))",
			By(
				siteField,
				hParts[0],
				hParts[2],
				curve_etale_objects.EtaleCategoryOperations.At(site, t, chart0, chart1, h, h, over),
				curve_etale_objects.EtaleArrowLift.At(site, t, chart0, chart1, h)))
		lMap := a.Have(
			"the map of l is the map of n followed by that of h",
			"l.map = h.map ∘ n.map",
			through.RwRev(),
			Simp(Fwd(curve_etale_objects.EtaleCategoryOperations)),
			Basic())
		legs := a.Have(
			"each leg of d is the leg of e followed by n",
			Statement{
				Binders:    "∀j:num.",
				Hypotheses: []string{"j ≤ p"},
				Conclusion: "fst(snd(d, j)) = fst(snd(e, j)) ∧ «leg»(d, j) = «etaleSite».compose(«leg»(e, j), n)",
			},
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				bound := b.Assume()
				legD := b.TermAs[etaleArrow]("«leg»(d, j)")
				legE := b.TermAs[etaleArrow]("«leg»(e, j)")
				throughE := b.TermAs[etaleArrow]("«etaleSite».compose(«leg»(e, j), n)")
				viaH := b.Conjuncts(
					GroupPremises(
						cTuple,
						dTuple,
						hParts[3],
						bound,
						curve_etale_objects.EtaleOverlapPullLegs.At(site, t, chart0, chart1, S, p, c, d, h, j)),
					"c and d have the j-th member",
					"the j-th leg of c starts where h does",
					"and ends where that of d does",
					"its map is that of h after that of the leg of d")
				viaL := b.Conjuncts(
					GroupPremises(
						cTuple,
						eTuple,
						lParts[3],
						bound,
						curve_etale_objects.EtaleOverlapPullLegs.At(site, t, chart0, chart1, S, p, c, e, l, j)),
					"c and e have the j-th member",
					"the j-th leg of c starts where l does",
					"and ends where that of e does",
					"its map is that of l after that of the leg of e")
				legsOf := b.Have(
					"the j-th legs of d and of e are morphisms from the "+
						"objects d and e live over to the source of the j-th member",
					"«leg»(d, j) ∈ «etaleSite».morphisms ∧ "+
						"«leg»(d, j).source = «W»(d) ∧ "+
						"«leg»(d, j).target = fst(snd(d, j)).source ∧ "+
						"«leg»(e, j) ∈ «etaleSite».morphisms ∧ "+
						"«etaleSite».target(n) = «etaleSite».source(«leg»(e, j)) ∧ "+
						"«leg»(e, j).target = fst(snd(e, j)).source",
					By(
						dTuple,
						eTuple,
						bound,
						to,
						curve_etale_objects.EtaleOverlapLegs.At(site, t, chart0, chart1, S, p, d, j),
						curve_etale_objects.EtaleOverlapLegs.At(site, t, chart0, chart1, S, p, e, j),
						curve_etale_objects.EtaleCategoryOperations.At(site, t, chart0, chart1, legE, legE, over)))
				composite := b.Have(
					"the leg of e after n is a morphism",
					"«etaleSite».compose(«leg»(e, j), n) ∈ «etaleSite».morphisms",
					By(legsOf, arrow, category.CompositeMorphism.Read(cat).AsFact().At(n, legE)))
				ends := b.Have(
					"it runs from the object d lives over to the source of the j-th member, as the leg of d does",
					"«leg»(d, j).source = «etaleSite».compose(«leg»(e, j), n).source ∧ "+
						"«leg»(d, j).target = «etaleSite».compose(«leg»(e, j), n).target",
					Simp(Fwd(curve_etale_objects.EtaleCategoryOperations)),
					By(
						legsOf,
						viaH[0],
						viaL[0],
						from,
						curve_etale_objects.EtaleCategoryOperations.At(site, t, chart0, chart1, n, n, over)))
				afterH := b.Have(
					"followed by h, both give the leg of c",
					"h.map ∘ «leg»(d, j).map = h.map ∘ «etaleSite».compose(«leg»(e, j), n).map",
					Simp(Fwd(curve_etale_objects.EtaleCategoryOperations)),
					By(
						viaH[3],
						viaL[3],
						lMap,
						functions.ComposeAssoc.At(
							b.TermAs[Fun[A, A]]("h.map"),
							b.TermAs[Fun[A, A]]("n.map"),
							b.TermAs[Fun[A, A]]("«leg»(e, j).map"))))
				b.Show(
					"a lift of the generic point tells apart morphisms with the same ends",
					By(
						M,
						viaH[0],
						viaL[0],
						legsOf,
						composite,
						ends,
						hLift,
						afterH,
						curve_etale_places.PlaceLiftFaithful.Read(x).At(
							a.TermAs[Set[A]]("«separableField».carrier"),
							legD,
							throughE,
							b.TermAs[Fun[A, A]]("h.map"))))
			}))
		a.Show(
			"so d is the pullback of e along n",
			By(dTuple, eTuple, legs, cech_complex.OverlapPullIff.At(C, S, p, d, e, n)))
	}),
})}

// etaleOverlapFactorThrough — when a tuple c is the pullback of a tuple d along h and of a generated tuple e along l, then l passes through h: it is a morphism n from the object d lives over to that of e followed by h. The map of h agrees on the function field of its target with an automorphism q of the ambient field; the map of n is that of l followed by the inverse of q, which carries the chart rings of the object e lives over, generated by the base's charts and the images of the legs of e, into those of the object d lives over, each leg of e followed by l being the leg of d followed by h.
var etaleOverlapFactorThrough = etaleOverlapFactorThroughThm{family.Add(registry.ProofEntry{
	Name: "etaleOverlapFactorThrough",
	Key:  "prop_b89b8322a4fa895b",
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
		Conclusion: "∃n:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A). " +
			"    n ∈ «etaleSite».morphisms ∧ " +
			"    «etaleSite».source(n) = «W»(d) ∧ " +
			"    «etaleSite».target(n) = «W»(e) ∧ " +
			"    «etaleSite».compose(n, h) = l",
	}, func(
		a *Argument,
		curveFact Fact,
		S *Expr[Set[etaleArrow]],
		p *Expr[Nat],
		c, d, e *Expr[etaleOverlap],
		h, l *Expr[etaleArrow],
		cTuple, dTuple, eTuple, generated, hFactor, lFactor Fact,
	) {
		curveX := smooth_curve.ReadGeometricCurve(a, curveFact)
		M, t := curveX.Ambient, curveX.Coordinate
		site := a.TermAs[FieldOps[A]]("«separableField»")
		ringSite := a.TermAs[RingOps[A]]("field_ring(«separableField»)")
		chart0 := a.TermAs[Set[A]]("«geometricChart0»")
		chart1 := a.TermAs[Set[A]]("«geometricChart1»")
		overD := a.TermAs[etaleChart]("«W»(d)")
		overE := a.TermAs[etaleChart]("«W»(e)")
		fieldE := a.TermAs[Set[A]]("etale_chart_field(«separableField», «W»(e))")
		ringE := a.TermAs[RingOps[A]](
			"restrict_ring(field_ring(«separableField»), etale_chart_field(«separableField», «W»(e)))")
		zeroSite := a.TermAs[A]("«separableField».zero")
		hMap := a.TermAs[Fun[A, A]]("h.map")
		lMap := a.TermAs[Fun[A, A]]("l.map")
		ambientField := a.Have(
			"the ambient field of the site is a field, the separable closure a subfield of M",
			"field_on(«separableField») ∧ subfield(X.ambient, separable_closure(X.ambient, «geometricField»))",
			By(M, curve_etale_objects.SeparableFieldOn.Read(curveFact)))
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
			"it ends at the object e lives over",
			"c is the pullback of e along l")
		ends := a.Conjuncts(
			a.Have(
				"h and l start at the object c lives over and end at the objects d and "+
					"e live over, and their maps are lifts of the generic point to those",
				"«W»(d) ∈ «etaleSite».objects ∧ "+
					"«W»(e) ∈ «etaleSite».objects ∧ "+
					"h.source = l.source ∧ "+
					"h.target = «W»(d) ∧ "+
					"l.target = «W»(e) ∧ "+
					"h.map ∈ «placeLifts»(«separableField».carrier, «W»(d)) ∧ "+
					"l.map ∈ «placeLifts»(«separableField».carrier, «W»(e))",
				By(
					ambientField,
					hParts[0],
					hParts[1],
					hParts[2],
					lParts[0],
					lParts[1],
					lParts[2],
					curve_etale_objects.EtaleCategoryOperations.At(site, t, chart0, chart1, h, h, overD),
					curve_etale_objects.EtaleCategoryOperations.At(site, t, chart0, chart1, l, l, overE),
					curve_etale_objects.EtaleCategoryMorphismIff.At(site, t, chart0, chart1, h),
					curve_etale_objects.EtaleCategoryMorphismIff.At(site, t, chart0, chart1, l),
					curve_etale_objects.EtaleArrowLift.At(site, t, chart0, chart1, h),
					curve_etale_objects.EtaleArrowLift.At(site, t, chart0, chart1, l))),
			"the object d lives over is an object",
			"so is the object e lives over",
			"h and l start at one object",
			"h ends at the object d lives over",
			"l ends at the object e lives over",
			"the map of h is a lift to the object d lives over",
			"the map of l is a lift to the object e lives over")
		hLift := a.Conjuncts(
			a.Unfolded(ends[5], curve_etale_objects.EtalePlaceLiftsDef),
			"the map of h is zero off the function field of the object d lives over",
			"it is a ring homomorphism into the ambient field",
			"it fixes the base's charts",
			"it carries a chart ring into the ambient field")
		lLift := a.Conjuncts(
			a.Unfolded(ends[6], curve_etale_objects.EtalePlaceLiftsDef),
			"the map of l is zero off the function field of the object e lives over",
			"it is a ring homomorphism into the ambient field",
			"it fixes the base's charts",
			"it carries a chart ring into the ambient field")
		rings := a.Have(
			"the base's charts lie in the chart rings of W(d) and in both function "+
				"fields, and the chart rings of W(d) are subrings of the ambient field",
			"«geometricChart0» ∪ «geometricChart1» ⊆ etale_chart_field(«separableField», «W»(d)) ∧ "+
				"«geometricChart0» ∪ «geometricChart1» ⊆ etale_chart_field(«separableField», «W»(e)) ∧ "+
				"subring(field_ring(«separableField»), fst(«W»(d))) ∧ "+
				"subring(field_ring(«separableField»), fst(snd(«W»(d)))) ∧ "+
				"fst(«W»(d)) ∪ fst(snd(«W»(d))) ⊆ «separableField».carrier ∧ "+
				"«geometricChart0» ⊆ fst(«W»(d)) ∧ "+
				"«geometricChart1» ⊆ fst(snd(«W»(d))) ∧ "+
				"etale_chart_field(«separableField», «W»(e)) ⊆ «separableField».carrier",
			BySets(
				M,
				ends[0],
				ends[1],
				curve_etale_objects.PlaceChartRings.Read(curveFact).At(overD),
				curve_etale_objects.PlaceChartRings.Read(curveFact).At(overE),
				field.SubfieldSubset.At(site, fieldE),
				comm_ring.SubringSubset.At(ringSite, a.TermAs[Set[A]]("fst(«W»(d))")),
				comm_ring.SubringSubset.At(ringSite, a.TermAs[Set[A]]("fst(snd(«W»(d)))"))))
		q, automorphism := a.ObtainAs[Permutation[A]](
			"the map of h agrees on the function field of its "+
				"target with an automorphism q of the ambient field",
			"∃q:permutation(A). "+
				"    q ∈ "+
				"    field_automorphisms(X.ambient, "+
				"        «geometricField», "+
				"        separable_closure(X.ambient, «geometricField»)) ∧ "+
				"    (∀x:A. x ∈ etale_chart_field(«separableField», «W»(d)) ⇒ permutation_map(q, x) = h.map(x))",
			By(M, ends[0], ends[5], curve_etale_places.GenericLiftAutomorphism.Read(curveFact).At(overD, hMap)))
		qParts := a.Conjuncts(
			automorphism,
			"q is an automorphism of the ambient field over the geometric function field",
			"it agrees with the map of h on the function field of the object d lives over")
		qInverse := a.TermAs[Fun[A, A]]("permutation_map(permutation_inverse(q))")
		homs := a.Have(
			"q and its inverse are ring endomorphisms of the ambient field",
			"ring_homomorphism(field_ring(«separableField»), "+
				"    field_ring(«separableField»), "+
				"    permutation_map(q)) ∧ "+
				"ring_homomorphism(field_ring(«separableField»), "+
				"    field_ring(«separableField»), "+
				"    permutation_map(permutation_inverse(q)))",
			By(
				ambientField,
				qParts[0],
				field_automorphism.AutomorphismRingIsomorphism.Read(M).At(
					a.TermAs[Set[A]]("«geometricField»"),
					a.TermAs[Set[A]]("separable_closure(X.ambient, «geometricField»)"),
					q),
				ring_homomorphism.AutomorphismHomomorphisms.At(ringSite, q)))
		inverseFixes := a.Have(
			"the inverse of q fixes the base's charts, which q fixes as the map of h does",
			"∀x:A. x ∈ «geometricChart0» ∪ «geometricChart1» ⇒ permutation_map(permutation_inverse(q), x) = x",
			Derive(func(b *Argument) {
				x := b.FixAs[A]("x")
				member := b.Assume()
				inField := b.Have(
					"x lies in the function field of the object d lives over",
					"x ∈ etale_chart_field(«separableField», «W»(d))",
					BySets(member, rings))
				b.Show(
					"the inverse of q undoes q",
					By(member, inField, qParts[1], hLift[2], symmetric_group.MapInverse.At(q, x)))
			}))
		ι, ιDef := a.LetAs[Fun[A, A]](
			"ι",
			"normalize_on(etale_chart_field(«separableField», «W»(e)), "+
				"    «separableField».zero, "+
				"    λx:A. permutation_map(permutation_inverse(q), l.map(x)))")
		composed := a.TermAs[Fun[A, A]]("λx:A. permutation_map(permutation_inverse(q), l.map(x))")
		ιHom := a.Have(
			"ι, the map of l followed by the inverse of q, is a ring homomorphism "+
				"of the function field of W(e) into the ambient field, zero off it",
			"ring_homomorphism( "+
				"    restrict_ring(field_ring(«separableField»), etale_chart_field(«separableField», «W»(e))), "+
				"    field_ring(«separableField»), "+
				"    ι) ∧ "+
				"ι = normalize_on(etale_chart_field(«separableField», «W»(e)), «separableField».zero, ι)",
			By(
				ιDef,
				lLift[1],
				homs,
				ring_homomorphism.RingHomCompose.At(ringE, ringSite, ringSite, lMap, qInverse),
				ring_homomorphism.RingHomNormalize.At(ringE, ringSite, zeroSite, composed),
				functions.NormalizeOnIdempotent.At(fieldE, zeroSite, composed)))
		values := a.Have(
			"on the function field of the object e lives over, ι is the map of l followed by the inverse of q",
			Statement{
				Binders:    "∀x:A.",
				Hypotheses: []string{"x ∈ etale_chart_field(«separableField», «W»(e))"},
				Conclusion: "ι(x) = permutation_map(permutation_inverse(q), l.map(x))",
			},
			Derive(func(b *Argument) {
				x := b.FixAs[A]("x")
				member := b.Assume()
				b.Show(
					"inside the field the normalized map is the map",
					By(member, ιDef, functions.NormalizeOnIn.At(fieldE, zeroSite, composed, x)))
			}))
		ιFixes := a.Have(
			"ι fixes the base's charts, which l and the inverse of q fix",
			"∀x:A. x ∈ «geometricChart0» ∪ «geometricChart1» ⇒ ι(x) = x",
			Derive(func(b *Argument) {
				x := b.FixAs[A]("x")
				member := b.Assume()
				inField := b.Have(
					"x lies in the function field of the object e lives over",
					"x ∈ etale_chart_field(«separableField», «W»(e))",
					BySets(member, rings))
				b.Show(
					"l fixes x, and so does the inverse of q",
					By(member, inField, values.At(x), lLift[2], inverseFixes))
			}))
		legs := a.Have(
			"ι carries the image of a chart ring under a leg map of e into the "+
				"chart ring of W(d): after the leg map of e it is the leg map of d",
			Statement{
				Binders:    "∀j:num.",
				Hypotheses: []string{"j ≤ p"},
				Conclusion: "image(«leg»(e, j).map, fst(«leg»(e, j).target)) ⊆ " +
					"preimage_on(etale_chart_field(«separableField», «W»(e)), ι, fst(«W»(d))) ∧ " +
					"image(«leg»(e, j).map, fst(snd(«leg»(e, j).target))) ⊆ " +
					"preimage_on(etale_chart_field(«separableField», «W»(e)), ι, fst(snd(«W»(d))))",
			},
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				bound := b.Assume()
				legD := b.TermAs[etaleArrow]("«leg»(d, j)")
				legE := b.TermAs[etaleArrow]("«leg»(e, j)")
				viaH := b.Conjuncts(
					GroupPremises(
						cTuple,
						dTuple,
						hParts[3],
						bound,
						curve_etale_objects.EtaleOverlapPullLegs.At(site, t, chart0, chart1, S, p, c, d, h, j)),
					"c and d have the j-th member",
					"the j-th leg of c starts where h does",
					"and ends where that of d does",
					"its map is that of h after that of the leg of d")
				viaL := b.Conjuncts(
					GroupPremises(
						cTuple,
						eTuple,
						lParts[3],
						bound,
						curve_etale_objects.EtaleOverlapPullLegs.At(site, t, chart0, chart1, S, p, c, e, l, j)),
					"c and e have the j-th member",
					"the j-th leg of c starts where l does",
					"and ends where that of e does",
					"its map is that of l after that of the leg of e")
				dEmbedding := b.Conjuncts(
					b.Unfolded(
						b.Have(
							"the leg of d is a morphism from W(d), its map an embedding of function fields",
							"«leg»(d, j).target ∈ «etaleSite».objects ∧ "+
								"etale_chart_embedding(«separableField», "+
								"    «geometricChart0», "+
								"    «geometricChart1», "+
								"    «W»(d), "+
								"    «leg»(d, j).target, "+
								"    «leg»(d, j).map)",
							By(
								dTuple,
								bound,
								curve_etale_objects.EtaleOverlapLegs.At(site, t, chart0, chart1, S, p, d, j),
								curve_etale_objects.EtaleCategoryMorphismIff.At(site, t, chart0, chart1, legD),
								curve_etale_objects.EtaleSiteArrowIff.At(site, t, chart0, chart1, legD))),
						curve_etale_objects.EtaleChartEmbeddingDef),
					"the target of the leg of d is an object",
					"its map is zero off the function field of its target",
					"it is a ring homomorphism into the function field of W(d)",
					"it fixes the base's charts",
					"it carries the first chart ring of its target into that of W(d)",
					"and the second into the second")
				eEmbedding := b.Conjuncts(
					b.Unfolded(
						b.Have(
							"the leg of e is a morphism from W(e), its map an embedding of function fields",
							"etale_chart_embedding(«separableField», "+
								"    «geometricChart0», "+
								"    «geometricChart1», "+
								"    «W»(e), "+
								"    «leg»(e, j).target, "+
								"    «leg»(e, j).map)",
							By(
								eTuple,
								bound,
								curve_etale_objects.EtaleOverlapLegs.At(site, t, chart0, chart1, S, p, e, j),
								curve_etale_objects.EtaleSiteArrowIff.At(site, t, chart0, chart1, legE))),
						curve_etale_objects.EtaleChartEmbeddingDef),
					"its map is zero off the function field of its target",
					"it is a ring homomorphism into the function field of W(e)",
					"it fixes the base's charts",
					"it carries the first chart ring of its target into that of W(e)",
					"and the second into the second")
				targetRings := b.Have(
					"the chart rings of the target lie in its function field",
					"fst(«leg»(e, j).target) ∪ fst(snd(«leg»(e, j).target)) ⊆ "+
						"etale_chart_field(«separableField», «leg»(e, j).target)",
					BySets(
						M,
						viaH[2],
						viaL[2],
						dEmbedding[0],
						curve_etale_objects.PlaceChartRings.Read(curveFact).At(b.TermAs[etaleChart]("«leg»(e, j).target"))))
				pointwise := b.Have(
					"on the function field of the target, ι after the leg map of e is the leg map of d",
					Statement{
						Binders:    "∀z:A.",
						Hypotheses: []string{"z ∈ etale_chart_field(«separableField», «leg»(e, j).target)"},
						Conclusion: "«leg»(e, j).map(z) ∈ etale_chart_field(«separableField», «W»(e)) ∧ " +
							"ι(«leg»(e, j).map(z)) = «leg»(d, j).map(z)",
					},
					Derive(func(r *Argument) {
						z := r.FixAs[A]("z")
						member := r.Assume()
						atD := r.Have(
							"z lies in the function field of the target of the leg of d too",
							"z ∈ etale_chart_field(«separableField», «leg»(d, j).target)",
							By(member, viaH[2], viaL[2]))
						inE := r.Have(
							"the leg map of e takes z into the function field of W(e)",
							"«leg»(e, j).map(z) ∈ etale_chart_field(«separableField», «W»(e))",
							By(member, ring_homomorphism.MapIn.Read(eEmbedding[1]).AsFact().At(z)))
						inD := r.Have(
							"the leg map of d takes z into the function field of W(d)",
							"«leg»(d, j).map(z) ∈ etale_chart_field(«separableField», «W»(d))",
							By(atD, ring_homomorphism.MapIn.Read(dEmbedding[2]).AsFact().At(z)))
						r.Show(
							"followed by l both give the leg map of c, which is h, that is q, after the leg map of d",
							By(
								inE,
								inD,
								values,
								viaH[3],
								viaL[3],
								qParts[1],
								functions.ComposeApply,
								symmetric_group.MapInverse.At(q, r.TermAs[A]("«leg»(d, j).map(z)"))))
					}))
				dImages := b.Have(
					"the leg of d maps the chart rings of its target, that of e, into those of W(d)",
					"image(«leg»(d, j).map, fst(«leg»(e, j).target)) ⊆ fst(«W»(d)) ∧ "+
						"image(«leg»(d, j).map, fst(snd(«leg»(e, j).target))) ⊆ fst(snd(«W»(d)))",
					By(viaH[2], viaL[2], dEmbedding[4], dEmbedding[5]))
				b.Show(
					"so ι carries the images under the leg map of e into those under the leg map of d",
					BySets(pointwise, targetRings, dImages))
			}))
		preimages := a.Have(
			"the members of the function field of W(e) that ι carries into "+
				"the first, or the second, chart ring of W(d) form subrings",
			"subring(field_ring(«separableField»), "+
				"    preimage_on(etale_chart_field(«separableField», «W»(e)), ι, fst(«W»(d)))) ∧ "+
				"subring(field_ring(«separableField»), "+
				"    preimage_on(etale_chart_field(«separableField», «W»(e)), ι, fst(snd(«W»(d)))))",
			By(
				rings,
				ιHom,
				ring_homomorphism.RingMapPreimageSubring.At(ringE, ringSite, ι, a.TermAs[Set[A]]("fst(«W»(d))")),
				ring_homomorphism.RingMapPreimageSubring.At(
					ringE, ringSite, ι, a.TermAs[Set[A]]("fst(snd(«W»(d)))")),
				comm_ring.SubringOfRestrict.At(
					ringSite,
					fieldE,
					a.TermAs[Set[A]]("preimage_on(etale_chart_field(«separableField», «W»(e)), ι, fst(«W»(d)))")),
				comm_ring.SubringOfRestrict.At(
					ringSite,
					fieldE,
					a.TermAs[Set[A]]("preimage_on(etale_chart_field(«separableField», «W»(e)), ι, fst(snd(«W»(d))))"))))
		generators := a.Have(
			"they hold the generators of the chart rings of W(e): "+
				"the base's charts and the images of the legs of e",
			"«geometricChart0» ∪ ⋃{image(«leg»(e, j).map, fst(«leg»(e, j).target)):set(A) | j:num | j ≤ p} ⊆ "+
				"preimage_on(etale_chart_field(«separableField», «W»(e)), ι, fst(«W»(d))) ∧ "+
				"«geometricChart1» ∪ "+
				"⋃{image(«leg»(e, j).map, fst(snd(«leg»(e, j).target))):set(A) | j:num | j ≤ p} ⊆ "+
				"preimage_on(etale_chart_field(«separableField», «W»(e)), ι, fst(snd(«W»(d))))",
			BySets(rings, ιFixes, legs))
		inside := a.Have(
			"so they hold the chart rings of W(e), which those generate",
			"fst(«W»(e)) ⊆ preimage_on(etale_chart_field(«separableField», «W»(e)), ι, fst(«W»(d))) ∧ "+
				"fst(snd(«W»(e))) ⊆ preimage_on(etale_chart_field(«separableField», «W»(e)), ι, fst(snd(«W»(d))))",
			By(
				preimages,
				generators,
				a.Have(
					"the chart rings of W(e) are generated by the base's charts and the images of the legs of e",
					"fst(«W»(e)) = "+
						"generated_subring(field_ring(«separableField»), "+
						"    «geometricChart0», "+
						"    ⋃{image(«leg»(e, j).map, fst(«leg»(e, j).target)):set(A) | j:num | j ≤ p}) ∧ "+
						"fst(snd(«W»(e))) = "+
						"generated_subring(field_ring(«separableField»), "+
						"    «geometricChart1», "+
						"    ⋃{image(«leg»(e, j).map, fst(snd(«leg»(e, j).target))):set(A) | j:num | j ≤ p})",
					generated.Rw(),
					Simp(Fwd(pairs.Fst), Fwd(pairs.Snd)),
					Basic()),
				algebraic_element.GeneratedSubringLeast.At(
					ringSite,
					chart0,
					a.TermAs[Set[A]]("⋃{image(«leg»(e, j).map, fst(«leg»(e, j).target)):set(A) | j:num | j ≤ p}"),
					a.TermAs[Set[A]]("preimage_on(etale_chart_field(«separableField», «W»(e)), ι, fst(«W»(d)))")),
				algebraic_element.GeneratedSubringLeast.At(
					ringSite,
					chart1,
					a.TermAs[Set[A]]("⋃{image(«leg»(e, j).map, fst(snd(«leg»(e, j).target))):set(A) | j:num | j ≤ p}"),
					a.TermAs[Set[A]]("preimage_on(etale_chart_field(«separableField», «W»(e)), ι, fst(snd(«W»(d))))"))))
		images := a.Have(
			"ι carries the first two chart rings of W(e) into those of W(d)",
			"image(ι, fst(«W»(e))) ⊆ fst(«W»(d)) ∧ image(ι, fst(snd(«W»(e)))) ⊆ fst(snd(«W»(d)))",
			BySets(inside))
		lift := a.Have(
			"ι is a lift of the generic point to W(e)",
			"ι ∈ «placeLifts»(«separableField».carrier, «W»(e))",
			Simp(Fwd(curve_etale_objects.EtalePlaceLiftsDef)),
			By(
				ιHom,
				ιFixes,
				a.Have(
					"it carries the first chart ring of W(e) into the ambient field",
					"image(ι, fst(«W»(e))) ⊆ «separableField».carrier",
					BySets(images, rings))))
		n := a.TermAs[etaleArrow]("mk_morphism(«W»(d), «W»(e), ι)")
		arrow := a.Have(
			"so ι is the map of a morphism n from W(d) to W(e)",
			"mk_morphism(«W»(d), «W»(e), ι) ∈ «etaleSite».morphisms",
			By(
				M,
				ends[0],
				ends[1],
				lift,
				images,
				curve_etale_places.GenericLiftMorphism.Read(curveFact).At(overD, overE, ι)))
		nEmbedding := a.Conjuncts(
			a.Unfolded(
				a.Have(
					"the map of n is an embedding of the function field of W(e) in that of W(d)",
					"etale_chart_embedding(«separableField», «geometricChart0», «geometricChart1», «W»(d), «W»(e), ι)",
					By(arrow, curve_etale_objects.EtaleSiteArrowIff.At(site, t, chart0, chart1, n))),
				curve_etale_objects.EtaleChartEmbeddingDef),
			"ι is zero off the function field of W(e)",
			"it is a ring homomorphism into the function field of W(d)",
			"it fixes the base's charts",
			"it carries the first chart ring of W(e) into that of W(d)",
			"and the second into the second")
		through := a.Have(
			"the map of h after ι is the map of l",
			"h.map ∘ ι = l.map",
			Funext(),
			Derive(func(b *Argument) {
				x := b.FixAs[A]("x")
				b.Cases(b.Term("x ∈ etale_chart_field(«separableField», «W»(e))"))
				b.When(
					"on the function field of W(e), ι lands in that of "+
						"W(d), where the map of h is q, which undoes its inverse",
					func(r *Argument, member Fact) {
						r.Show(
							"q after its inverse is the identity",
							Simp(Fwd(functions.ComposeApply)),
							By(
								member,
								values,
								qParts[1],
								ring_homomorphism.MapIn.Read(nEmbedding[1]).AsFact().At(x),
								symmetric_group.MapInverseRight.At(q, r.TermAs[A]("l.map(x)"))))
					})
				b.Otherwise(
					"off it ι and the map of l are zero, which the map of h keeps",
					func(r *Argument, outside Fact) {
						r.Show(
							"a ring homomorphism keeps zero",
							Simp(Fwd(functions.ComposeApply)),
							By(
								outside,
								ιHom,
								lLift[0],
								ring_homomorphism.MapZero.Read(hLift[1]),
								functions.NormalizeOnOut.At(fieldE, zeroSite, ι, x),
								functions.NormalizeOnOut.At(fieldE, zeroSite, lMap, x)))
					})
			}))
		a.Take(n)
		a.Show(
			"n runs from W(d) to W(e), and n followed by h is l",
			Simp(Fwd(curve_etale_objects.EtaleCategoryOperations)),
			through.Rw(),
			By(
				arrow,
				ends[2],
				ends[4],
				At(
					category.MorphismTripleData.Ext, a.TermAs[etaleArrow]("mk_morphism(h.source, «W»(e), l.map)"), l)))
	}),
})}
