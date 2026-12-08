// place_lift_extends.go — a lift of a place to an object comes from a lift
// to a member of each covering family of the object. At the generic place
// every embedding of a function field extends along a morphism, through the
// automorphisms of the ambient field; at a place over a closed point the
// lift is the one centred at a closed point of a member over the centre of
// the given lift, a lift being determined by its centre.

package curve_etale_places

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_element"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_automorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/galois_correspondence"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/separable_closure"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/valuation_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/symmetric_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/etale_algebra"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/integral_element"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_ideal"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/category/site/site_points"
	"github.com/euc-ai/xugo/library/proofs/scheme/algebraic_curve"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/curve/curve_etale_objects"
	"github.com/euc-ai/xugo/library/proofs/scheme/geometric_curve"
	"github.com/euc-ai/xugo/library/proofs/scheme/smooth_curve"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// unitChartPlaceWhole — a place in which every nonzero member of a chart of the base is a unit is the whole ambient field: the geometric function field is the field of fractions of the chart, so the place holds it, and every member of the ambient field is separable, so algebraic, over it, hence integral over the place, which is integrally closed.
var unitChartPlaceWhole = unitChartPlaceWholeThm{family.Add(registry.ProofEntry{
	Name: "unitChartPlaceWhole",
	Key:  "prop_cb155c7c810b5647",
	Build: family.Theorem(Statement{
		Binders: "∀X:geometric_curve_on(A). ∀O C:set(A).",
		Hypotheses: []string{
			"O ∈ «places»",
			"C = «geometricChart0» ∨ C = «geometricChart1»",
			"∀c:A. " +
				"    c ∈ C ∧ c ≠ «separableField».zero ⇒ " +
				"    ring_unit(restrict_ring(field_ring(«separableField»), O), c)",
		},
		Conclusion: "O = «separableField».carrier",
	}, func(a *Argument, curveFact Fact, O, C *Expr[Set[A]], isPlace, isChart, units Fact) {
		curveX := smooth_curve.ReadGeometricCurve(a, curveFact)
		M, K, k, A0, A1, A01, t :=
			curveX.Ambient,
			curveX.Functions,
			curveX.Constants,
			curveX.Chart0,
			curveX.Chart1,
			curveX.Overlap,
			curveX.Coordinate
		ambientOps := a.TermAs[FieldOps[A]]("X.ambient")
		fieldRing := a.TermAs[RingOps[A]]("field_ring(«separableField»)")
		G := a.TermAs[Set[A]]("«geometricField»")
		closure := a.TermAs[Set[A]]("separable_closure(X.ambient, «geometricField»)")
		line := a.Conjuncts(
			a.Have(
				"the geometric function field is a subfield of M, the function field of a curve over its line",
				"subfield(X.ambient, «geometricField») ∧ "+
					"field_on(«geometricFunctionField») ∧ "+
					"curve_over_line(«geometricFunctionField», "+
					"    algebraic_elements(X.ambient, X.constants), "+
					"    X.coordinate, "+
					"    «geometricChart0», "+
					"    «geometricChart1», "+
					"    «geometricOverlap»)",
				By(
					M,
					curveX.Subfield,
					curveX.Smooth,
					geometric_curve.GeometricCurveOverLine.Read(M).At(K, k, A0, A1, A01, t))),
			"the geometric function field is a subfield of M",
			"it is a field",
			"the function field of a curve over its line")
		ambient := a.Have(
			"the ambient field is a field",
			"field_on(«separableField»)",
			By(curve_etale_objects.SeparableFieldOn.Read(curveFact)))
		subfieldG := a.Have(
			"the geometric function field is a subfield of the ambient field, its separable closure in M",
			"subfield(«separableField», «geometricField») ∧ «geometricField» ⊆ «separableField».carrier",
			By(
				line[0],
				curveX.Closed,
				separable_closure.SeparableClosureUnion.Read(M).At(G),
				field.SubfieldRestrict.At(ambientOps, closure, G)))
		place := a.Conjuncts(
			a.Unfolded(
				a.Have(
					"O is a valuation ring of the ambient field holding a chart of the base",
					"etale_place(«separableField», «geometricChart0», «geometricChart1», O)",
					BySets(isPlace)),
				curve_etale_objects.EtalePlaceDef),
			"O is a subring of the ambient field",
			"of a nonzero member of the field it or its inverse lies in O",
			"O holds one of the base's charts")
		fractions := a.Conjuncts(
			a.Unfolded(
				a.Have(
					"the geometric function field is the field of fractions of C",
					"fraction_field_carrier(field_ring(«geometricFunctionField»), C)",
					By(
						isChart,
						line[2],
						algebraic_curve.FractionFieldBothCharts.Read(line[1]).At(
							a.TermAs[Set[A]]("algebraic_elements(X.ambient, X.constants)"),
							a.TermAs[Set[A]]("«geometricChart0»"),
							a.TermAs[Set[A]]("«geometricChart1»"),
							a.TermAs[Set[A]]("«geometricOverlap»"),
							t))),
				field.FractionFieldCarrierDef),
			"C lies in the geometric function field",
			"and each member of it is a fraction of C")
		held := a.Have(
			"O holds the geometric function field: a member of it "+
				"is a fraction of C whose denominator is a unit of O",
			"«geometricField» ⊆ O",
			Simp(Fwd(set_basic.SubsetDef)),
			Derive(func(b *Argument) {
				x := b.FixAs[A]("x")
				inG := b.Assume()
				num, den, fraction := b.Unpack2As[A, A](GroupPremises(inG, fractions[1].At(x)), "a", "b")
				parts := b.Conjuncts(
					fraction,
					"a lies in C",
					"b lies in C",
					"b is not zero",
					"x b = a")
				denominator := b.Have(
					"b is a unit of O, so it lies in O with its inverse",
					"b ∈ O ∧ «separableField».inv(b) ∈ O",
					By(
						parts[1],
						parts[2],
						place[0],
						units.At(den),
						ring_ideal.RingUnitDef,
						valuation_ring.SubringUnitInverse.Read(ambient).At(O, den)))
				numerator := b.Have(
					"a lies in O, as zero or as a unit",
					"a ∈ O",
					By(
						parts[0],
						place[0],
						units.At(num),
						ring_ideal.RingUnitDef,
						comm_ring.SubringZero.At(fieldRing, O)))
				members := b.Have(
					"x, a and b lie in the ambient field",
					"x ∈ «separableField».carrier ∧ a ∈ «separableField».carrier ∧ b ∈ «separableField».carrier",
					BySets(inG, fractions[0], subfieldG, parts[0], parts[1]))
				quotient := b.Have(
					"so x is a/b",
					"x = a * «separableField».inv(b)",
					ByArith(ambient, members, parts[2], parts[3]))
				b.Show(
					"a product of members of O",
					By(
						Normalized,
						quotient,
						numerator,
						denominator,
						place[0],
						comm_ring.SubringMul.At(fieldRing, O, num, b.TermAs[A]("«separableField».inv(b)"))))
			}))
		whole := a.Have(
			"O holds every member of the ambient field: it is algebraic over the "+
				"geometric function field, which O holds, and O is integrally closed",
			"∀z:A. z ∈ «separableField».carrier ⇒ z ∈ O",
			Derive(func(b *Argument) {
				z := b.FixAs[A]("z")
				inF := b.Assume()
				algebraic := b.Have(
					"z is separable, so algebraic, over the geometric function field",
					"algebraic_over(«separableField», «geometricField», z)",
					By(
						b.Unfolded(inF, separable_closure.SeparableClosureDef),
						galois_correspondence.SeparableOverDef,
						algebraic_element.RestrictFieldReadings.At(ambientOps, closure, G, z)))
				b.Show(
					"z is integral over the geometric function field, so over O, which is integrally closed",
					By(
						inF,
						subfieldG,
						held,
						algebraic,
						place[0],
						place[1],
						integral_element.AlgebraicIntegral.Read(ambient).At(G, b.MemberOf[on.Any](z, inF)),
						integral_element.IntegralOverMono.At(fieldRing, G, O, z),
						integral_element.IntegrallyClosedDef,
						valuation_ring.ValuationRingIntegrallyClosed.Read(ambient).At(O)))
			}))
		a.Show(
			"O lies in the ambient field and holds all of it",
			BySets(whole, place[0], comm_ring.SubringSubset.At(fieldRing, O)))
	}),
})}

// genericLiftExtends — at the generic place a lift to an object comes from a lift to any member of a covering family: the family has a member f, and x and the map of f agree on the function field of the object with automorphisms p and q of the ambient field; p after the inverse of q, cut off to the function field of the source of f, is a lift of the generic place that the map of f carries to x.
var genericLiftExtends = genericLiftExtendsThm{family.Add(registry.ProofEntry{
	Name: "genericLiftExtends",
	Key:  "prop_e6237bdfa7a1c4aa",
	Build: family.Theorem(Statement{
		Binders: "∀X:geometric_curve_on(A). " +
			"∀U:prod(set(A), prod(set(A), set(A))). " +
			"∀S:set(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A)). " +
			"∀x:(A → A).",
		Hypotheses: []string{
			"U ∈ «etaleSite».objects",
			"S ∈ «etaleCovers»(U)",
			"x ∈ «placeLifts»(«separableField».carrier, U)",
		},
		Conclusion: "∃f:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A). ∃y:(A → A). " +
			"    f ∈ S ∧ y ∈ «placeLifts»(«separableField».carrier, f.source) ∧ y ∘ f.map = x",
	}, func(
		a *Argument,
		curveFact Fact,
		U *Expr[etaleChart],
		S *Expr[Set[etaleArrow]],
		x *Arrow[A, A],
		isObject, covers, lifted Fact,
	) {
		curveX := smooth_curve.ReadGeometricCurve(a, curveFact)
		M, t := curveX.Ambient, curveX.Coordinate
		F := a.TermAs[FieldOps[A]]("«separableField»")
		fieldRing := a.TermAs[RingOps[A]]("field_ring(«separableField»)")
		zero := a.TermAs[A]("«separableField».zero")
		chart0 := a.TermAs[Set[A]]("«geometricChart0»")
		chart1 := a.TermAs[Set[A]]("«geometricChart1»")
		G := a.TermAs[Set[A]]("«geometricField»")
		closure := a.TermAs[Set[A]]("separable_closure(X.ambient, «geometricField»)")
		fieldU := a.TermAs[Set[A]]("etale_chart_field(«separableField», U)")
		f, member := a.UnpackAs[etaleArrow](
			GroupPremises(
				isObject, covers, curve_etale_objects.CoveringFamilyNonempty.Read(curveFact).At(U, S)),
			"f")
		fParts := a.Conjuncts(
			member,
			"f is a member of S",
			"a morphism of the site",
			"into U")
		fMap := a.TermAs[Fun[A, A]]("f.map")
		fieldV := a.TermAs[Set[A]]("etale_chart_field(«separableField», f.source)")
		ambient := a.Have(
			"the ambient field is a field",
			"field_on(«separableField»)",
			By(curve_etale_objects.SeparableFieldOn.Read(curveFact)))
		arrow := a.Conjuncts(
			a.Have(
				"the source of f is an object, and the map of f "+
					"embeds the function field of U in that of the source",
				"f.source ∈ «etaleSite».objects ∧ "+
					"etale_chart_embedding(«separableField», «geometricChart0», «geometricChart1», f.source, U, f.map)",
				By(fParts[1], fParts[2], curve_etale_objects.EtaleCategoryMorphismIff.At(F, t, chart0, chart1, f))),
			"the source of f is an object",
			"the map of f is an embedding of function fields")
		embedding := a.Conjuncts(
			a.Unfolded(arrow[1], curve_etale_objects.EtaleChartEmbeddingDef),
			"the map of f is zero off the function field of U",
			"it is a ring homomorphism of the function fields",
			"it fixes the base's charts",
			"it carries the first chart ring of U into that of the source",
			"and the second into the second")
		lift := a.Conjuncts(
			a.Unfolded(lifted, curve_etale_objects.EtalePlaceLiftsDef),
			"x is zero off the function field of U",
			"it is a ring homomorphism into the ambient field",
			"it fixes the base's charts",
			"it carries a chart ring of U into the ambient field")
		fLift := a.Have(
			"the map of f is a lift of the generic place to U",
			"f.map ∈ «placeLifts»(«separableField».carrier, U)",
			By(fParts[1], fParts[2], curve_etale_objects.EtaleArrowLift.Read(ambient).At(t, chart0, chart1, f)))
		q, qAgrees := a.UnpackAs[Permutation[A]](
			GroupPremises(isObject, fLift, GenericLiftAutomorphism.Read(curveFact).At(U, fMap)),
			"q")
		qParts := a.Conjuncts(
			qAgrees,
			"q is an automorphism of the ambient field over the geometric function field",
			"it agrees with the map of f on the function field of U")
		p, pAgrees := a.UnpackAs[Permutation[A]](
			GroupPremises(isObject, lifted, GenericLiftAutomorphism.Read(curveFact).At(U, x)),
			"p")
		pParts := a.Conjuncts(
			pAgrees,
			"p is an automorphism of the ambient field over the geometric function field",
			"it agrees with x on the function field of U")
		homs := a.Have(
			"p and the inverse of q are ring endomorphisms of the ambient field",
			"ring_homomorphism(field_ring(«separableField»), "+
				"    field_ring(«separableField»), "+
				"    permutation_map(p)) ∧ "+
				"ring_homomorphism(field_ring(«separableField»), "+
				"    field_ring(«separableField»), "+
				"    permutation_map(permutation_inverse(q)))",
			By(
				curve_etale_objects.SeparableFieldOn.Read(curveFact),
				qParts[0],
				pParts[0],
				field_automorphism.AutomorphismRingIsomorphism.Read(M).At(G, closure, q),
				field_automorphism.AutomorphismRingIsomorphism.Read(M).At(G, closure, p),
				ring_homomorphism.AutomorphismHomomorphisms.At(fieldRing, q),
				ring_homomorphism.AutomorphismHomomorphisms.At(fieldRing, p)))
		rings := a.Have(
			"the function field of the source is a subfield holding its "+
				"first chart ring, and both function fields hold the base's charts",
			"subfield(«separableField», etale_chart_field(«separableField», f.source)) ∧ "+
				"fst(f.source) ⊆ etale_chart_field(«separableField», f.source) ∧ "+
				"«geometricChart0» ∪ «geometricChart1» ⊆ etale_chart_field(«separableField», f.source) ∧ "+
				"«geometricChart0» ∪ «geometricChart1» ⊆ etale_chart_field(«separableField», U)",
			BySets(
				arrow[0],
				isObject,
				curve_etale_objects.PlaceChartRings.Read(curveFact).At(a.TermAs[etaleChart]("f.source")),
				curve_etale_objects.PlaceChartRings.Read(curveFact).At(U)))
		composite := a.TermAs[Fun[A, A]](
			"λz:A. permutation_map(p, permutation_map(permutation_inverse(q), z))")
		y, yDef := a.LetAs[Fun[A, A]](
			"y",
			"normalize_on(etale_chart_field(«separableField», f.source), "+
				"    «separableField».zero, "+
				"    λz:A. permutation_map(p, permutation_map(permutation_inverse(q), z)))")
		yHom := a.Have(
			"y, the inverse of q followed by p on the function field of "+
				"the source, is a ring homomorphism into the ambient field",
			"ring_homomorphism( "+
				"    restrict_ring(field_ring(«separableField»), etale_chart_field(«separableField», f.source)), "+
				"    field_ring(«separableField»), "+
				"    y)",
			By(
				yDef,
				homs,
				rings,
				ambient,
				ring_homomorphism.RingHomCompose.At(
					fieldRing,
					fieldRing,
					fieldRing,
					a.TermAs[Fun[A, A]]("permutation_map(permutation_inverse(q))"),
					a.TermAs[Fun[A, A]]("permutation_map(p)")),
				field.SubfieldSubring.Read(ambient).At(fieldV),
				ring_homomorphism.RingHomRestrictSource.At(fieldRing, fieldRing, composite, fieldV),
				ring_homomorphism.RingHomNormalize.At(
					a.TermAs[RingOps[A]](
						"restrict_ring(field_ring(«separableField»), etale_chart_field(«separableField», f.source))"),
					fieldRing,
					zero,
					composite)))
		yNormal := a.Have(
			"y is zero off the function field of the source",
			"y = normalize_on(etale_chart_field(«separableField», f.source), «separableField».zero, y)",
			By(yDef, functions.NormalizeOnIdempotent.At(fieldV, zero, composite)))
		values := a.Have(
			"on the function field of the source y is the inverse of q followed by p",
			Statement{
				Binders:    "∀z:A.",
				Hypotheses: []string{"z ∈ etale_chart_field(«separableField», f.source)"},
				Conclusion: "y(z) = permutation_map(p, permutation_map(permutation_inverse(q), z))",
			},
			Derive(func(b *Argument) {
				z := b.FixAs[A]("z")
				inside := b.Assume()
				b.Show(
					"inside the field the normalized map is the map",
					By(Normalized, inside, yDef, functions.NormalizeOnIn.At(fieldV, zero, composite, z)))
			}))
		fixes := a.Have(
			"y fixes the base's charts: the map of f fixes them, "+
				"so q and its inverse do, and x fixes them, so p does",
			"∀c:A. c ∈ «geometricChart0» ∪ «geometricChart1» ⇒ y(c) = c",
			Derive(func(b *Argument) {
				c := b.FixAs[A]("c")
				inCharts := b.Assume()
				inFields := b.Have(
					"c lies in both function fields",
					"c ∈ etale_chart_field(«separableField», f.source) ∧ c ∈ etale_chart_field(«separableField», U)",
					BySets(inCharts, rings))
				b.Show(
					"the inverse of q undoes q, which is the map of f there, and p is x there",
					By(
						inFields,
						inCharts,
						values.At(c),
						qParts[1].At(c),
						pParts[1].At(c),
						embedding[2].At(c),
						lift[2].At(c),
						symmetric_group.MapInverse.At(q, c)))
			}))
		yLift := a.Have(
			"so y is a lift of the generic place to the source of f",
			"y ∈ «placeLifts»(«separableField».carrier, f.source)",
			Simp(Fwd(curve_etale_objects.EtalePlaceLiftsDef)),
			BySets(fixes, yNormal, rings, yHom, ring_homomorphism.MapIn.Read(yHom)))
		composedNormal := a.Have(
			"y after the map of f is zero off the function field of U, as the map of f is",
			"y ∘ f.map = "+
				"normalize_on(etale_chart_field(«separableField», U), «separableField».zero, y ∘ f.map)",
			By(
				ring_homomorphism.MapZero.Read(yHom),
				embedding[0],
				functions.NormalizeOnDef,
				functions.ComposeApply))
		agree := a.Have(
			"on the function field of U, y after the map of f is p after the inverse of q after q, which is x",
			"∀z:A. z ∈ etale_chart_field(«separableField», U) ⇒ y(f.map(z)) = x(z)",
			Derive(func(b *Argument) {
				z := b.FixAs[A]("z")
				inside := b.Assume()
				b.Show(
					"the map of f is q there, and p is x there",
					By(
						inside,
						ring_homomorphism.MapIn.Read(embedding[1]).At(b.MemberOf[on.Any](z, inside)),
						values.At(b.TermAs[A]("f.map(z)")),
						qParts[1].At(z),
						pParts[1].At(z),
						symmetric_group.MapInverse.At(q, z)))
			}))
		a.Take(f)
		a.Take(y)
		a.Show(
			"f with the lift y, which agrees with x after the map of f",
			By(
				fParts[0],
				yLift,
				composedNormal,
				lift[0],
				agree,
				functions.NormalizedEqIff.At(fieldU, zero, a.TermAs[Fun[A, A]]("y ∘ f.map"), x),
				functions.ComposeApply))
	}),
})}

// liftDeterminedByCentre — two lifts of a place to an object that have one centre on a chart ring of the object, a nonzero one, are equal: the object their images generate maps to the object by two morphisms g and h that carry one lift z to x and to τ; the members of the matching chart ring D of that object which z sends to non-units of the place form a nonzero prime ideal, so one with the closed constants as residues, which g and h pull back to the common centre; by the rigidity of a tower at a rational ideal g and h agree on the chart ring, so they are equal, and x and τ with them.
var liftDeterminedByCentre = liftDeterminedByCentreThm{family.Add(registry.ProofEntry{
	Name: "liftDeterminedByCentre",
	Key:  "prop_6303c5c0c9bc762a",
	Build: family.Theorem(Statement{
		Binders: "∀X:geometric_curve_on(A). " +
			"∀O:set(A). " +
			"∀U:prod(set(A), prod(set(A), set(A))). " +
			"∀R C:set(A). " +
			"∀c:A. " +
			"∀x τ:(A → A).",
		Hypotheses: []string{
			"O ∈ «places»",
			"U ∈ «etaleSite».objects",
			"R = fst(U) ∧ C = «geometricChart0» ∧ X.coordinate ∈ O ∨ " +
				"R = fst(snd(U)) ∧ C = «geometricChart1» ∧ X.ambient.inv(X.coordinate) ∈ O",
			"c ∈ C ∧ c ≠ «separableField».zero ∧ ¬ring_unit(restrict_ring(field_ring(«separableField»), O), c)",
			"x ∈ «placeLifts»(O, U) ∧ τ ∈ «placeLifts»(O, U)",
			"preimage_on(R, x, «nonUnits») = preimage_on(R, τ, «nonUnits»)",
		},
		Conclusion: "x = τ",
		Abbrev: Abbrev{
			// The non-units of O.
			{Name: "nonUnits", Text: "{a:A | " +
				"    a ∈ O ∧ ¬ring_unit(restrict_ring(field_ring(«separableField»), O), a)}"},
		},
	}, func(
		a *Argument,
		curveFact Fact,
		O *Expr[Set[A]],
		U *Expr[etaleChart],
		R, C *Expr[Set[A]],
		c *Expr[A],
		x, τ *Arrow[A, A],
		isPlace, isObject, chart, nonUnit, lifts, centres Fact,
	) {
		curveX := smooth_curve.ReadGeometricCurve(a, curveFact)
		t := curveX.Coordinate
		F := a.TermAs[FieldOps[A]]("«separableField»")
		fieldRing := a.TermAs[RingOps[A]]("field_ring(«separableField»)")
		chart0 := a.TermAs[Set[A]]("«geometricChart0»")
		chart1 := a.TermAs[Set[A]]("«geometricChart1»")
		constants := a.TermAs[Set[A]]("algebraic_elements(X.ambient, X.constants)")
		fieldU := a.TermAs[Set[A]]("etale_chart_field(«separableField», U)")
		bothLifts := a.Conjuncts(
			lifts,
			"x is a lift of O to U",
			"τ is a lift of O to U")
		g, h, z, spanned := a.Unpack3As[etaleArrow, etaleArrow, Fun[A, A]](
			GroupPremises(
				isPlace, isObject, bothLifts[0], bothLifts[1], PlaceLiftsSpan.Read(curveFact).At(O, U, U, x, τ)),
			"g",
			"h",
			"z")
		span := a.Conjuncts(
			a.Unfolded(spanned, site_points.SitePointSpanDef),
			"g is a morphism of the site",
			"so is h",
			"they have one source",
			"g ends at U",
			"so does h",
			"z is a lift of O to their source",
			"z after the map of g is x",
			"z after the map of h is τ")
		W := a.TermAs[etaleChart]("g.source")
		fieldW := a.TermAs[Set[A]]("etale_chart_field(«separableField», g.source)")
		gMap := a.TermAs[Fun[A, A]]("g.map")
		hMap := a.TermAs[Fun[A, A]]("h.map")
		arrows := a.Conjuncts(
			a.Have(
				"g and h start at an object, and their maps embed the function field of U in that of their source",
				"g.source ∈ «etaleSite».objects ∧ "+
					"etale_chart_embedding(«separableField», "+
					"    «geometricChart0», "+
					"    «geometricChart1», "+
					"    g.source, "+
					"    U, "+
					"    g.map) ∧ "+
					"etale_chart_embedding(«separableField», «geometricChart0», «geometricChart1», g.source, U, h.map)",
				By(
					span[0],
					span[1],
					span[2],
					span[3],
					span[4],
					curve_etale_objects.EtaleCategoryMorphismIff.At(F, t, chart0, chart1, g),
					curve_etale_objects.EtaleCategoryMorphismIff.At(F, t, chart0, chart1, h))),
			"the source of g is an object",
			"the map of g is an embedding",
			"so is the map of h")
		gEmbedding := a.Conjuncts(
			a.Unfolded(arrows[1], curve_etale_objects.EtaleChartEmbeddingDef),
			"the map of g is zero off the function field of U",
			"it is a ring homomorphism of the function fields",
			"it fixes the base's charts",
			"it carries the first chart ring of U into that of the source",
			"and the second into the second")
		hEmbedding := a.Conjuncts(
			a.Unfolded(arrows[2], curve_etale_objects.EtaleChartEmbeddingDef),
			"the map of h is zero off the function field of U",
			"it is a ring homomorphism of the function fields",
			"it fixes the base's charts",
			"it carries the first chart ring of U into that of the source",
			"and the second into the second")
		zLift := a.Conjuncts(
			a.Unfolded(span[5], curve_etale_objects.EtalePlaceLiftsDef),
			"z is zero off the function field of the source",
			"it is a ring homomorphism into the ambient field",
			"it fixes the base's charts",
			"it carries a chart ring of the source into O")
		place := a.Conjuncts(
			a.Unfolded(
				a.Have(
					"O is a valuation ring of the ambient field holding a chart of the base",
					"etale_place(«separableField», «geometricChart0», «geometricChart1», O)",
					BySets(isPlace)),
				curve_etale_objects.EtalePlaceDef),
			"O is a subring of the ambient field",
			"of a nonzero member of the field it or its inverse lies in O",
			"O holds one of the base's charts")
		ambient := a.Have(
			"the ambient field is a field",
			"field_on(«separableField»)",
			By(curve_etale_objects.SeparableFieldOn.Read(curveFact)))
		ringsW := a.Have(
			"the chart rings of the source are subrings holding the "+
				"base's charts, inside its function field, a subfield",
			"subring(field_ring(«separableField»), fst(g.source)) ∧ "+
				"subring(field_ring(«separableField»), fst(snd(g.source))) ∧ "+
				"«geometricChart0» ⊆ fst(g.source) ∧ "+
				"«geometricChart1» ⊆ fst(snd(g.source)) ∧ "+
				"fst(g.source) ⊆ etale_chart_field(«separableField», g.source) ∧ "+
				"fst(snd(g.source)) ⊆ etale_chart_field(«separableField», g.source) ∧ "+
				"subfield(«separableField», etale_chart_field(«separableField», g.source))",
			BySets(arrows[0], curve_etale_objects.PlaceChartRings.Read(curveFact).At(W)))
		centred := a.Have(
			"O holds the chart of the base on which it holds the coordinate, "+
				"and z carries the chart ring of the source over it into O",
			"(X.coordinate ∈ O ⇒ «geometricChart0» ⊆ O ∧ image(z, fst(g.source)) ⊆ O) ∧ "+
				"(X.ambient.inv(X.coordinate) ∈ O ⇒ «geometricChart1» ⊆ O ∧ image(z, fst(snd(g.source))) ⊆ O)",
			By(isPlace, arrows[0], span[5], PlaceLiftCentre.Read(curveFact).At(O, W, z)))
		D, chosen := a.ObtainAs[Set[A]](
			"D, the chart ring of the source over the chart that R lies on",
			"∃D:set(A). "+
				"    R = fst(U) ∧ C = «geometricChart0» ∧ X.coordinate ∈ O ∧ D = fst(g.source) ∨ "+
				"    R = fst(snd(U)) ∧ "+
				"    C = «geometricChart1» ∧ "+
				"    X.ambient.inv(X.coordinate) ∈ O ∧ "+
				"    D = fst(snd(g.source))",
			chart.SplitDisj(
				LeftHolds(
					"R and C are the first charts: D is the first chart ring of the source",
					Given(func(b *Argument, first Fact) {
						b.Take(b.TermAs[Set[A]]("fst(g.source)"))
						b.Show(
							"the first chart ring",
							By(first))
					})),
				RightHolds(
					"R and C are the second charts: D is the second chart ring of the source",
					Given(func(b *Argument, second Fact) {
						b.Take(b.TermAs[Set[A]]("fst(snd(g.source))"))
						b.Show(
							"the second chart ring",
							By(second))
					}))))
		dParts := a.Conjuncts(
			a.Have(
				"D is a subring inside the function field of the source holding "+
					"C, which O holds; z carries D into O, and g and h carry R into D",
				"subring(field_ring(«separableField»), D) ∧ "+
					"C ⊆ D ∧ "+
					"C ⊆ O ∧ "+
					"D ⊆ etale_chart_field(«separableField», g.source) ∧ "+
					"image(z, D) ⊆ O ∧ "+
					"image(g.map, R) ⊆ D ∧ "+
					"image(h.map, R) ⊆ D",
				By(chosen, ringsW, centred, gEmbedding[3], gEmbedding[4], hEmbedding[3], hEmbedding[4])),
			"D is a subring of the ambient field",
			"it holds C",
			"O holds C",
			"D lies in the function field of the source",
			"z carries D into O",
			"g carries R into D",
			"so does h")
		zOnD := a.Have(
			"z is a ring homomorphism on D",
			"ring_homomorphism(restrict_ring(field_ring(«separableField»), D), "+
				"    field_ring(«separableField»), "+
				"    z)",
			By(
				zLift[1],
				dParts[0],
				dParts[3],
				comm_ring.SubringRestrict.At(fieldRing, D, fieldW),
				ring_homomorphism.RingHomRestrictSource.At(
					a.TermAs[RingOps[A]](
						"restrict_ring(field_ring(«separableField»), etale_chart_field(«separableField», g.source))"),
					fieldRing,
					z,
					D),
				module_record.RestrictRingTwice.At(fieldRing, fieldW, D)))
		N := a.TermAs[Set[A]]("preimage_on(D, z, «nonUnits»)")
		prime := a.Have(
			"the members of D that z sends to non-units of O form a prime ideal of D",
			"prime_ideal(restrict_ring(field_ring(«separableField»), D), preimage_on(D, z, «nonUnits»))",
			By(
				place[0],
				place[1],
				zOnD,
				dParts[4],
				valuation_ring.ValuationCentrePrime.Read(ambient).At(O, D, z)))
		holdsC := a.Have(
			"c lies in it: c lies in D and in O, z fixes it, and it is not a unit of O",
			"c ∈ preimage_on(D, z, «nonUnits»)",
			BySets(nonUnit, dParts[1], dParts[2], zLift[2], chosen))
		nonzero := a.Have(
			"so that ideal is not zero",
			"preimage_on(D, z, «nonUnits») ≠ {«separableField».zero}",
			BySets(holdsC, nonUnit))
		rational := a.Have(
			"a nonzero prime ideal of a chart ring of an object has the closed constants as residues",
			"rational_ideal(field_ring(«separableField»), "+
				"    algebraic_elements(X.ambient, X.constants), "+
				"    D, "+
				"    preimage_on(D, z, «nonUnits»))",
			By(
				chosen,
				prime,
				nonzero,
				arrows[0],
				curve_etale_objects.ChartPrimeResidues.Read(curveFact).At(W, N)))
		pulled := a.Have(
			"g and h pull it back to one subset of R: through z "+
				"they read the centres of x and of τ, which are one",
			Statement{
				Binders:    "∀u:A.",
				Hypotheses: []string{"u ∈ R"},
				Conclusion: "g.map(u) ∈ preimage_on(D, z, «nonUnits») ⇔ h.map(u) ∈ preimage_on(D, z, «nonUnits»)",
			},
			Derive(func(b *Argument) {
				b.FixAs[A]("u")
				inR := b.Assume()
				inD := b.Have(
					"g and h carry u into D",
					"g.map(u) ∈ D ∧ h.map(u) ∈ D",
					BySets(inR, dParts[5], dParts[6]))
				values := b.Have(
					"and z sends their values to x(u) and τ(u)",
					"z(g.map(u)) = x(u) ∧ z(h.map(u)) = τ(u)",
					By(span[6], span[7], functions.ComposeApply))
				b.Show(
					"so each lies in the ideal exactly when u lies in the centre of x, which is that of τ",
					BySets(inR, inD, values, centres))
			}))
		preimages := a.Have(
			"as sets",
			"{u:A | u ∈ R ∧ g.map(u) ∈ preimage_on(D, z, «nonUnits»)} = "+
				"{u:A | u ∈ R ∧ h.map(u) ∈ preimage_on(D, z, «nonUnits»)}",
			BySets(pulled))
		base := a.Have(
			"the closed constants are a subfield of the ambient field inside both charts of the base",
			"subfield(«separableField», algebraic_elements(X.ambient, X.constants)) ∧ "+
				"algebraic_elements(X.ambient, X.constants) ⊆ «geometricChart0» ∧ "+
				"algebraic_elements(X.ambient, X.constants) ⊆ «geometricChart1»",
			By(curve_etale_objects.BaseChartsRegular.Read(curveFact)))
		towers := a.Have(
			"the chart rings of U are towers of standard étale extensions of the base's charts",
			"standard_etale_tower(«separableField», «geometricChart0», fst(U)) ∧ "+
				"standard_etale_tower(«separableField», «geometricChart1», fst(snd(U)))",
			By(
				isObject,
				curve_etale_objects.EtaleCategoryObjectIff.At(F, t, chart0, chart1, U),
				curve_etale_objects.EtaleChartPairDef))
		ringsU := a.Have(
			"the function field of U is a subfield holding its chart rings",
			"subfield(«separableField», etale_chart_field(«separableField», U)) ∧ "+
				"fst(U) ⊆ etale_chart_field(«separableField», U) ∧ "+
				"fst(snd(U)) ⊆ etale_chart_field(«separableField», U)",
			BySets(isObject, curve_etale_objects.PlaceChartRings.Read(curveFact).At(U)))
		overChart := a.Have(
			"R is a tower over C, which holds the closed constants, inside the function field of U",
			"standard_etale_tower(«separableField», C, R) ∧ "+
				"algebraic_elements(X.ambient, X.constants) ⊆ C ∧ "+
				"R ⊆ etale_chart_field(«separableField», U)",
			By(chosen, towers, base, ringsU))
		fixC := a.Have(
			"g and h fix C, a chart of the base",
			"∀y:A. y ∈ C ⇒ g.map(y) = y ∧ h.map(y) = y",
			BySets(chosen, gEmbedding[2], hEmbedding[2]))
		agree := a.Have(
			"so g and h agree on R, by the rigidity of a tower at a rational ideal",
			"∀u:A. u ∈ R ⇒ g.map(u) = h.map(u)",
			Derive(func(b *Argument) {
				u := b.FixAs[A]("u")
				inR := b.Assume()
				b.Show(
					"both send the ideal's preimage to one set",
					By(
						base,
						ringsU,
						ringsW,
						overChart,
						gEmbedding[1],
						hEmbedding[1],
						fixC,
						dParts[0],
						dParts[5],
						dParts[6],
						rational,
						preimages,
						inR,
						etale_algebra.StandardEtaleTowerRationalRigid.Read(ambient).At(
							constants,
							C,
							R,
							fieldU,
							fieldW,
							D,
							N,
							gMap,
							hMap,
							u)))
			}))
		same := a.Have(
			"two morphisms into U that agree on a chart ring are equal",
			"g = h",
			By(
				span[0],
				span[1],
				span[2],
				span[3],
				span[4],
				agree,
				chosen,
				curve_etale_objects.EtaleMorphismsAgreeOnChart.Read(curveFact).At(g, h)))
		a.Show(
			"x and τ are z after one map",
			By(same, span[6], span[7]))
	}),
})}

// closedLiftExtends — at a place centred on a chart of the base, a lift to an object comes from a lift to a member of each covering family: the members of the chart ring R of the object that the lift x sends to non-units of the place form a nonzero prime, so maximal, ideal p, the ideal on R of a closed point P; the family has a member f with a closed point Q of its source over P, and the lift y of the place centred at the ideal N of Q on the matching chart ring B of the source, carried along f, has on R the centre of x, so it is x.
var closedLiftExtends = closedLiftExtendsThm{family.Add(registry.ProofEntry{
	Name: "closedLiftExtends",
	Key:  "prop_9f0e55ee1fe553b",
	Build: family.Theorem(Statement{
		Binders: "∀X:geometric_curve_on(A). " +
			"∀O:set(A). " +
			"∀U:prod(set(A), prod(set(A), set(A))). " +
			"∀S:set(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A)). " +
			"∀R C:set(A). " +
			"∀c:A. " +
			"∀x:(A → A).",
		Hypotheses: []string{
			"O ∈ «places»",
			"U ∈ «etaleSite».objects",
			"S ∈ «etaleCovers»(U)",
			"R = fst(U) ∧ C = «geometricChart0» ∧ X.coordinate ∈ O ∨ " +
				"R = fst(snd(U)) ∧ C = «geometricChart1» ∧ X.ambient.inv(X.coordinate) ∈ O",
			"c ∈ C ∧ c ≠ «separableField».zero ∧ ¬ring_unit(restrict_ring(field_ring(«separableField»), O), c)",
			"x ∈ «placeLifts»(O, U)",
		},
		Conclusion: "∃f:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A). ∃y:(A → A). " +
			"    f ∈ S ∧ y ∈ «placeLifts»(O, f.source) ∧ y ∘ f.map = x",
		Abbrev: Abbrev{
			// The non-units of O.
			{Name: "nonUnits", Text: "{a:A | " +
				"    a ∈ O ∧ ¬ring_unit(restrict_ring(field_ring(«separableField»), O), a)}"},
		},
	}, func(
		a *Argument,
		curveFact Fact,
		O *Expr[Set[A]],
		U *Expr[etaleChart],
		S *Expr[Set[etaleArrow]],
		R, C *Expr[Set[A]],
		c *Expr[A],
		x *Arrow[A, A],
		isPlace, isObject, covers, chart, nonUnit, lifted Fact,
	) {
		curveX := smooth_curve.ReadGeometricCurve(a, curveFact)
		t := curveX.Coordinate
		F := a.TermAs[FieldOps[A]]("«separableField»")
		fieldRing := a.TermAs[RingOps[A]]("field_ring(«separableField»)")
		chart0 := a.TermAs[Set[A]]("«geometricChart0»")
		chart1 := a.TermAs[Set[A]]("«geometricChart1»")
		fieldU := a.TermAs[Set[A]]("etale_chart_field(«separableField», U)")
		p := a.TermAs[Set[A]]("preimage_on(R, x, «nonUnits»)")
		ambient := a.Have(
			"the ambient field is a field",
			"field_on(«separableField»)",
			By(curve_etale_objects.SeparableFieldOn.Read(curveFact)))
		place := a.Conjuncts(
			a.Unfolded(
				a.Have(
					"O is a valuation ring of the ambient field holding a chart of the base",
					"etale_place(«separableField», «geometricChart0», «geometricChart1», O)",
					BySets(isPlace)),
				curve_etale_objects.EtalePlaceDef),
			"O is a subring of the ambient field",
			"of a nonzero member of the field it or its inverse lies in O",
			"O holds one of the base's charts")
		lift := a.Conjuncts(
			a.Unfolded(lifted, curve_etale_objects.EtalePlaceLiftsDef),
			"x is zero off the function field of U",
			"it is a ring homomorphism into the ambient field",
			"it fixes the base's charts",
			"it carries a chart ring of U into O")
		ringsU := a.Have(
			"the chart rings of U are subrings holding the base's charts, inside its function field",
			"subring(field_ring(«separableField»), fst(U)) ∧ "+
				"subring(field_ring(«separableField»), fst(snd(U))) ∧ "+
				"«geometricChart0» ⊆ fst(U) ∧ "+
				"«geometricChart1» ⊆ fst(snd(U)) ∧ "+
				"fst(U) ⊆ etale_chart_field(«separableField», U) ∧ "+
				"fst(snd(U)) ⊆ etale_chart_field(«separableField», U)",
			BySets(isObject, curve_etale_objects.PlaceChartRings.Read(curveFact).At(U)))
		centred := a.Have(
			"O holds the chart of the base on which it holds the "+
				"coordinate, and x carries the chart ring of U over it into O",
			"(X.coordinate ∈ O ⇒ «geometricChart0» ⊆ O ∧ image(x, fst(U)) ⊆ O) ∧ "+
				"(X.ambient.inv(X.coordinate) ∈ O ⇒ «geometricChart1» ⊆ O ∧ image(x, fst(snd(U))) ⊆ O)",
			By(isPlace, isObject, lifted, PlaceLiftCentre.Read(curveFact).At(O, U, x)))
		onR := a.Conjuncts(
			a.Have(
				"R is a subring inside the function field of U holding C, which O holds, and x carries R into O",
				"subring(field_ring(«separableField»), R) ∧ "+
					"C ⊆ R ∧ "+
					"C ⊆ O ∧ "+
					"R ⊆ etale_chart_field(«separableField», U) ∧ "+
					"image(x, R) ⊆ O",
				By(chart, ringsU, centred)),
			"R is a subring of the ambient field",
			"it holds C",
			"O holds C",
			"R lies in the function field of U",
			"x carries R into O")
		xOnR := a.Have(
			"x is a ring homomorphism on R",
			"ring_homomorphism(restrict_ring(field_ring(«separableField»), R), "+
				"    field_ring(«separableField»), "+
				"    x)",
			By(
				lift[1],
				onR[0],
				onR[3],
				comm_ring.SubringRestrict.At(fieldRing, R, fieldU),
				ring_homomorphism.RingHomRestrictSource.At(
					a.TermAs[RingOps[A]](
						"restrict_ring(field_ring(«separableField»), etale_chart_field(«separableField», U))"),
					fieldRing,
					x,
					R),
				module_record.RestrictRingTwice.At(fieldRing, fieldU, R)))
		prime := a.Have(
			"the centre p of x on R, the members it sends to non-units of O, is a prime ideal of R",
			"prime_ideal(restrict_ring(field_ring(«separableField»), R), preimage_on(R, x, «nonUnits»))",
			By(place[0], place[1], xOnR, onR[4], valuation_ring.ValuationCentrePrime.Read(ambient).At(O, R, x)))
		holdsC := a.Have(
			"c lies in p: x fixes c, a non-unit of O",
			"c ∈ preimage_on(R, x, «nonUnits»)",
			BySets(nonUnit, onR[1], onR[2], lift[2], chart))
		nonzero := a.Have(
			"so p is not zero",
			"preimage_on(R, x, «nonUnits») ≠ {«separableField».zero}",
			BySets(holdsC, nonUnit))
		maximal := a.Have(
			"a nonzero prime ideal of a chart ring of an object is maximal",
			"maximal_ideal(restrict_ring(field_ring(«separableField»), R), preimage_on(R, x, «nonUnits»))",
			By(
				chart,
				prime,
				nonzero,
				isObject,
				curve_etale_objects.ChartPrimeResidues.Read(curveFact).At(U, p)))
		onChart := a.Have(
			"R is a chart ring of U",
			"R = fst(U) ∨ R = fst(snd(U))",
			By(Normalized, chart))
		P, atP := a.UnpackAs[etalePoint](
			GroupPremises(
				isObject,
				onChart,
				maximal,
				nonzero,
				curve_etale_objects.ChartIdealPoint.Read(curveFact).At(U, R, p)),
			"P")
		point := a.Conjuncts(
			atP,
			"P is a closed point of U",
			"its first ideal is p when R is the first chart ring",
			"its second ideal is p when R is the second",
			"and it is the only such point")
		cover := a.Conjuncts(
			a.Unfolded(covers, curve_etale_objects.CurveEtaleCoverageDef),
			"S is finite",
			"its members are morphisms into U",
			"a closed point of U is the image of a closed point of a member")
		f, Q, reached := a.Unpack2As[etaleArrow, etalePoint](
			GroupPremises(point[0], cover[2].At(P)), "f", "Q")
		member := a.Conjuncts(
			reached,
			"f is a member of S",
			"Q is a closed point of its source",
			"f carries Q to P")
		V := a.TermAs[etaleChart]("f.source")
		arrow := a.Conjuncts(
			a.Have(
				"f is a morphism into U from an object, and its map an embedding of function fields",
				"f ∈ «etaleSite».morphisms ∧ "+
					"f.target = U ∧ "+
					"f.source ∈ «etaleSite».objects ∧ "+
					"etale_chart_embedding(«separableField», «geometricChart0», «geometricChart1», f.source, U, f.map)",
				By(
					member[0],
					cover[1].At(f),
					curve_etale_objects.EtaleCategoryMorphismIff.At(F, t, chart0, chart1, f))),
			"f is a morphism",
			"into U",
			"its source is an object",
			"its map is an embedding of function fields")
		embedding := a.Conjuncts(
			a.Unfolded(arrow[3], curve_etale_objects.EtaleChartEmbeddingDef),
			"the map of f is zero off the function field of U",
			"it is a ring homomorphism of the function fields",
			"it fixes the base's charts",
			"it carries the first chart ring of U into that of the source",
			"and the second into the second")
		idealsNonzero := a.Have(
			"the ideals of Q are not zero",
			"fst(Q) ≠ {«separableField».zero} ∧ snd(Q) ≠ {«separableField».zero}",
			By(GroupPremises(
				arrow[2], member[1], curve_etale_objects.PointIdealsNonzero.Read(curveFact).At(V, Q))))
		closedQ := a.Conjuncts(
			a.Unfolded(
				a.Unfolded(member[1], curve_etale_objects.EtaleChartPointsDef), smooth_curve.CurveClosedPointDef),
			"the first ideal of Q is the first chart ring or a maximal ideal of it",
			"the second ideal of Q is the second chart ring or a maximal ideal of it",
			"they are not both the whole ring",
			"they span one ideal of the overlap ring",
			"which is proper when both are")
		pulledBack := a.Have(
			"the ideals of P are the preimages under the map of f of those of Q",
			"{u:A | u ∈ fst(U) ∧ f.map(u) ∈ fst(Q)} = fst(P) ∧ "+
				"{u:A | u ∈ fst(snd(U)) ∧ f.map(u) ∈ snd(Q)} = snd(P)",
			By(
				a.Simplified(member[2], Fwd(curve_etale_objects.EtalePointImageDef)),
				arrow[1],
				pairs.Fst,
				pairs.Snd))
		ringsV := a.Have(
			"the chart rings of the source are subrings holding the base's charts",
			"subring(field_ring(«separableField»), fst(f.source)) ∧ "+
				"subring(field_ring(«separableField»), fst(snd(f.source))) ∧ "+
				"«geometricChart0» ⊆ fst(f.source) ∧ "+
				"«geometricChart1» ⊆ fst(snd(f.source))",
			By(arrow[2], curve_etale_objects.PlaceChartRings.Read(curveFact).At(V)))
		B, N, chosen := a.Obtain2As[Set[A], Set[A]](
			"B and N, the chart ring of the source and the ideal of Q over R",
			"∃B N:set(A). "+
				"    R = fst(U) ∧ C = «geometricChart0» ∧ X.coordinate ∈ O ∧ B = fst(f.source) ∧ N = fst(Q) ∨ "+
				"    R = fst(snd(U)) ∧ "+
				"    C = «geometricChart1» ∧ "+
				"    X.ambient.inv(X.coordinate) ∈ O ∧ "+
				"    B = fst(snd(f.source)) ∧ "+
				"    N = snd(Q)",
			chart.SplitDisj(
				LeftHolds(
					"R and C are the first charts: the first chart ring of the source and the first ideal of Q",
					Given(func(b *Argument, first Fact) {
						b.Take(b.TermAs[Set[A]]("fst(f.source)"))
						b.Take(b.TermAs[Set[A]]("fst(Q)"))
						b.Show(
							"the first chart ring and ideal",
							By(first))
					})),
				RightHolds(
					"R and C are the second charts: the second chart ring of the source and the second ideal of Q",
					Given(func(b *Argument, second Fact) {
						b.Take(b.TermAs[Set[A]]("fst(snd(f.source))"))
						b.Take(b.TermAs[Set[A]]("snd(Q)"))
						b.Show(
							"the second chart ring and ideal",
							By(second))
					}))))
		onB := a.Conjuncts(
			a.Have(
				"B is a chart ring of the source over C, a subring that holds the image of R",
				"(B = fst(f.source) ∧ C = «geometricChart0» ∨ B = fst(snd(f.source)) ∧ C = «geometricChart1») ∧ "+
					"subring(field_ring(«separableField»), B) ∧ "+
					"image(f.map, R) ⊆ B",
				By(chosen, ringsV, embedding[3], embedding[4])),
			"B lies over C",
			"B is a subring of the ambient field",
			"the map of f carries R into B")
		onN := a.Conjuncts(
			a.Have(
				"N is a nonzero ideal of B, B itself or maximal, and the map of f pulls it back to p",
				"N ≠ {«separableField».zero} ∧ "+
					"(N = B ∨ maximal_ideal(restrict_ring(field_ring(«separableField»), B), N)) ∧ "+
					"{u:A | u ∈ R ∧ f.map(u) ∈ N} = preimage_on(R, x, «nonUnits»)",
				By(chosen, idealsNonzero, closedQ[0], closedQ[1], pulledBack, point[1], point[2])),
			"N is not zero",
			"N is B or a maximal ideal of it",
			"its preimage on R is p")
		units := a.Have(
			"on C the members of N are the non-units of O: the "+
				"map of f and x fix C, and p is the preimage of N",
			"∀d:A. d ∈ C ⇒ (ring_unit(restrict_ring(field_ring(«separableField»), O), d) ⇔ d ∉ N)",
			Derive(func(b *Argument) {
				b.FixAs[A]("d")
				inC := b.Assume()
				fixed := b.Have(
					"d lies in R and in O, and the map of f and x fix it",
					"d ∈ R ∧ d ∈ O ∧ f.map(d) = d ∧ x(d) = d",
					BySets(inC, onR[1], onR[2], chart, embedding[2], lift[2]))
				b.Show(
					"d lies in N exactly when it lies in p",
					BySets(fixed, onN[2]))
			}))
		maximalN := a.Have(
			"N is a maximal ideal of B: it does not hold one, "+
				"which f.map sends from R, where p does not hold it",
			"maximal_ideal(restrict_ring(field_ring(«separableField»), B), N)",
			BySets(
				onB[1],
				onB[2],
				onN[1],
				onN[2],
				onR[0],
				prime,
				ring_homomorphism.MapOne.Read(embedding[1]),
				ring_ideal.PrimeIdealProper.At(
					a.TermAs[RingOps[A]]("restrict_ring(field_ring(«separableField»), R)"), p),
				comm_ring.SubringOne.At(fieldRing, R),
				comm_ring.SubringOne.At(fieldRing, B)))
		y, centredAtQ := a.UnpackAs[Fun[A, A]](
			GroupPremises(
				isPlace,
				arrow[2],
				onB[0],
				maximalN,
				onN[0],
				onR[2],
				units,
				PlaceLiftAtChartIdeal.Read(curveFact).At(O, V, B, C, N)),
			"y")
		yParts := a.Conjuncts(
			centredAtQ,
			"y is a lift of O to the source of f",
			"it carries B into O",
			"and sends exactly the members of N to non-units of O")
		composite := a.Have(
			"y after the map of f is a lift of O to U",
			"y ∘ f.map ∈ «placeLifts»(O, U)",
			By(
				arrow[0],
				arrow[1],
				yParts[0],
				curve_etale_objects.PlaceLiftAlongMorphism.At(F, t, chart0, chart1, O, f, y)))
		through := a.Have(
			"through the map of f, the centre of y on B is that of x on R",
			"∀u:A. u ∈ R ⇒ (y(f.map(u)) ∈ «nonUnits» ⇔ f.map(u) ∈ N)",
			Derive(func(b *Argument) {
				b.FixAs[A]("u")
				inR := b.Assume()
				inB := b.Have(
					"the map of f carries u into B, and y carries that into O",
					"f.map(u) ∈ B ∧ y(f.map(u)) ∈ O",
					BySets(inR, onB[2], yParts[1]))
				b.Show(
					"y sends it to a non-unit exactly when it lies in N",
					By(inB, yParts[2].At(b.TermAs[A]("f.map(u)"))))
			}))
		centres := a.Have(
			"so x and y after the map of f have one centre on R",
			"preimage_on(R, x, «nonUnits») = preimage_on(R, y ∘ f.map, «nonUnits»)",
			Simp(Fwd(functions.ComposeApply)),
			BySets(through, onN[2]))
		same := a.Have(
			"a lift is determined by its centre",
			"x = y ∘ f.map",
			By(
				isPlace,
				isObject,
				chart,
				nonUnit,
				lifted,
				composite,
				centres,
				Read(liftDeterminedByCentre, curveFact).At(O, U, R, C, c, x, a.TermAs[Fun[A, A]]("y ∘ f.map"))))
		a.Take(f)
		a.Take(y)
		a.Show(
			"f with the lift y, which the map of f carries to x",
			By(member[0], yParts[0], same))
	}),
})}

// PlaceLiftExtends — A lift of a place to an object comes from a lift to a member of each covering family of the object. At the generic place, the whole ambient field, any member serves (genericLiftExtends). Any other place is centred on the chart of the base on which it holds the coordinate or its inverse: a nonzero member of that chart is not a unit of it, else it would be the whole field (unitChartPlaceWhole), and the lift extends there (closedLiftExtends).
var PlaceLiftExtends = placeLiftExtendsThm{family.Add(registry.ProofEntry{
	Name: "PlaceLiftExtends",
	Key:  "prop_454fdac4ccd006d5",
	Build: family.Theorem(Statement{
		Binders: "∀X:geometric_curve_on(A). " +
			"∀O:set(A). " +
			"∀U:prod(set(A), prod(set(A), set(A))). " +
			"∀S:set(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A)). " +
			"∀x:(A → A).",
		Hypotheses: []string{
			"O ∈ «places»",
			"U ∈ «etaleSite».objects ∧ S ∈ «etaleCovers»(U) ∧ x ∈ «placeLifts»(O, U)",
		},
		Conclusion: "∃f:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A). ∃y:(A → A). " +
			"    f ∈ S ∧ y ∈ «placeLifts»(O, f.source) ∧ y ∘ f.map = x",
	}, func(
		a *Argument,
		curveFact Fact,
		O *Expr[Set[A]],
		U *Expr[etaleChart],
		S *Expr[Set[etaleArrow]],
		x *Arrow[A, A],
		isPlace, given Fact,
	) {
		parts := a.Conjuncts(
			given,
			"U is an object",
			"S covers U",
			"x is a lift of O to U")
		a.Cases(a.Term("O = «separableField».carrier"))
		a.When(
			"O is the generic place: the lift extends along any member of S",
			func(b *Argument, generic Fact) {
				b.Show(
					"the generic place",
					By(
						Normalized,
						generic,
						parts[0],
						parts[1],
						parts[2],
						Read(genericLiftExtends, curveFact).At(U, S, x)))
			})
		a.Otherwise(
			"O is a smaller place, centred on a chart of the base",
			func(b *Argument, special Fact) {
				centred := b.Conjuncts(
					GroupPremises(isPlace, parts[0], parts[2], PlaceLiftCentre.Read(curveFact).At(O, U, x)),
					"O holds the coordinate or its inverse",
					"when it holds the coordinate it holds the base's first chart",
					"when it holds the inverse it holds the base's second chart")
				R, C, chart := b.Obtain2As[Set[A], Set[A]](
					"R and C, the chart ring of U and the chart of the "+
						"base on which O holds the coordinate or its inverse",
					"∃R C:set(A). "+
						"    R = fst(U) ∧ C = «geometricChart0» ∧ X.coordinate ∈ O ∨ "+
						"    R = fst(snd(U)) ∧ C = «geometricChart1» ∧ X.ambient.inv(X.coordinate) ∈ O",
					centred[0].SplitDisj(
						LeftHolds(
							"O holds the coordinate: the first charts",
							Given(func(c *Argument, first Fact) {
								c.Take(c.TermAs[Set[A]]("fst(U)"))
								c.Take(c.TermAs[Set[A]]("«geometricChart0»"))
								c.Show(
									"the first charts",
									By(first))
							})),
						RightHolds(
							"O holds the inverse of the coordinate: the second charts",
							Given(func(c *Argument, second Fact) {
								c.Take(c.TermAs[Set[A]]("fst(snd(U))"))
								c.Take(c.TermAs[Set[A]]("«geometricChart1»"))
								c.Show(
									"the second charts",
									By(second))
							}))))
				onBase := b.Have(
					"C is a chart of the base",
					"C = «geometricChart0» ∨ C = «geometricChart1»",
					By(chart))
				c, nonUnit := b.ObtainAs[A](
					"c, a nonzero member of C that is not a unit of O: else O would be the whole field",
					"∃c:A. "+
						"    c ∈ C ∧ "+
						"    c ≠ «separableField».zero ∧ "+
						"    ¬ring_unit(restrict_ring(field_ring(«separableField»), O), c)",
					By(special, isPlace, onBase, Read(unitChartPlaceWhole, curveFact).At(O, C)))
				b.Show(
					"the lift centred on C",
					By(
						isPlace,
						parts[0],
						parts[1],
						chart,
						nonUnit,
						parts[2],
						Read(closedLiftExtends, curveFact).At(O, U, S, R, C, c, x)))
			})
	}),
	Reading: "This is the clause of site_point that reads the coverage, at every place: the " +
		"generic one, whose valuation ring is the whole field, and those over closed points. The " +
		"lift y is an embedding of the function field of the member's source, zero off it, and y " +
		"∘ f.map = x is an equation of functions on the whole type. For the empty covering family " +
		"the statement would be false; no object has one, every object having closed points.",
})}
