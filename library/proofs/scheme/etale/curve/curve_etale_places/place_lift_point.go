// place_lift_point.go — a place of the ambient field whose non-units on a
// chart of the geometric curve are those of a closed point of an object
// above it lifts to the object, centred at that point: the chart ring of the
// object is a tower of standard étale extensions of the chart, and the tower
// lifts into a valuation ring of the algebraically closed M that dominates
// the place.

package curve_etale_places

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_element"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/galois_correspondence"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/separable_closure"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/valuation_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/etale_algebra"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/integral_element"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_evaluation"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_away"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_ideal"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/subring_localization"
	"github.com/euc-ai/xugo/library/proofs/scheme/algebraic_curve"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/curve/curve_etale_objects"
	"github.com/euc-ai/xugo/library/proofs/scheme/geometric_curve"
	"github.com/euc-ai/xugo/library/proofs/scheme/smooth_curve"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/registry"
)

// PlaceLiftAtChartIdeal — a place whose non-units on a chart C of the base are
// the members there of a nonzero maximal ideal P of the chart ring R of an
// object above C lifts to the object, carrying R into the place with P as the
// members it sends to non-units. The place lies in a valuation ring W of M
// that meets the separable closure in the place; R is a tower of standard étale
// extensions of the Dedekind chart C and P a rational ideal of it, so the
// tower lifts into W fixing C; the lift fixes the fractions of C, the
// geometric function field, so it sends the function field of the object
// into the separable closure, where W is the place; set to zero off that
// function field, it is the lift.
var PlaceLiftAtChartIdeal = placeLiftAtChartIdealThm{family.Add(registry.ProofEntry{
	Name: "PlaceLiftAtChartIdeal",
	Key:  "prop_6d44924e733653db",
	Build: family.Theorem(Statement{
		Binders: "∀X:geometric_curve_on(A). " +
			"∀O:set(A). " +
			"∀U:prod(set(A), prod(set(A), set(A))). " +
			"∀R C P:set(A).",
		Hypotheses: []string{
			"O ∈ «places»",
			"U ∈ «etaleSite».objects",
			"R = fst(U) ∧ C = «geometricChart0» ∨ R = fst(snd(U)) ∧ C = «geometricChart1»",
			"maximal_ideal(restrict_ring(field_ring(«separableField»), R), P)",
			"P ≠ {«separableField».zero}",
			"C ⊆ O",
			"∀a:A. a ∈ C ⇒ (ring_unit(«placeRing», a) ⇔ a ∉ P)",
		},
		Conclusion: "∃y:(A → A). " +
			"    y ∈ «placeLifts»(O, U) ∧ " +
			"    image(y, R) ⊆ O ∧ " +
			"    (∀v:A. v ∈ R ⇒ (ring_unit(«placeRing», y(v)) ⇔ v ∉ P))",
		Abbrev: Abbrev{
			// The place as a ring, and its non-units.
			{Name: "placeRing", Text: "restrict_ring(field_ring(«separableField»), O)"},
			{Name: "placeIdeal", Text: "{a:A | a ∈ O ∧ ¬ring_unit(«placeRing», a)}"},
			// The fractions of the chart ring R.
			{Name: "fractions", Text: "subring_localization(field_ring(«separableField»), " +
				"    R, " +
				"    {«separableField».zero})"},
		},
	}, func(
		a *Argument,
		curveFact Fact,
		O *Expr[Set[A]],
		U *Expr[etaleChart],
		R, C, P *Expr[Set[A]],
		given Fact,
	) {
		curveX := smooth_curve.ReadGeometricCurve(a, curveFact)
		M := curveX.Ambient
		t := curveX.Coordinate
		closed := a.Simplified(curveX.Closed)
		F := a.TermAs[FieldOps[A]]("«separableField»")
		ambient := a.TermAs[FieldOps[A]]("X.ambient")
		ringF := a.TermAs[RingOps[A]]("field_ring(«separableField»)")
		ringM := a.TermAs[RingOps[A]]("field_ring(X.ambient)")
		closure := a.TermAs[Set[A]]("«closure»")
		k := a.TermAs[Set[A]]("algebraic_elements(X.ambient, X.constants)")
		K := a.TermAs[Set[A]]("«geometricField»")
		fieldOfU := a.TermAs[Set[A]]("etale_chart_field(«separableField», U)")
		overlapOfU := a.TermAs[Set[A]]("snd(snd(U))")
		fractions := a.TermAs[Set[A]]("«fractions»")
		zeroF := a.TermAs[A]("«separableField».zero")
		parts := a.Conjuncts(
			given,
			"O is a place",
			"U is an object",
			"R is the first chart ring over the first chart, or the second over the second",
			"P is a maximal ideal of R",
			"P is not zero",
			"O holds the chart C",
			"the members of C that are units of O are those off P")
		isPlace, object, which, maximal, nonzero, cInO, unitsOnC :=
			parts[0],
			parts[1],
			parts[2],
			parts[3],
			parts[4],
			parts[5],
			parts[6]
		separable := a.Conjuncts(
			a.Have(
				"the ambient field of the site is a field, on a subfield of M",
				"field_on(«separableField») ∧ subfield(X.ambient, «closure»)",
				By(curve_etale_objects.SeparableFieldOn.Read(curveFact))),
			"the ambient field is a field",
			"the separable closure is a subfield of M")
		fieldF, closureIn := separable[0], separable[1]
		rings := a.Conjuncts(
			GroupPremises(object, curve_etale_objects.PlaceChartRings.Read(curveFact).At(U)),
			"the ambient field is a field",
			"the first chart ring of U is a subring",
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
					"U is a chart pair over the base",
					"etale_chart_pair(«separableField», X.coordinate, «geometricChart0», «geometricChart1», U)",
					By(
						object,
						curve_etale_objects.EtaleCategoryObjectIff.At(
							F,
							t,
							a.TermAs[Set[A]]("«geometricChart0»"),
							a.TermAs[Set[A]]("«geometricChart1»"),
							U))),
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
		curve := a.Have(
			"the geometric function field is that of a curve over its line, a subfield of M",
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
				geometric_curve.GeometricCurveOverLine.Read(M).At(
					curveX.Functions,
					curveX.Constants,
					curveX.Chart0,
					curveX.Chart1,
					curveX.Overlap,
					t)))
		fractionsBoth := a.Conjuncts(
			GroupPremises(
				curve,
				algebraic_curve.FractionFieldBothCharts.At(
					a.TermAs[FieldOps[A]]("«geometricFunctionField»"),
					k,
					a.TermAs[Set[A]]("«geometricChart0»"),
					a.TermAs[Set[A]]("«geometricChart1»"),
					a.TermAs[Set[A]]("«geometricOverlap»"),
					t)),
			"the geometric function field is made of fractions of the base's first chart",
			"and of its second",
			"and of its overlap")
		commR := a.Have(
			"R is a subring of the ambient field, a commutative ring, and P a prime ideal of it",
			"subring(field_ring(«separableField»), R) ∧ "+
				"comm_ring_on(restrict_ring(field_ring(«separableField»), R)) ∧ "+
				"prime_ideal(restrict_ring(field_ring(«separableField»), R), P)",
			Derive(func(b *Argument) {
				subringR := b.Have(
					"R is one of the chart rings of U",
					"subring(field_ring(«separableField»), R)",
					By(which, rings[1], rings[2]))
				commutative := b.Have(
					"so a commutative ring",
					"comm_ring_on(restrict_ring(field_ring(«separableField»), R))",
					By(subringR, comm_ring.SubringRingOn.Read(Read(field.RingOn, fieldF)).At(R)))
				b.Show(
					"in which a maximal ideal is prime",
					By(subringR, commutative, maximal, ring_ideal.MaximalIsPrime.Read(commutative).At(P)))
			}))
		rational := a.Have(
			"P, a nonzero prime of a chart ring of U, is a rational ideal of it",
			"rational_ideal(field_ring(«separableField»), algebraic_elements(X.ambient, X.constants), R, P)",
			By(
				which,
				commR,
				nonzero,
				GroupPremises(object, curve_etale_objects.ChartPrimeResidues.Read(curveFact).At(U, P))))
		chart := a.Conjuncts(
			a.Have(
				"R is a tower over C, a Dedekind chart holding the constants with the "+
					"geometric function field as fractions, and inverts to the overlap ring",
				"standard_etale_tower(«separableField», C, R) ∧ "+
					"algebraic_elements(X.ambient, X.constants) ⊆ C ∧ "+
					"dedekind_chart(«separableField», algebraic_elements(X.ambient, X.constants), C) ∧ "+
					"R ⊆ snd(snd(U)) ∧ "+
					"(∃u:A. "+
					"    u ∈ R ∧ "+
					"    u ≠ «separableField».zero ∧ "+
					"    snd(snd(U)) = ring_away(field_ring(«separableField»), R, u)) ∧ "+
					"(∀c:A. c ∈ «geometricField» ⇒ ∃p q:A. p ∈ C ∧ q ∈ C ∧ q ≠ «separableField».zero ∧ c * q = p)",
				which.SplitDisj(
					LeftHolds(
						"the first chart ring over the first chart, which t inverts to the overlap ring",
						Given(func(b *Argument, first Fact) {
							nonzeroT := b.Have(
								"t is not zero, its product with its inverse being one",
								"X.coordinate ≠ «separableField».zero",
								ByArith(M, rings[10]))
							b.Show(
								"from the tower over the first chart and the fractions of the first chart",
								By(
									first,
									towers[2],
									base[2],
									base[4],
									rings[6],
									rings[8],
									nonzeroT,
									rings[11],
									fractionsBoth[0],
									field.FractionFieldCarrierDef))
						})),
					RightHolds(
						"the second chart ring over the second chart, which the inverse of t inverts to the overlap ring",
						Given(func(b *Argument, second Fact) {
							tInM := b.Have(
								"t lies in the first chart ring of U, inside M",
								"X.coordinate ∈ X.ambient.carrier",
								BySets(closureIn, rings[1], rings[8], comm_ring.SubringSubset, field.SubfieldSubset))
							nonzeroInverse := b.Have(
								"the inverse of t is not zero, its product with t being one",
								"X.ambient.inv(X.coordinate) ≠ «separableField».zero",
								ByArith(M, rings[10], tInM))
							b.Show(
								"from the tower over the second chart and the fractions of the second chart",
								By(
									second,
									towers[3],
									base[3],
									base[5],
									rings[7],
									rings[9],
									nonzeroInverse,
									rings[12],
									fractionsBoth[1],
									field.FractionFieldCarrierDef))
						})))),
			"R is a tower over C",
			"C holds the constants",
			"C is a Dedekind chart over them",
			"R lies in the overlap ring of U",
			"the overlap ring of U is R with a nonzero member inverted",
			"the geometric function field is made of fractions of C")
		u, away := a.UnpackAs[A](chart[4], "u")
		awayParts := a.Conjuncts(
			away,
			"u lies in R",
			"u is not zero",
			"the overlap ring of U is R with u inverted")
		fracR := a.Have(
			"the fractions of R are a subfield of the ambient field holding "+
				"R, the function field of U and the geometric function field",
			"subfield(«separableField», «fractions») ∧ "+
				"R ⊆ «fractions» ∧ "+
				"etale_chart_field(«separableField», U) ⊆ «fractions» ∧ "+
				"«geometricField» ⊆ etale_chart_field(«separableField», U) ∧ "+
				"R ⊆ etale_chart_field(«separableField», U)",
			Derive(func(b *Argument) {
				adjoined := b.Conjuncts(
					b.Have(
						"the fractions of R are the subfield of the ambient field R generates, which holds R",
						"subfield(«separableField», «fractions») ∧ R ⊆ «fractions»",
						By(
							fieldF,
							commR,
							subring_localization.SubringLocalizationAtZero.At(F, R),
							integral_element.SubringFractionField.At(F, R))),
					"the fractions of R are a subfield",
					"holding R")
				inverse := b.Have(
					"u lies in the ambient field, and its inverse among the fractions of R",
					"u ∈ «separableField».carrier ∧ «separableField».inv(u) ∈ «fractions»",
					Derive(func(c *Argument) {
						inFractions := c.Have(
							"u lies among the fractions of R",
							"u ∈ «fractions»",
							BySets(awayParts[0], adjoined[1]))
						c.Show(
							"a subfield holds the inverse, inside the ambient field",
							BySets(
								inFractions,
								adjoined[0],
								field.SubfieldInv.At(F, fractions, u),
								field.SubfieldSubset.At(F, fractions)))
					}))
				overlap := b.Have(
					"the overlap ring of U, R with u inverted, lies among the fractions of R",
					"snd(snd(U)) ⊆ «fractions»",
					By(
						fieldF,
						awayParts[2],
						adjoined[0],
						adjoined[1],
						inverse,
						awayParts[1],
						field.SubfieldSubring.Read(fieldF).At(fractions),
						ring_away.RingAwayLeast.At(F, R, fractions, u)))
				inside := b.Have(
					"so the function field of U, the subfield its "+
						"overlap ring generates, lies among the fractions of R",
					"etale_chart_field(«separableField», U) ⊆ «fractions»",
					Unfold(curve_etale_objects.EtaleChartFieldDef),
					By(
						fieldF,
						rings[3],
						subring_localization.SubringLocalizationAtZero.At(F, overlapOfU),
						adjoined[0],
						overlap,
						set_order.EmptySubset.At(fractions),
						algebraic_element.AdjoinLeast.At(F, overlapOfU, b.TermAs[Set[A]]("∅"), fractions)))
				geometric := b.Conjuncts(
					GroupPremises(object, curve_etale_objects.EtaleChartIsCurve.Read(curveFact).At(U)),
					"its function field is a subfield of M",
					"that holds the geometric function field",
					"and is finite over it",
					"the nonzero ideals of its chart rings are invertible",
					"it has infinitely many closed points",
					"each closed point has an order function with a uniformizer",
					"a nonzero function has finitely many zeros and poles")
				b.Show(
					"and the function field of U holds the geometric function field and R",
					BySets(adjoined[0], inside, geometric[1], chart[3], rings[14]))
			}))
		place := a.Have(
			"O is a valuation ring of the ambient field",
			"subring(field_ring(«separableField»), O) ∧ "+
				"(∀x:A. "+
				"    x ∈ «separableField».carrier ∧ x ≠ «separableField».zero ⇒ "+
				"    x ∈ O ∨ «separableField».inv(x) ∈ O)",
			By(isPlace, curve_etale_objects.EtalePlaceDef))
		placeParts := a.Conjuncts(
			place,
			"O is a subring of the ambient field",
			"it is a valuation ring of it")
		ideal := a.Have(
			"the non-units of O are an ideal of it",
			"ring_ideal(«placeRing», «placeIdeal»)",
			By(fieldF, place, At(valuation_ring.ValuationNonunitsIdeal, F, O)))
		commO := a.Have(
			"O is a commutative ring",
			"comm_ring_on(«placeRing»)",
			By(placeParts[0], comm_ring.SubringRingOn.Read(Read(field.RingOn, fieldF)).At(O)))
		inM := a.Have(
			"read in M, O is a subring and its non-units an ideal of it not holding one",
			"subring(field_ring(X.ambient), O) ∧ "+
				"ring_ideal(restrict_ring(field_ring(X.ambient), O), «placeIdeal») ∧ "+
				"X.ambient.one ∉ «placeIdeal» ∧ "+
				"O ⊆ «closure»",
			Derive(func(b *Argument) {
				laws := b.Simplified(place, Fwd(comm_ring.SubringDef))
				ringO := b.Have(
					"the subring laws do not see where the ring is restricted",
					"subring(field_ring(X.ambient), O) ∧ O ⊆ «closure»",
					Simp(Fwd(comm_ring.SubringDef)),
					BySets(laws, closureIn, field.SubfieldSubset.At(ambient, closure)))
				b.Show(
					"one is a unit of O, and the ideal of non-units does not see where the ring is restricted",
					By(
						ringO,
						ideal,
						Read(ring_ideal.OneUnit, commO),
						field.RestrictFieldRecords.At(ambient, closure, O)))
			}))
		W, dominating := a.ObtainAs[Set[A]](
			"a valuation ring W of M holding O in which no non-unit of O is a unit",
			"∃W:set(A). "+
				"    subring(field_ring(X.ambient), W) ∧ "+
				"    O ⊆ W ∧ "+
				"    (∀x:A. x ∈ X.ambient.carrier ∧ x ≠ X.ambient.zero ⇒ x ∈ W ∨ X.ambient.inv(x) ∈ W) ∧ "+
				"    (∀x:A. x ∈ «placeIdeal» ⇒ ¬ring_unit(restrict_ring(field_ring(X.ambient), W), x))",
			By(M, inM, valuation_ring.ValuationRingDominates.Read(M).At(O, a.TermAs[Set[A]]("«placeIdeal»"))),
			Named("W"))
		dom := a.Conjuncts(
			dominating,
			"W is a subring of M",
			"it holds O",
			"it is a valuation ring of M",
			"the non-units of O stay non-units in W")
		ringOfW := a.TermAs[RingOps[A]]("restrict_ring(field_ring(X.ambient), W)")
		placeRing := a.TermAs[RingOps[A]]("«placeRing»")
		oInW := a.Have(
			"each member of O lies in W",
			"∀z:A. z ∈ O ⇒ z ∈ W",
			BySets(dom[1]))
		units := a.Have(
			"a member of O is a unit of O exactly when it is one of W",
			"∀x:A. x ∈ O ⇒ (ring_unit(«placeRing», x) ⇔ ring_unit(restrict_ring(field_ring(X.ambient), W), x))",
			Derive(func(b *Argument) {
				x := b.FixAs[A]("x")
				inO := b.Assume()
				b.Show(
					"an inverse in O is one in W, and a non-unit of O is one of W",
					By(
						inO,
						oInW,
						dom[3].At(x),
						At(ring_ideal.RingUnitDef.Inst[A](), placeRing, x),
						At(ring_ideal.RingUnitDef.Inst[A](), ringOfW, x)))
			}))
		meets := a.Have(
			"W meets the separable closure in O",
			"∀x:A. x ∈ W ∧ x ∈ «closure» ⇒ x ∈ O",
			Derive(func(b *Argument) {
				x := b.FixAs[A]("x")
				both := b.Conjuncts(
					b.Assume(),
					"x lies in W",
					"x lies in the separable closure")
				outside := b.SupposeNot()
				inverseX := b.TermAs[A]("X.ambient.inv(x)")
				members := b.Have(
					"x lies in M and is not zero, zero lying in O",
					"x ∈ X.ambient.carrier ∧ x ≠ X.ambient.zero",
					Derive(func(c *Argument) {
						inM2 := c.Have(
							"x lies in M",
							"x ∈ X.ambient.carrier",
							BySets(both[1], closureIn, field.SubfieldSubset.At(ambient, closure)))
						c.Show(
							"and is not zero, which O holds",
							By(Normalized, inM2, outside, placeParts[0], comm_ring.SubringZero.At(ringF, O)))
					}))
				facts := b.Have(
					"so the inverse of x lies in O, with x times it one",
					"X.ambient.inv(x) ∈ O ∧ "+
						"X.ambient.inv(x) * x = X.ambient.one ∧ "+
						"X.ambient.inv(x) ∈ X.ambient.carrier",
					By(
						both[1],
						members,
						outside,
						placeParts[1].At(x),
						field.InvIn.Read(M).AsFact().At(x),
						field.MulLeftInverseOn.Read(M).AsFact().At(x)))
				nonunit := b.Have(
					"the inverse of x is a non-unit of O, or x, its own inverse's inverse, would lie in O",
					"X.ambient.inv(x) ∈ «placeIdeal»",
					Derive(func(c *Argument) {
						unit := c.SupposeNot()
						v, partner := c.ObtainAs[A](
							"an inverse v of x⁻¹ in O",
							"∃v:A. v ∈ O ∧ X.ambient.inv(x) * v = X.ambient.one",
							By(facts, unit, At(ring_ideal.RingUnitDef.Inst[A](), placeRing, inverseX)),
							Named("v"))
						held := c.Conjuncts(
							partner,
							"v lies in O",
							"x⁻¹ v is one")
						inverses := c.Conjuncts(
							facts,
							"x⁻¹ lies in O",
							"x⁻¹ x is one",
							"x⁻¹ lies in M")
						inT := c.Have(
							"v lies in M",
							"v ∈ X.ambient.carrier",
							BySets(held[0], inM, closureIn, field.SubfieldSubset.At(ambient, closure)))
						same := c.Have(
							"v is x, both inverse to x⁻¹: v = v x⁻¹ x = x x⁻¹ v = x",
							"v = x",
							ByArith(M, Scaled(x, held[1]), Scaled(v, inverses[1]), members, inT, inverses[2]))
						c.Show(
							"then x would lie in O",
							By(Normalized, partner, same, outside))
					}))
				b.Show(
					"but in W, which holds x, it is a unit",
					By(
						nonunit,
						facts,
						both[0],
						oInW.At(inverseX),
						dom[3].At(inverseX),
						At(ring_ideal.RingUnitDef.Inst[A](), ringOfW, inverseX)))
			}))
		kInM := a.Have(
			"the constants are a subfield of M",
			"subfield(X.ambient, algebraic_elements(X.ambient, X.constants))",
			By(closureIn, base[0], field.SubfieldTrans.At(ambient, closure, k)))
		cInW := a.Have(
			"W holds C, and the members of C that are units of W are those off P",
			"C ⊆ W ∧ (∀a:A. a ∈ C ⇒ (ring_unit(restrict_ring(field_ring(X.ambient), W), a) ⇔ a ∉ P))",
			Derive(func(b *Argument) {
				inclusion := b.Have(
					"C lies in O, inside W",
					"C ⊆ W",
					BySets(cInO, dom[1]))
				pointwise := b.Have(
					"each member of C lies in O",
					"∀a:A. a ∈ C ⇒ a ∈ O",
					BySets(cInO))
				b.Show(
					"and on C the units of O are those of W",
					By(inclusion, pointwise, unitsOnC, units))
			}))
		y, lifted := a.ObtainAs[Fun[A, A]](
			"the tower R over C lifts into W at P, fixing C",
			"∃y:(A → A). "+
				"    ring_homomorphism(restrict_ring(field_ring(X.ambient), «fractions»), "+
				"        field_ring(X.ambient), "+
				"        y) ∧ "+
				"    (∀x:A. x ∈ C ⇒ y(x) = x) ∧ "+
				"    (∀x:A. x ∈ R ⇒ y(x) ∈ W ∧ (ring_unit(restrict_ring(field_ring(X.ambient), W), y(x)) ⇔ x ∉ P))",
			By(
				M,
				closed,
				closureIn,
				kInM,
				chart[1],
				chart[2],
				chart[0],
				rational,
				dom[0],
				dom[2],
				cInW,
				At(etale_algebra.StandardEtaleTowerValuationLift, ambient, closure, k, C, R, P, W)),
			Named("y"))
		lift := a.Conjuncts(
			lifted,
			"y is a homomorphism of the fractions of R into M",
			"it fixes C",
			"it carries R into W, sending to non-units exactly the members of P")
		cInR := a.Conjuncts(
			GroupPremises(fieldF, chart[0], etale_algebra.StandardEtaleTowerSubring.At(F, C, R)),
			"R is a subring",
			"it holds C")
		zeroM := a.TermAs[A]("X.ambient.zero")
		ringOfFractionsM := a.TermAs[RingOps[A]]("restrict_ring(field_ring(X.ambient), «fractions»)")
		ringOfFieldM := a.TermAs[RingOps[A]](
			"restrict_ring(field_ring(X.ambient), etale_chart_field(«separableField», U))")
		ringOfFieldF := a.TermAs[RingOps[A]](
			"restrict_ring(field_ring(«separableField»), etale_chart_field(«separableField», U))")
		inFractions := a.Have(
			"the geometric function field and C lie among the fractions of R",
			"«geometricField» ⊆ «fractions» ∧ C ⊆ «fractions»",
			BySets(fracR, cInR[1]))
		fixesK := a.Have(
			"y fixes the geometric function field, made of fractions of C",
			"∀c:A. c ∈ «geometricField» ⇒ y(c) = c",
			Derive(func(b *Argument) {
				c := b.FixAs[A]("c")
				member := b.Assume()
				p, q, fraction := b.Obtain2As[A, A](
					"write c as a fraction p / q of C",
					"∃p q:A. p ∈ C ∧ q ∈ C ∧ q ≠ «separableField».zero ∧ c * q = p",
					By(member, chart[5].At(c)),
					Named("p", "q"))
				parts := b.Conjuncts(
					fraction,
					"p lies in C",
					"q lies in C",
					"q is not zero",
					"c q = p")
				members := b.Have(
					"c and q lie among the fractions of R, inside M",
					"c ∈ «fractions» ∧ q ∈ «fractions» ∧ c ∈ X.ambient.carrier ∧ q ∈ X.ambient.carrier",
					BySets(
						member,
						parts[1],
						inFractions,
						fracR,
						closureIn,
						field.SubfieldSubset.At(F, fractions),
						field.SubfieldSubset.At(ambient, closure)))
				values := b.Have(
					"y keeps the product of c and q and fixes p and q, its value at c lying in M",
					"y(c * q) = y(c) * y(q) ∧ y(p) = p ∧ y(q) = q ∧ y(c) ∈ X.ambient.carrier",
					By(
						members,
						parts[0],
						parts[1],
						lift[1].At(p),
						lift[1].At(q),
						ring_homomorphism.MapMul.Read(lift[0]).AsFact().At(c, q),
						ring_homomorphism.MapIn.Read(lift[0]).AsFact().At(c)))
				b.Show(
					"so y(c) q = p = c q, and the nonzero q cancels",
					ByArith(M, values, members, parts[2], parts[3]))
			}))
		lands := a.Have(
			"y sends the function field of U into the separable closure, a "+
				"member's image being a root of its separable minimal polynomial",
			"∀v:A. v ∈ etale_chart_field(«separableField», U) ⇒ y(v) ∈ «closure»",
			Derive(func(b *Argument) {
				v := b.FixAs[A]("v")
				inField := b.Assume()
				where := b.Conjuncts(
					b.Have(
						"v lies in the separable closure, in M and among the fractions of R",
						"v ∈ «closure» ∧ v ∈ X.ambient.carrier ∧ v ∈ «fractions»",
						BySets(
							inField,
							fracR,
							rings[13],
							closureIn,
							field.SubfieldSubset.At(F, fieldOfU),
							field.SubfieldSubset.At(ambient, closure))),
					"v lies in the separable closure",
					"v lies in M",
					"v lies among the fractions of R")
				separableV := b.Have(
					"v is separable over the geometric function field: algebraic, with a separable minimal polynomial",
					"algebraic_over(X.ambient, «geometricField», v) ∧ "+
						"polynomial_separable(restrict_ring(field_ring(X.ambient), «geometricField»), "+
						"    minimal_polynomial(X.ambient, «geometricField», v))",
					By(
						b.Unfolded(where[0], separable_closure.SeparableClosureDef),
						galois_correspondence.SeparableOverDef))
				spec := b.Conjuncts(
					GroupPremises(
						curve,
						where[1],
						separableV,
						algebraic_element.MinimalPolynomialSpec.Read(M).AsFact().At(K, v)),
					"μ has its coefficients in the geometric function field",
					"μ is monic",
					"v is a root of μ",
					"μ has the least degree of the polynomials vanishing at v")
				μ := b.TermAs[Fun[Nat, A]]("minimal_polynomial(X.ambient, «geometricField», v)")
				fixedμ := b.Have(
					"y fixes the coefficients of μ",
					"(λi:num. y(minimal_polynomial(X.ambient, «geometricField», v, i))) = "+
						"minimal_polynomial(X.ambient, «geometricField», v)",
					Derive(func(c *Argument) {
						c.Do(Funext())
						c.FixAs[Nat]("i")
						c.Show(
							"each coefficient lies in the geometric function field",
							By(spec[0], fixesK, polynomial.PolynomialOverDef.At(zeroM, K, μ)))
					}))
				overFractions := b.Have(
					"μ has its coefficients among the fractions of R",
					"polynomial_over(«fractions», minimal_polynomial(X.ambient, «geometricField», v))",
					By(spec[0], inFractions, polynomial.PolynomialOverMono.At(zeroM, K, fractions, μ)))
				image := b.Have(
					"y(v) lies in M",
					"y(v) ∈ X.ambient.carrier",
					By(where[2], ring_homomorphism.MapIn.Read(lift[0]).AsFact().At(v)))
				root := b.Have(
					"so y(v) is a root of μ",
					"polynomial_eval(minimal_polynomial(X.ambient, «geometricField», v), y(v)) = X.ambient.zero",
					By(
						lift[0],
						overFractions,
						where[2],
						spec[2],
						fixedμ,
						ring_homomorphism.MapZero.Read(lift[0]),
						polynomial_evaluation.EvalAlongHomomorphism.At(ringOfFractionsM, ringM, y, μ, v)))
				separableImage := b.Have(
					"so y(v) is separable over the geometric function field",
					"separable_over(X.ambient, «geometricField», y(v))",
					By(
						curve,
						spec[0],
						separableV,
						image,
						root,
						galois_correspondence.SeparableAnnihilator.Read(M).AsFact().At(K, μ, b.TermAs[A]("y(v)"))))
				b.Show(
					"so it lies in the separable closure",
					Unfold(separable_closure.SeparableClosureDef),
					By(separableImage, image))
			}))
		homF := a.Have(
			"read on the function field of U and into the ambient field, y is a ring homomorphism",
			"ring_homomorphism( "+
				"    restrict_ring(field_ring(«separableField»), etale_chart_field(«separableField», U)), "+
				"    field_ring(«separableField»), "+
				"    y)",
			Derive(func(b *Argument) {
				subringV := b.Have(
					"the function field of U is a subring of the fractions of R",
					"subring(restrict_ring(field_ring(X.ambient), «fractions»), "+
						"    etale_chart_field(«separableField», U))",
					Derive(func(c *Argument) {
						laws := c.Simplified(
							GroupPremises(rings[13], field.SubfieldSubring.Read(fieldF).At(fieldOfU)),
							Fwd(comm_ring.SubringDef))
						c.Show(
							"the subring laws do not see where the ring is restricted",
							Simp(Fwd(comm_ring.SubringDef)),
							BySets(laws, fracR))
					}))
				restricted := b.Have(
					"y restricts to the function field of U",
					"ring_homomorphism(restrict_ring(field_ring(X.ambient), etale_chart_field(«separableField», U)), "+
						"    field_ring(X.ambient), "+
						"    y)",
					By(
						lift[0],
						subringV,
						ring_homomorphism.RingHomRestrictSource.At(ringOfFractionsM, ringM, y, fieldOfU),
						module_record.RestrictRingTwice.At(ringM, fractions, fieldOfU)))
				closureRing := b.Have(
					"the separable closure is a subring of M",
					"subring(field_ring(X.ambient), «closure»)",
					By(closureIn, field.SubfieldSubring.Read(M).At(closure)))
				corestricted := b.Have(
					"and takes its values in the separable closure",
					"ring_homomorphism(restrict_ring(field_ring(X.ambient), etale_chart_field(«separableField», U)), "+
						"    restrict_ring(field_ring(X.ambient), «closure»), "+
						"    y)",
					By(
						restricted,
						closureRing,
						lands,
						ring_homomorphism.RingHomCorestrict.At(ringOfFieldM, ringM, y, closure)))
				b.Show(
					"which is the ambient field read as a ring",
					By(
						corestricted,
						field.RestrictFieldRing.At(ambient, closure),
						field.RestrictFieldRecords.At(ambient, closure, fieldOfU)))
			}))
		ℓ, ℓDef := a.LetAs[Fun[A, A]](
			"ℓ",
			"normalize_on(etale_chart_field(«separableField», U), «separableField».zero, y)")
		onField := a.Have(
			"on the function field of U, ℓ is y",
			"∀x:A. x ∈ etale_chart_field(«separableField», U) ⇒ ℓ(x) = y(x)",
			By(ℓDef, functions.NormalizeOnIn))
		intoO := a.Have(
			"ℓ carries R into O, sending to non-units of O exactly the members of P",
			"∀v:A. v ∈ R ⇒ ℓ(v) ∈ O ∧ (ring_unit(«placeRing», ℓ(v)) ⇔ v ∉ P)",
			Derive(func(b *Argument) {
				v := b.FixAs[A]("v")
				inR := b.Assume()
				inField := b.Have(
					"v lies in the function field of U",
					"v ∈ etale_chart_field(«separableField», U)",
					BySets(inR, fracR))
				atV := b.Conjuncts(
					GroupPremises(inR, lift[2].At(v)),
					"y(v) lies in W",
					"it is a unit of W exactly when v is off P")
				inO := b.Have(
					"y(v) lies in W and in the separable closure, so in O",
					"y(v) ∈ O",
					By(atV[0], inField, lands.At(v), meets.At(b.TermAs[A]("y(v)"))))
				b.Show(
					"where its units are those of W",
					By(inField, onField.At(v), inO, atV[1], units.At(b.TermAs[A]("y(v)"))))
			}))
		imageIn := a.Have(
			"so the image of R lies in O",
			"image(ℓ, R) ⊆ O",
			BySets(intoO))
		chartsInK := a.Have(
			"the base's charts lie in the geometric function field, inside the function field of U",
			"«geometricChart0» ∪ «geometricChart1» ⊆ «geometricField» ∧ "+
				"«geometricChart0» ∪ «geometricChart1» ⊆ etale_chart_field(«separableField», U)",
			Derive(func(b *Argument) {
				inside := b.Conjuncts(
					GroupPremises(
						curve,
						algebraic_curve.CurveOverLineChartsInField.Read(M).At(
							K,
							k,
							b.TermAs[Set[A]]("«geometricChart0»"),
							b.TermAs[Set[A]]("«geometricChart1»"),
							b.TermAs[Set[A]]("«geometricOverlap»"),
							t)),
					"the base's first chart is a subring of M",
					"so is its second",
					"so is its overlap",
					"the first chart holds the constants",
					"so does the second",
					"so does the overlap",
					"the first chart lies in the geometric function field",
					"so does the second",
					"so does the overlap",
					"t lies in the first chart")
				b.Show(
					"and the geometric function field lies in that of U",
					BySets(inside[6], inside[7], fracR))
			}))
		isLift := a.Have(
			"ℓ is a lift of O to U",
			"ℓ ∈ «placeLifts»(O, U)",
			Derive(func(b *Argument) {
				hom := b.Have(
					"it is a ring homomorphism of the function field",
					"ring_homomorphism( "+
						"    restrict_ring(field_ring(«separableField»), etale_chart_field(«separableField», U)), "+
						"    field_ring(«separableField»), "+
						"    ℓ)",
					By(ℓDef, homF, ring_homomorphism.RingHomNormalize.At(ringOfFieldF, ringF, zeroF, y)))
				normalized := b.Have(
					"setting it to zero off the function field changes nothing",
					"ℓ = normalize_on(etale_chart_field(«separableField», U), «separableField».zero, ℓ)",
					By(ℓDef, functions.NormalizeOnIdempotent.At(fieldOfU, zeroF, y)))
				fixed := b.Have(
					"it fixes the base's charts, which lie in the geometric function field",
					"∀x:A. x ∈ «geometricChart0» ∪ «geometricChart1» ⇒ ℓ(x) = x",
					Derive(func(c *Argument) {
						x := c.FixAs[A]("x")
						inBase := c.Assume()
						inside := c.Have(
							"x lies in the geometric function field and in that of U",
							"x ∈ «geometricField» ∧ x ∈ etale_chart_field(«separableField», U)",
							BySets(inBase, chartsInK))
						c.Show(
							"where ℓ is y, which fixes x",
							By(inside, onField.At(x), fixesK.At(x)))
					}))
				centred := b.Have(
					"it carries R, one of the chart rings of U, into O",
					"image(ℓ, fst(U)) ⊆ O ∨ image(ℓ, fst(snd(U))) ⊆ O",
					BySets(which, imageIn))
				b.Show(
					"the four conditions of a lift",
					Unfold(curve_etale_objects.EtalePlaceLiftsDef),
					BySets(normalized, hom, fixed, centred))
			}))
		a.Take(ℓ)
		a.Show(
			"ℓ lifts O to U with P as its centre on R",
			By(isLift, imageIn, intoO))
	}),
})}
