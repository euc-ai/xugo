// place_centre.go — where a lift of a place is centred: on the first
// chart of its object when the place holds the parameter of the base, on
// the second when it holds its inverse.

package curve_etale_places

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_away"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/curve/curve_etale_objects"
	"github.com/euc-ai/xugo/library/proofs/scheme/geometric_curve"
	"github.com/euc-ai/xugo/library/proofs/scheme/lattice_pair"
	"github.com/euc-ai/xugo/library/proofs/scheme/smooth_curve"
	"github.com/euc-ai/xugo/library/registry"
)

// PlaceLiftCentre — where a lift of a place is centred: the place holds the parameter t of the base or its inverse, and the lift carries the first chart ring of its object, with the base's first chart in it, into the place when the place holds t, the second when it holds the inverse of t. The lift fixes t and its inverse, the members of the function field it sends into the place are a subring, and each chart ring lies in the other with t or its inverse inverted, which a subring holding that chart ring and the inverse of the inverted element holds.
var PlaceLiftCentre = placeLiftCentreThm{family.Add(registry.ProofEntry{
	Name: "PlaceLiftCentre",
	Key:  "prop_f8589afcf6a17c28",
	Build: family.Theorem(Statement{
		Binders: "∀X:geometric_curve_on(A). " +
			"∀O:set(A). " +
			"∀U:prod(set(A), prod(set(A), set(A))). " +
			"∀x:(A → A).",
		Hypotheses: []string{
			"O ∈ «places»",
			"U ∈ «etaleSite».objects",
			"x ∈ «placeLifts»(O, U)",
		},
		Conclusion: "(X.coordinate ∈ O ∨ X.ambient.inv(X.coordinate) ∈ O) ∧ " +
			"(X.coordinate ∈ O ⇒ «geometricChart0» ⊆ O ∧ image(x, fst(U)) ⊆ O) ∧ " +
			"(X.ambient.inv(X.coordinate) ∈ O ⇒ «geometricChart1» ⊆ O ∧ image(x, fst(snd(U))) ⊆ O)",
		Abbrev: Abbrev{
			// The members of the function field of U that the lift sends into O.
			{Name: "preimage", Text: "preimage_on(etale_chart_field(«separableField», U), x, O)"},
		},
	}, func(
		a *Argument,
		curveFact Fact,
		O *Expr[Set[A]],
		isPlace Fact,
		U *Expr[etaleChart],
		isObject Fact,
		x *Arrow[A, A],
		lift Fact,
	) {
		curveX := smooth_curve.ReadGeometricCurve(a, curveFact)
		M, K, k, A0, A1, A01, t :=
			curveX.Ambient,
			curveX.Functions,
			curveX.Constants,
			curveX.Chart0,
			curveX.Chart1,
			curveX.Overlap,
			curveX.Coordinate
		algebraicallyClosed := curveX.Closed
		functionsSubfield := curveX.Subfield
		smooth := curveX.Smooth
		F := a.TermAs[FieldOps[A]]("«separableField»")
		functions := a.TermAs[Set[A]]("etale_chart_field(«separableField», U)")
		preimage := a.TermAs[Set[A]]("«preimage»")
		inverse := a.TermAs[A]("X.ambient.inv(X.coordinate)")
		rings := a.Conjuncts(
			GroupPremises(isObject, curve_etale_objects.PlaceChartRings.Read(curveFact).At(U)),
			"the ambient field is a field",
			"the first chart ring is a subring",
			"the second chart ring is a subring",
			"the overlap ring is a subring",
			"the first chart ring holds the base's first chart",
			"the second chart ring holds the base's second chart",
			"the first chart ring lies in the overlap ring",
			"the second chart ring lies in the overlap ring",
			"t lies in the first chart ring",
			"its inverse lies in the second chart ring",
			"the two are inverse to one another",
			"the overlap ring is the first chart ring with t inverted",
			"the overlap ring is the second chart ring with the inverse of t inverted",
			"the function field is a subfield of the ambient field",
			"the function field holds the overlap ring")
		base := a.Have(
			"t lies in the base's first chart and its inverse in the second",
			"X.coordinate ∈ «geometricChart0» ∧ X.ambient.inv(X.coordinate) ∈ «geometricChart1»",
			By(
				algebraicallyClosed,
				functionsSubfield,
				smooth,
				geometric_curve.GeometricCurveOverLine.Read(M).At(K, k, A0, A1, A01, t),
				At(
					lattice_pair.BiaffineDef.Inst[A](),
					a.TermAs[RingOps[A]]("restrict_ring(«geometricRing», «geometricOverlap»)"),
					a.TermAs[Set[A]]("«geometricChart0»"),
					a.TermAs[Set[A]]("«geometricChart1»"),
					t,
					a.TermAs[A]("«geometricFunctionField».inv(X.coordinate)"))))
		lifted := a.Conjuncts(
			a.Unfolded(lift, curve_etale_objects.EtalePlaceLiftsDef),
			"the lift is zero off the function field",
			"it is a ring homomorphism of the function field",
			"it fixes the base's charts",
			"it carries one of the chart rings into O")
		subringO := a.Have(
			"a place is a subring of the ambient field",
			"subring(field_ring(«separableField»), O)",
			By(isPlace, curve_etale_objects.EtalePlaceDef))
		inAmbient := a.Have(
			"the function field lies in the ambient field",
			"etale_chart_field(«separableField», U) ⊆ «separableField».carrier",
			By(rings[13], At(field.SubfieldDef.Inst[A](), F, functions)))
		restricted := a.Have(
			"the members of the function field the lift sends into O are a subring of the function field",
			"subring(«functionRing»(U), «preimage»)",
			By(
				lifted[1],
				subringO,
				ring_homomorphism.RingMapPreimageSubring.At(
					a.TermAs[RingOps[A]]("«functionRing»(U)"),
					a.TermAs[RingOps[A]]("field_ring(«separableField»)"),
					x,
					O)))
		held := a.Have(
			"and so a subring of the ambient field",
			"subring(field_ring(«separableField»), «preimage»)",
			Derive(func(b *Argument) {
				laws := b.Simplified(restricted, Fwd(comm_ring.SubringDef))
				b.Show(
					"the subring laws do not see where the ring is restricted",
					Simp(Fwd(comm_ring.SubringDef)),
					BySets(inAmbient, laws))
			}))
		inField := a.Have(
			"t and its inverse lie in the function field",
			"X.coordinate ∈ etale_chart_field(«separableField», U) ∧ "+
				"X.ambient.inv(X.coordinate) ∈ etale_chart_field(«separableField», U)",
			BySets(rings[8], rings[9], rings[6], rings[7], rings[14]))
		members := a.Have(
			"and in the ambient field",
			"X.coordinate ∈ «separableField».carrier ∧ X.ambient.inv(X.coordinate) ∈ «separableField».carrier",
			BySets(inField, inAmbient))
		nonzero := a.Have(
			"neither is zero, their product being one",
			"X.coordinate ≠ X.ambient.zero ∧ X.ambient.inv(X.coordinate) ≠ X.ambient.zero",
			ByArith(rings[0], members, rings[10]))
		fixed := a.Have(
			"the lift fixes t and its inverse, members of the base's charts",
			"x(X.coordinate) = X.coordinate ∧ x(X.ambient.inv(X.coordinate)) = X.ambient.inv(X.coordinate)",
			BySets(base, lifted[2].At(t), lifted[2].At(inverse)))
		a.Show(
			"O holds t or its inverse, and the chart ring that element is a member of goes into O",
			SplitConjAll(
				Case(
					"the chart ring the lift carries into O holds t or its inverse, which the lift fixes",
					BySets(lifted[3], fixed, rings[8], rings[9])),
				Case(
					"when O holds t the lift carries the first chart ring, and the base's first chart in it, into O",
					Derive(func(b *Argument) {
						tHeld := b.Assume()
						first := b.Have(
							"whichever chart ring the lift carries into O, the first goes there",
							"image(x, fst(U)) ⊆ O",
							lifted[3].SplitDisj(
								LeftHolds(
									"the first chart ring",
									Given(func(c *Argument, first Fact) {
										c.Show(
											"as asked",
											By(first))
									})),
								RightHolds(
									"the second, with whose inverse of t inverted the first lies in the overlap ring",
									Given(func(c *Argument, second Fact) {
										both := c.Have(
											"t and the second chart ring lie in the preimage of O",
											"X.coordinate ∈ «preimage» ∧ fst(snd(U)) ⊆ «preimage»",
											BySets(inField, fixed, tHeld, second, rings[7], rings[14]))
										overlap := c.Have(
											"so does the overlap ring, the second chart ring with the inverse of t inverted",
											"snd(snd(U)) ⊆ «preimage»",
											By(
												rings[12],
												held,
												both,
												members,
												nonzero,
												At(field.InvInvOn.Read(rings[0]), t),
												At(
													ring_away.RingAwayLeast.Read(rings[0]),
													c.TermAs[Set[A]]("fst(snd(U))"),
													preimage,
													inverse)))
										c.Show(
											"which holds the first chart ring",
											BySets(rings[6], overlap))
									}))))
						b.Show(
							"the first chart ring holds the base's first chart, which the lift fixes",
							BySets(first, rings[4], lifted[2]))
					})),
				Case(
					"when O holds the inverse of t the lift carries the second "+
						"chart ring, and the base's second chart in it, into O",
					Derive(func(b *Argument) {
						inverseHeld := b.Assume()
						second := b.Have(
							"whichever chart ring the lift carries into O, the second goes there",
							"image(x, fst(snd(U))) ⊆ O",
							lifted[3].SplitDisj(
								LeftHolds(
									"the first, with t inverted in which the second lies in the overlap ring",
									Given(func(c *Argument, first Fact) {
										both := c.Have(
											"the inverse of t and the first chart ring lie in the preimage of O",
											"X.ambient.inv(X.coordinate) ∈ «preimage» ∧ fst(U) ⊆ «preimage»",
											BySets(inField, fixed, inverseHeld, first, rings[6], rings[14]))
										overlap := c.Have(
											"so does the overlap ring, the first chart ring with t inverted",
											"snd(snd(U)) ⊆ «preimage»",
											By(
												rings[11],
												held,
												both,
												members,
												nonzero,
												At(
													ring_away.RingAwayLeast.Read(rings[0]),
													c.TermAs[Set[A]]("fst(U)"),
													preimage,
													t)))
										c.Show(
											"which holds the second chart ring",
											BySets(rings[7], overlap))
									})),
								RightHolds(
									"the second chart ring",
									Given(func(c *Argument, second Fact) {
										c.Show(
											"as asked",
											By(second))
									}))))
						b.Show(
							"the second chart ring holds the base's second chart, which the lift fixes",
							BySets(second, rings[5], lifted[2]))
					}))))
	}),
})}
