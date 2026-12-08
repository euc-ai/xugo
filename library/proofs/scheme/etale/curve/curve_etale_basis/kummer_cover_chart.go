// kummer_cover_chart.go — adjoining an n-th root of a unit of an object of
// the étale site: the three rings with the root adjoined are towers glued
// at the base's parameter, so an object, and the inclusion from it is a
// covering family, every maximal ideal of a chart ring lying under one of
// the larger ring.

package curve_etale_basis

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_closure"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_element"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/separable_closure"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/etale_algebra"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/integral_element"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_away"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_ideal"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/category/category"
	"github.com/euc-ai/xugo/library/proofs/nat_num/peano"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/curve/curve_etale_objects"
	"github.com/euc-ai/xugo/library/proofs/scheme/geometric_curve"
	"github.com/euc-ai/xugo/library/proofs/scheme/lattice_pair"
	"github.com/euc-ai/xugo/library/proofs/scheme/smooth_curve"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// LyingOverCovers — an inclusion of objects of the étale site of the
// geometric curve is by itself a covering family when every maximal ideal of
// each chart ring of the smaller object lies under a maximal ideal of the
// corresponding chart ring of the larger. A closed point P of U is proper on
// one chart; its ideal there lies under a maximal ideal of V's chart, not
// zero, which is the ideal on that chart of a closed point of V
// (ChartIdealPoint); the image of that point, the pair of its traces on U's
// charts, is a closed point of U with the ideal of P on the chart where it is
// proper, so it is P (PointDeterminedOnChart).
var LyingOverCovers = lyingOverCoversThm{family.Add(registry.ProofEntry{
	Name: "LyingOverCovers",
	Key:  "prop_2ac0d5e7ad567755",
	Build: family.Theorem(Statement{
		Binders: "∀X:geometric_curve_on(A). ∀U V:prod(set(A), prod(set(A), set(A))).",
		Hypotheses: []string{
			"U ∈ «etaleSite».objects",
			"V ∈ «etaleSite».objects",
			"fst(U) ⊆ fst(V)",
			"fst(snd(U)) ⊆ fst(snd(V))",
			"∀m:set(A). " +
				"    maximal_ideal(restrict_ring(field_ring(«separableField»), fst(U)), m) ⇒ " +
				"    (∃N:set(A). " +
				"        maximal_ideal(restrict_ring(field_ring(«separableField»), fst(V)), N) ∧ fst(U) ∩ N = m)",
			"∀m:set(A). " +
				"    maximal_ideal(restrict_ring(field_ring(«separableField»), fst(snd(U))), m) ⇒ " +
				"    (∃N:set(A). " +
				"        maximal_ideal(restrict_ring(field_ring(«separableField»), fst(snd(V))), N) ∧ " +
				"        fst(snd(U)) ∩ N = m)",
		},
		Conclusion: "{«inclusion»(V, U)} ∈ «etaleCovers»(U)",
	}, func(
		a *Argument,
		x Fact,
		U, V *Expr[etaleChart],
		objectU, objectV, firstIn, secondIn, firstLift, secondLift Fact,
	) {
		curveX := smooth_curve.ReadGeometricCurve(a, x)
		t := curveX.Coordinate
		site := a.TermAs[FieldOps[A]]("«separableField»")
		fieldRing := a.TermAs[RingOps[A]]("field_ring(«separableField»)")
		chart0 := a.TermAs[Set[A]]("«geometricChart0»")
		chart1 := a.TermAs[Set[A]]("«geometricChart1»")
		firstU, secondU := a.TermAs[Set[A]]("fst(U)"), a.TermAs[Set[A]]("fst(snd(U))")
		firstV, secondV := a.TermAs[Set[A]]("fst(V)"), a.TermAs[Set[A]]("fst(snd(V))")
		inclusion := a.TermAs[etaleArrow]("«inclusion»(V, U)")
		siteField := a.Have(
			"the separable closure is a field",
			"field_on(«separableField»)",
			By(curve_etale_objects.SeparableFieldOn.Read(x)))
		morphism := a.Conjuncts(
			GroupPremises(
				siteField,
				objectV,
				objectU,
				firstIn,
				secondIn,
				curve_etale_objects.InclusionMorphism.At(site, t, chart0, chart1, V, U)),
			"the inclusion is a morphism from V to U",
			"carrying a pair of ideals of V to their traces on the chart rings of U")
		subrings := a.Have(
			"the chart rings of U are subrings of the field",
			"subring(field_ring(«separableField»), fst(U)) ∧ "+
				"subring(field_ring(«separableField»), fst(snd(U)))",
			By(objectU, curve_etale_objects.PlaceChartRings.Read(x).At(U)))
		lifts := a.Have(
			"every closed point of U is the image of a closed point of V",
			Statement{
				Binders:    "∀P:prod(set(A), set(A)).",
				Hypotheses: []string{"P ∈ etale_chart_points(«separableField», U)"},
				Conclusion: "∃Q:prod(set(A), set(A)). " +
					"    Q ∈ etale_chart_points(«separableField», V) ∧ etale_point_image(«inclusion»(V, U), Q) = P",
			},
			Derive(func(b *Argument) {
				P := b.FixAs[etalePoint]("P")
				pointP := b.Assume()
				nonzero := b.Have(
					"neither ideal of P is zero",
					"fst(P) ≠ {«separableField».zero} ∧ snd(P) ≠ {«separableField».zero}",
					By(objectU, pointP, curve_etale_objects.PointIdealsNonzero.Read(x).At(U, P)))
				clauses := b.Conjuncts(
					b.Unfolded(
						b.Unfolded(pointP, curve_etale_objects.EtaleChartPointsDef), smooth_curve.CurveClosedPointDef),
					"the first ideal of P is the first chart ring or maximal in it",
					"the second ideal is the second chart ring or maximal in it",
					"the two are not both whole",
					"they span one ideal of the overlap ring",
					"a point on both charts has a proper span")
				Q, over := b.ObtainAs[etalePoint](
					"on a chart where the ideal of P is proper, it is the trace of the ideal of a closed point Q of V",
					"∃Q:prod(set(A), set(A)). "+
						"    Q ∈ etale_chart_points(«separableField», V) ∧ "+
						"    (fst(P) = fst(U) ∩ fst(Q) ∧ fst(P) ≠ fst(U) ∨ "+
						"        snd(P) = fst(snd(U)) ∩ snd(Q) ∧ snd(P) ≠ fst(snd(U)))",
					Derive(func(c *Argument) {
						c.Cases(c.TermAs[Bool]("fst(P) = fst(U)"))
						c.Otherwise(
							"where P lies on the first chart, its first ideal is maximal "+
								"and lies under a maximal ideal N of the first chart ring of V",
							func(d *Argument, onFirst Fact) {
								N, lift := d.UnpackAs[Set[A]](
									GroupPremises(
										d.Have(
											"the first ideal of P, not the whole ring, is maximal",
											"maximal_ideal(restrict_ring(field_ring(«separableField»), fst(U)), fst(P))",
											By(onFirst, clauses[0])),
										firstLift.At(d.TermAs[Set[A]]("fst(P)"))),
									"N")
								nonzeroN := d.Have(
									"N is not zero, its trace on the chart ring being the first ideal of P",
									"N ≠ {«separableField».zero}",
									BySets(lift, nonzero, subrings, comm_ring.SubringZero.At(fieldRing, firstU)))
								Q, point := d.ObtainAs[etalePoint](
									"N is the first ideal of a closed point Q of V",
									"∃Q:prod(set(A), set(A)). Q ∈ etale_chart_points(«separableField», V) ∧ fst(Q) = N",
									By(objectV, lift, nonzeroN, curve_etale_objects.ChartIdealPoint.Read(x).At(V, firstV, N)))
								d.Take(Q)
								d.Show(
									"whose trace on the first chart ring of U is the first ideal of P",
									By(point, lift, onFirst))
							})
						c.When(
							"where P lies off the first chart, its second ideal is maximal "+
								"and lies under a maximal ideal N of the second chart ring of V",
							func(d *Argument, offFirst Fact) {
								maximal := d.Have(
									"the second ideal of P is then not the whole ring, so it is maximal",
									"snd(P) ≠ fst(snd(U)) ∧ "+
										"maximal_ideal(restrict_ring(field_ring(«separableField»), fst(snd(U))), snd(P))",
									By(Normalized, offFirst, clauses[1], clauses[2]))
								N, lift := d.UnpackAs[Set[A]](
									GroupPremises(maximal, secondLift.At(d.TermAs[Set[A]]("snd(P)"))),
									"N")
								nonzeroN := d.Have(
									"N is not zero, its trace on the chart ring being the second ideal of P",
									"N ≠ {«separableField».zero}",
									BySets(lift, nonzero, subrings, comm_ring.SubringZero.At(fieldRing, secondU)))
								Q, point := d.ObtainAs[etalePoint](
									"N is the second ideal of a closed point Q of V",
									"∃Q:prod(set(A), set(A)). Q ∈ etale_chart_points(«separableField», V) ∧ snd(Q) = N",
									By(objectV, lift, nonzeroN, curve_etale_objects.ChartIdealPoint.Read(x).At(V, secondV, N)))
								d.Take(Q)
								d.Show(
									"whose trace on the second chart ring of U is the second ideal of P",
									By(point, lift, maximal))
							})
					}))
				image := b.TermAs[etalePoint]("etale_point_image(«inclusion»(V, U), Q)")
				imageU := b.Have(
					"the image of Q is a closed point of U, the pair of its traces on the chart rings of U",
					"etale_point_image(«inclusion»(V, U), Q) ∈ etale_chart_points(«separableField», U) ∧ "+
						"fst(etale_point_image(«inclusion»(V, U), Q)) = fst(U) ∩ fst(Q) ∧ "+
						"snd(etale_point_image(«inclusion»(V, U), Q)) = fst(snd(U)) ∩ snd(Q)",
					By(
						over,
						morphism[0],
						morphism[1].At(Q),
						category.TripleSourceDef,
						category.TripleTargetDef,
						curve_etale_objects.EtaleMorphismKeepsOrders.Read(x).At(U, inclusion),
						pairs.Fst,
						pairs.Snd))
				b.Take(Q)
				b.Show(
					"which has the ideal of P on the chart where that ideal is proper, so it is P",
					By(
						over,
						pointP,
						imageU,
						objectU,
						curve_etale_objects.PointDeterminedOnChart.Read(x).At(U, P, image)))
			}))
		members := a.Have(
			"the one member of the family is a morphism into U",
			Statement{
				Binders:    "∀f:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A).",
				Hypotheses: []string{"f ∈ {«inclusion»(V, U)}"},
				Conclusion: "f ∈ «etaleSite».morphisms ∧ f.target = U",
			},
			Derive(func(b *Argument) {
				f := b.FixAs[etaleArrow]("f")
				member := b.Have(
					"f is the inclusion",
					"f = «inclusion»(V, U)",
					By(b.Assume(), set_basic.InSing.At(f, inclusion)))
				b.Show(
					"a morphism from V to U",
					member.Rw(),
					By(morphism[0], category.TripleTargetDef))
			}))
		onto := a.Have(
			"and its images cover the closed points of U",
			Statement{
				Binders:    "∀P:prod(set(A), set(A)).",
				Hypotheses: []string{"P ∈ etale_chart_points(«separableField», U)"},
				Conclusion: "∃f:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A). " +
					"∃Q:prod(set(A), set(A)). " +
					"    f ∈ {«inclusion»(V, U)} ∧ " +
					"    Q ∈ etale_chart_points(«separableField», f.source) ∧ " +
					"    etale_point_image(f, Q) = P",
			},
			Derive(func(b *Argument) {
				P := b.FixAs[etalePoint]("P")
				Q, lifted := b.UnpackAs[etalePoint](GroupPremises(b.Assume(), lifts.At(P)), "Q")
				b.Take(inclusion)
				b.Take(Q)
				b.Show(
					"the inclusion, from V, carries Q to P",
					By(lifted, set_basic.InSing.At(inclusion, inclusion), category.TripleSourceDef))
			}))
		a.Show(
			"so the inclusion alone is a finite family of morphisms into U, onto its closed points",
			Unfold(curve_etale_objects.CurveEtaleCoverageDef),
			By(members, onto, finite_set.FiniteSing.At(inclusion)))
	}),
})}

// KummerCoverChart — adjoining an n-th root θ of a unit u of an object U,
// n prime to the characteristic, gives an object that covers U and on which
// θ is a unit. θ is separable like u (NthRootSeparable), so lies in the
// separable field; u and n·1 are units of the chart rings of U, so adjoining
// θ is a standard étale step there (StandardEtaleExamples), and adjoining θ
// commutes with inverting t (PolynomialImageAway): the three rings are towers
// glued at t, an object (ObjectFromTowers). θ is integral over the chart
// rings, which are integrally closed, so every maximal ideal of a chart ring
// lies under one of the ring with θ adjoined (IntegrallyClosedLyingOver), and
// the inclusion alone covers (LyingOverCovers). The inverse of θ is θⁿ⁻¹ times
// that of u.
var KummerCoverChart = kummerCoverChartThm{family.Add(registry.ProofEntry{
	Name: "KummerCoverChart",
	Key:  "prop_6b705a284d08c353",
	Build: family.Theorem(Statement{
		Binders: "∀X:geometric_curve_on(A). ∀U:prod(set(A), prod(set(A), set(A))). ∀u θ:A. ∀n:num.",
		Hypotheses: []string{
			"U ∈ «etaleSite».objects",
			"ring_unit(restrict_ring(field_ring(«separableField»), fst(U) ∩ fst(snd(U))), u)",
			"θ ∈ X.ambient.carrier",
			"monoid_pow(X.ambient.mul, X.ambient.one, θ, n) = u",
			"monoid_pow(X.ambient.add, X.ambient.zero, X.ambient.one, n) ≠ X.ambient.zero",
		},
		Conclusion: "«rootChart» ∈ «etaleSite».objects ∧ " +
			"{«inclusion»(«rootChart», U)} ∈ «etaleCovers»(U) ∧ " +
			"ring_unit( " +
			"    restrict_ring(field_ring(«separableField»), fst(«rootChart») ∩ fst(snd(«rootChart»))), θ)",
		Abbrev: Abbrev{
			// The three rings of U with θ adjoined.
			{Name: "rootChart", Text: "(polynomial_image(field_ring(«separableField»), fst(U), θ), " +
				"    polynomial_image(field_ring(«separableField»), fst(snd(U)), θ), " +
				"    polynomial_image(field_ring(«separableField»), snd(snd(U)), θ))"},
		},
	}, func(
		a *Argument,
		x Fact,
		U *Expr[etaleChart],
		u, θ *Expr[A],
		n *Expr[Nat],
		object, unitU, θIn, power, characteristic Fact,
	) {
		curveX := smooth_curve.ReadGeometricCurve(a, x)
		M, t := curveX.Ambient, curveX.Coordinate
		site := a.TermAs[FieldOps[A]]("«separableField»")
		fieldRing := a.TermAs[RingOps[A]]("field_ring(«separableField»)")
		geometric := a.TermAs[Set[A]]("«geometricField»")
		constants := a.TermAs[Set[A]]("algebraic_elements(X.ambient, X.constants)")
		chart0 := a.TermAs[Set[A]]("«geometricChart0»")
		chart1 := a.TermAs[Set[A]]("«geometricChart1»")
		firstU, secondU := a.TermAs[Set[A]]("fst(U)"), a.TermAs[Set[A]]("fst(snd(U))")
		rootFirst := a.TermAs[Set[A]]("polynomial_image(field_ring(«separableField»), fst(U), θ)")
		rootSecond := a.TermAs[Set[A]]("polynomial_image(field_ring(«separableField»), fst(snd(U)), θ)")
		rootOverlap := a.TermAs[Set[A]]("polynomial_image(field_ring(«separableField»), snd(snd(U)), θ)")
		root := a.TermAs[etaleChart]("«rootChart»")
		inverse := a.TermAs[A]("«separableField».inv(X.coordinate)")
		one := a.TermAs[A]("«separableField».one")
		numeral := a.TermAs[A](
			"monoid_pow(«separableField».add, «separableField».zero, «separableField».one, n)")
		siteFacts := a.Conjuncts(
			curve_etale_objects.SeparableFieldOn.Read(x),
			"the separable closure is a field",
			"a subfield of M")
		siteField := siteFacts[0]

		// U is a chart pair over the base, and the base is glued at t.
		dataU := a.Have(
			"U is a chart pair: its chart rings are towers over the base's, "+
				"subrings of the field, its overlap either one with t or 1/t inverted",
			"standard_etale_tower(«separableField», «geometricChart0», fst(U)) ∧ "+
				"standard_etale_tower(«separableField», «geometricChart1», fst(snd(U))) ∧ "+
				"«geometricChart0» ⊆ fst(U) ∧ "+
				"«geometricChart1» ⊆ fst(snd(U)) ∧ "+
				"subring(field_ring(«separableField»), fst(U)) ∧ "+
				"subring(field_ring(«separableField»), fst(snd(U))) ∧ "+
				"fst(U) ⊆ «separableField».carrier ∧ "+
				"fst(snd(U)) ⊆ «separableField».carrier ∧ "+
				"snd(snd(U)) = ring_away(field_ring(«separableField»), fst(U), X.coordinate) ∧ "+
				"snd(snd(U)) = "+
				"ring_away(field_ring(«separableField»), fst(snd(U)), «separableField».inv(X.coordinate))",
			By(
				siteField,
				object,
				curve_etale_objects.EtaleCategoryObjectIff.At(site, t, chart0, chart1, U),
				curve_etale_objects.EtaleChartPairDef.At(site, t, chart0, chart1, U),
				curve_etale_objects.EtaleChartPairRings.At(site, t, chart0, chart1, U)))
		base := a.Conjuncts(
			curve_etale_objects.GeometricBaseBiaffine.Read(x),
			"the base's overlap ring lies in the separable field",
			"where the base is biaffine at t",
			"with the geometric function field as its function field")
		glue := a.Conjuncts(
			a.Unfolded(base[1], lattice_pair.BiaffineDef),
			"the base's overlap ring is a ring",
			"with its first chart a subring",
			"and its second chart",
			"t lies in the first chart",
			"1/t in the second",
			"t times 1/t is one",
			"the overlap is the first chart with t inverted",
			"and the second chart with 1/t inverted")
		inCharts := a.Conjuncts(
			a.Have(
				"so t lies in the first chart ring of U and 1/t in the second, inside the separable field",
				"X.coordinate ∈ fst(U) ∧ "+
					"«separableField».inv(X.coordinate) ∈ fst(snd(U)) ∧ "+
					"X.coordinate ∈ «separableField».carrier",
				BySets(glue[3], glue[4], dataU)),
			"t lies in the first chart ring of U",
			"1/t in the second",
			"and t in the separable field")
		tm := a.MemberOf[on.Any](t, inCharts[2])
		nonzero := a.Have(
			"t and 1/t are not zero, being inverse to one another",
			"X.coordinate ≠ «separableField».zero ∧ «separableField».inv(X.coordinate) ≠ «separableField».zero",
			ByArith(siteField, glue[5], tm, At(Read(field.InvIn, siteField), tm)))

		// θ lies in the separable field, and u and n·1 are units of both chart rings of U.
		unit := a.Conjuncts(
			a.Unfolded(unitU, ring_ideal.RingUnitDef),
			"u lies in both chart rings of U",
			"and has an inverse in both")
		w, inverseU := a.UnpackAs[A](unit[1], "w")
		uClosure := a.Have(
			"u lies in the separable closure, with the chart rings of U",
			"u ∈ separable_closure(X.ambient, «geometricField»)",
			BySets(unit[0], dataU))
		θField := a.Have(
			"θ is an n-th root of u, which lies in the separable "+
				"closure, and n·1 is not zero: so θ is separable too",
			"θ ∈ «separableField».carrier",
			By(
				curveX.Closed,
				geometric_curve.GeometricCurveNormal.Read(x),
				θIn,
				power,
				characteristic,
				uClosure,
				field.RestrictFieldRecords,
				separable_closure.NthRootSeparable.Read(M).AsFact().At(geometric, θ, n)))
		constantsRing := a.Conjuncts(
			a.Have(
				"the closed constants are a ring under the operations of the field, holding one",
				"comm_ring_on( "+
					"    restrict_ring(field_ring(«separableField»), algebraic_elements(X.ambient, X.constants))) ∧ "+
					"«separableField».one ∈ algebraic_elements(X.ambient, X.constants)",
				By(
					curve_etale_objects.BaseChartsRegular.Read(x),
					At(Read(field.SubfieldSubring, siteField), constants),
					At(Read(comm_ring.SubringRingOn, Read(field.RingOn, siteField)), constants),
					field.SubfieldDef)),
			"the closed constants are a ring",
			"holding one")
		numerals := a.Have(
			"n·1, a sum of ones, lies in the closed constants, and being "+
				"nonzero so does its inverse, so both lie in the chart rings of U",
			"monoid_pow(«separableField».add, «separableField».zero, «separableField».one, n) ∈ fst(U) ∧ "+
				"«separableField».inv( "+
				"    monoid_pow(«separableField».add, «separableField».zero, «separableField».one, n)) ∈ "+
				"fst(U) ∧ "+
				"monoid_pow(«separableField».add, «separableField».zero, «separableField».one, n) ∈ "+
				"fst(snd(U)) ∧ "+
				"«separableField».inv( "+
				"    monoid_pow(«separableField».add, «separableField».zero, «separableField».one, n)) ∈ "+
				"fst(snd(U))",
			BySets(
				constantsRing[1],
				curve_etale_objects.BaseChartsRegular.Read(x),
				dataU,
				At(Read(comm_monoid.PowIn, Read(comm_ring.AddMonoidOn, constantsRing[0])), one, n),
				field.SubfieldInv.At(site, constants, numeral)))
		members := a.Have(
			"u and w lie in both chart rings of U",
			"u ∈ fst(U) ∧ w ∈ fst(U) ∧ u ∈ fst(snd(U)) ∧ w ∈ fst(snd(U))",
			BySets(unit[0], inverseU))
		powerUnits := a.Have(
			"so θⁿ = u, with its inverse w in both chart rings of U, is a unit of both",
			"ring_unit(restrict_ring(field_ring(«separableField»), fst(U)), "+
				"    monoid_pow(«separableField».mul, «separableField».one, θ, n)) ∧ "+
				"ring_unit(restrict_ring(field_ring(«separableField»), fst(snd(U))), "+
				"    monoid_pow(«separableField».mul, «separableField».one, θ, n))",
			By(power, inverseU, members, ring_ideal.RingUnitDef))
		numeralUnits := a.Have(
			"and n·1, nonzero with its inverse in both chart rings of U, is a unit of both",
			"ring_unit(restrict_ring(field_ring(«separableField»), fst(U)), "+
				"    monoid_pow(«separableField».add, «separableField».zero, «separableField».one, n)) ∧ "+
				"ring_unit(restrict_ring(field_ring(«separableField»), fst(snd(U))), "+
				"    monoid_pow(«separableField».add, «separableField».zero, «separableField».one, n))",
			By(
				siteField,
				numerals,
				dataU,
				characteristic,
				field.SubringUnitIffInverse.At(site, firstU, numeral),
				field.SubringUnitIffInverse.At(site, secondU, numeral)))

		// The rings with θ adjoined: towers glued at t, so an object.
		steps := a.Have(
			"so adjoining θ to either chart ring of U is a standard étale step",
			"standard_etale_extension(«separableField», "+
				"    fst(U), "+
				"    polynomial_image(field_ring(«separableField»), fst(U), θ)) ∧ "+
				"standard_etale_extension(«separableField», "+
				"    fst(snd(U)), "+
				"    polynomial_image(field_ring(«separableField»), fst(snd(U)), θ))",
			By(
				siteField,
				dataU,
				θField,
				powerUnits,
				numeralUnits,
				etale_algebra.StandardEtaleExamples.At(site, firstU, one, θ, n),
				etale_algebra.StandardEtaleExamples.At(site, secondU, one, θ, n)))
		towers := a.Have(
			"and the rings with θ adjoined are towers over the base's charts",
			"standard_etale_tower(«separableField», "+
				"    «geometricChart0», "+
				"    polynomial_image(field_ring(«separableField»), fst(U), θ)) ∧ "+
				"standard_etale_tower(«separableField», "+
				"    «geometricChart1», "+
				"    polynomial_image(field_ring(«separableField»), fst(snd(U)), θ))",
			By(
				siteField,
				dataU,
				steps,
				etale_algebra.StandardEtaleTowerCompose.At(site, firstU, rootFirst, rootFirst),
				etale_algebra.StandardEtaleTowerCompose.At(site, chart0, firstU, rootFirst),
				etale_algebra.StandardEtaleTowerCompose.At(site, secondU, rootSecond, rootSecond),
				etale_algebra.StandardEtaleTowerCompose.At(site, chart1, secondU, rootSecond)))
		glued := a.Have(
			"adjoining θ commutes with inverting t: the overlap ring with θ "+
				"adjoined is either chart ring with θ adjoined, t or 1/t inverted",
			"polynomial_image(field_ring(«separableField»), snd(snd(U)), θ) = "+
				"ring_away(field_ring(«separableField»), "+
				"    polynomial_image(field_ring(«separableField»), fst(U), θ), "+
				"    X.coordinate) ∧ "+
				"polynomial_image(field_ring(«separableField»), snd(snd(U)), θ) = "+
				"ring_away(field_ring(«separableField»), "+
				"    polynomial_image(field_ring(«separableField»), fst(snd(U)), θ), "+
				"    «separableField».inv(X.coordinate))",
			By(
				siteField,
				dataU,
				inCharts[0],
				inCharts[1],
				nonzero,
				θField,
				ring_away.PolynomialImageAway.At(site, firstU, t, θ),
				ring_away.PolynomialImageAway.At(site, secondU, inverse, θ)))
		rootObject := a.Have(
			"so the rings with θ adjoined, towers glued at t, make an object",
			"«rootChart» ∈ «etaleSite».objects",
			By(
				siteField,
				glue[3],
				glue[4],
				nonzero,
				towers,
				glued,
				At(
					curve_etale_objects.ObjectFromTowers, site, t, chart0, chart1, rootFirst, rootSecond, rootOverlap)))

		// The inclusion covers U: every maximal ideal of a chart ring of U lies under one with θ adjoined.
		j, successor := a.ObtainAs[Nat](
			"n is a successor, n·1 not being zero",
			"∃j:num. n = suc(j)",
			By(characteristic, comm_monoid.MonoidPowDef, peano.Cases.At(n)))
		regularU := a.Have(
			"the chart rings of U, towers over the base's Dedekind "+
				"charts, are integrally closed in their fractions",
			"integrally_closed_in(restrict_ring(field_ring(«separableField»), fst(U)), "+
				"    subring_localization(field_ring(«separableField»), fst(U), {«separableField».zero})) ∧ "+
				"integrally_closed_in(restrict_ring(field_ring(«separableField»), fst(snd(U))), "+
				"    subring_localization(field_ring(«separableField»), fst(snd(U)), {«separableField».zero}))",
			By(
				siteField,
				curve_etale_objects.BaseChartsRegular.Read(x),
				dataU,
				etale_algebra.StandardEtaleChartRegular.At(site, constants, chart0, firstU),
				etale_algebra.StandardEtaleChartRegular.At(site, constants, chart1, secondU)))
		integral := a.Have(
			"θ, whose n-th power u lies in both chart rings of U, is integral over them",
			"integral_over(restrict_ring(field_ring(«separableField»), fst(U)), θ) ∧ "+
				"integral_over(restrict_ring(field_ring(«separableField»), fst(snd(U))), θ)",
			By(
				Read(field.RingOn, siteField),
				Read(field.OneNotZeroOn, siteField),
				dataU,
				θField,
				a.Have(
					"so n is positive",
					"0 < n",
					ByArith(successor)),
				power,
				members,
				integral_element.IntegralFromPower.At(fieldRing, firstU, θ, n),
				integral_element.IntegralFromPower.At(fieldRing, secondU, θ, n)))
		liftFirst := a.Have(
			"so every maximal ideal of the first chart ring of U lies under one of that ring with θ adjoined",
			Statement{
				Binders:    "∀m:set(A).",
				Hypotheses: []string{"maximal_ideal(restrict_ring(field_ring(«separableField»), fst(U)), m)"},
				Conclusion: "∃N:set(A). " +
					"    maximal_ideal(restrict_ring(field_ring(«separableField»), fst(«rootChart»)), N) ∧ " +
					"    fst(U) ∩ N = m",
			},
			Derive(func(b *Argument) {
				m := b.FixAs[Set[A]]("m")
				maximal := b.Assume()
				N, over := b.UnpackAs[Set[A]](
					GroupPremises(
						siteField,
						dataU,
						regularU,
						θField,
						integral,
						maximal,
						At(algebraic_closure.IntegrallyClosedLyingOver, site, firstU, θ, m)),
					"N")
				b.Take(N)
				b.Show(
					"the first ring with θ adjoined is the first chart ring of the object",
					By(over, pairs.Fst))
			}))
		liftSecond := a.Have(
			"and every maximal ideal of the second chart ring of U lies under one of that ring with θ adjoined",
			Statement{
				Binders:    "∀m:set(A).",
				Hypotheses: []string{"maximal_ideal(restrict_ring(field_ring(«separableField»), fst(snd(U))), m)"},
				Conclusion: "∃N:set(A). " +
					"    maximal_ideal(restrict_ring(field_ring(«separableField»), fst(snd(«rootChart»))), N) ∧ " +
					"    fst(snd(U)) ∩ N = m",
			},
			Derive(func(b *Argument) {
				m := b.FixAs[Set[A]]("m")
				maximal := b.Assume()
				N, over := b.UnpackAs[Set[A]](
					GroupPremises(
						siteField,
						dataU,
						regularU,
						θField,
						integral,
						maximal,
						At(algebraic_closure.IntegrallyClosedLyingOver, site, secondU, θ, m)),
					"N")
				b.Take(N)
				b.Show(
					"the second ring with θ adjoined is the second chart ring of the object",
					Simp(Fwd(pairs.Snd), Fwd(pairs.Fst)),
					By(over))
			}))
		contains := a.Have(
			"the chart rings of U lie in those with θ adjoined, which hold θ",
			"fst(U) ⊆ fst(«rootChart») ∧ "+
				"fst(snd(U)) ⊆ fst(snd(«rootChart»)) ∧ "+
				"θ ∈ fst(«rootChart») ∩ fst(snd(«rootChart»))",
			Simp(Fwd(pairs.Snd), Fwd(pairs.Fst)),
			BySets(
				siteField,
				dataU,
				θField,
				algebraic_element.PolynomialImageSubring.At(site, firstU, θ),
				algebraic_element.PolynomialImageSubring.At(site, secondU, θ)))
		cover := a.Have(
			"so the inclusion of U in the object with θ adjoined is a covering family by itself",
			"{«inclusion»(«rootChart», U)} ∈ «etaleCovers»(U)",
			By(object, rootObject, contains, liftFirst, liftSecond, At(Read(LyingOverCovers, x), U, root)))

		// θ is a unit there: its inverse is θʲ·w, where n = j + 1.
		meet := a.TermAs[Set[A]]("fst(«rootChart») ∩ fst(snd(«rootChart»))")
		θʲ := a.TermAs[A]("monoid_pow(«separableField».mul, «separableField».one, θ, j)")
		rootRing := a.Conjuncts(
			a.Have(
				"the chart rings with θ adjoined meet in a subring of the field",
				"comm_ring_on( "+
					"    restrict_ring(field_ring(«separableField»), fst(«rootChart») ∩ fst(snd(«rootChart»)))) ∧ "+
					"fst(«rootChart») ∩ fst(snd(«rootChart»)) ⊆ «separableField».carrier",
				By(
					siteField,
					rootObject,
					curve_etale_objects.EtaleCategoryObjectIff.At(site, t, chart0, chart1, root),
					curve_etale_objects.ChartRegularRing.At(site, t, chart0, chart1, root),
					At(Read(comm_ring.SubringRingOn, Read(field.RingOn, siteField)), meet))),
			"the chart rings with θ adjoined meet in a ring",
			"inside the separable field")
		rootMembers := a.Have(
			"which holds θ, and w with the chart rings of U",
			"θ ∈ fst(«rootChart») ∩ fst(snd(«rootChart»)) ∧ w ∈ fst(«rootChart») ∩ fst(snd(«rootChart»))",
			BySets(contains, members))
		inverseθ := a.Have(
			"and so θʲ and θʲ·w",
			"monoid_pow(«separableField».mul, «separableField».one, θ, j) ∈ "+
				"fst(«rootChart») ∩ fst(snd(«rootChart»)) ∧ "+
				"monoid_pow(«separableField».mul, «separableField».one, θ, j) * w ∈ "+
				"fst(«rootChart») ∩ fst(snd(«rootChart»))",
			By(
				rootMembers,
				At(Read(comm_monoid.PowIn, Read(comm_ring.MulMonoidOn, rootRing[0])), θ, j),
				At(Read(comm_ring.MulIn, rootRing[0]), θʲ, w)))
		step := a.Have(
			"θⁿ is θ times θʲ, as n = j + 1",
			"monoid_pow(«separableField».mul, «separableField».one, θ, n) = "+
				"θ * monoid_pow(«separableField».mul, «separableField».one, θ, j)",
			By(successor, comm_monoid.MonoidPowDef))
		inField := a.Have(
			"θ, θʲ and w lie in the separable field",
			"θ ∈ «separableField».carrier ∧ "+
				"monoid_pow(«separableField».mul, «separableField».one, θ, j) ∈ «separableField».carrier ∧ "+
				"w ∈ «separableField».carrier",
			BySets(rootRing[1], rootMembers, inverseθ))
		product := a.Have(
			"θ times θʲ·w is θⁿ·w = u·w = 1",
			"θ * (monoid_pow(«separableField».mul, «separableField».one, θ, j) * w) = «separableField».one",
			ByArith(
				DenotedAs("q", a.TermAs[A]("monoid_pow(X.ambient.mul, X.ambient.one, θ, j)")),
				siteField,
				step,
				power,
				inverseU,
				uClosure,
				inField))
		a.Show(
			"the rings with θ adjoined make an object covering U, on which θ has the inverse θʲ·w",
			By(rootObject, cover, rootMembers, inverseθ, product, ring_ideal.RingUnitDef))
	}),
	Reading: "The object is one connected component of the cover that extracts an n-th root " +
		"of u, the one the root θ names; another root gives an isomorphic or another component. " +
		"n prime to the characteristic is asked as n·1 ≠ 0, which also excludes n = 0.",
})}
