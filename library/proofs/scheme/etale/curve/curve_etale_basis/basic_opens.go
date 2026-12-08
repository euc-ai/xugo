// basic_opens.go — the basic opens of an object of the étale site of the
// geometric curve: a chart ring with a nonzero function inverted is an object
// embedded in the first as the points of that chart where the function does
// not vanish, and such opens separate a closed point from finitely many others.

package curve_etale_basis

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/etale_algebra"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_away"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_ideal"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/subring_localization"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/category/category"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/curve/curve_etale_objects"
	"github.com/euc-ai/xugo/library/proofs/scheme/lattice_pair"
	"github.com/euc-ai/xugo/library/proofs/scheme/smooth_curve"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// curveBase is the geometric curve's base read inside the separable field:
// the field itself, and its parameter t, a nonzero member of the first chart
// whose nonzero inverse lies in the second.
type curveBase struct {
	field Fact // field_on(«separableField»)
	glue  Fact // t ∈ «geometricChart0» ∧ t⁻¹ ∈ «geometricChart1» ∧ t ≠ 0 ∧ t⁻¹ ≠ 0
}

// readCurveBase reads the base of the geometric curve X inside the separable
// field: GeometricBaseBiaffine glues its charts at t, which the first chart
// holds, nonzero, and whose inverse, nonzero too, the second holds.
func readCurveBase(a *Argument, x Fact) curveBase {
	t := a.TermAs[A]("X.coordinate")
	chart0 := a.TermAs[Set[A]]("«geometricChart0»")
	chart1 := a.TermAs[Set[A]]("«geometricChart1»")
	overlap := a.TermAs[Set[A]]("«geometricOverlap»")
	siteField := a.Have(
		"the ambient field of the site is a field",
		"field_on(«separableField»)",
		By(curve_etale_objects.SeparableFieldOn.Read(x)))
	glue := a.Have(
		"the base is glued at X.coordinate, a nonzero member of "+
			"its first chart whose nonzero inverse lies in the second",
		"X.coordinate ∈ «geometricChart0» ∧ "+
			"«separableField».inv(X.coordinate) ∈ «geometricChart1» ∧ "+
			"X.coordinate ≠ «separableField».zero ∧ "+
			"«separableField».inv(X.coordinate) ≠ «separableField».zero",
		BySets(
			curve_etale_objects.GeometricBaseBiaffine.Read(x),
			lattice_pair.BiaffineDef,
			At(Read(smooth_curve.ChartOverlap, siteField), chart0, chart1, overlap, t),
			At(Read(field.InvEqZeroOn, siteField), t)))
	return curveBase{field: siteField, glue: glue}
}

// BasicOpenFirst — Inverting a nonzero function a of the first chart ring of
// an object U gives an object, (S[1/a], O[1/a], O[1/a]) for U = (S, T, O),
// lying over its first chart; the inclusion of function fields is a morphism
// to U, injective on closed points, whose image is the closed points of U on
// the first chart where a does not vanish. Inverting a is a standard étale
// step, so S[1/a] is a tower over the first base chart and O[1/a], O being T
// with t⁻¹ inverted, one over the second (ObjectOverFirstChart); S and T lie in
// its charts (InclusionMorphism), which carries a point Q to (S ∩ fst Q,
// T ∩ snd Q). The closed points of the basic open are named by the maximal
// ideals of S avoiding a (BasicOpenPoints), and the image of a point is a
// closed point (EtaleMorphismKeepsOrders) determined by its first component
// (ClosedPointSecondComponent).
var BasicOpenFirst = basicOpenFirstThm{family.Add(registry.ProofEntry{
	Name: "BasicOpenFirst",
	Key:  "prop_5956d787cb875b64",
	Build: family.Theorem(Statement{
		Binders:    "∀X:geometric_curve_on(A). ∀U:prod(set(A), prod(set(A), set(A))). ∀a:A.",
		Hypotheses: []string{"U ∈ «etaleSite».objects", "a ∈ fst(U)", "a ≠ X.ambient.zero"},
		Conclusion: "«firstOpen» ∈ «etaleSite».objects ∧ " +
			"«inclusion»(«firstOpen», U) ∈ «etaleSite».morphisms ∧ " +
			"injective_on(«openPoints», «pointImage») ∧ " +
			"image(«pointImage», «openPoints») = " +
			"{P:prod(set(A), set(A)) | P ∈ «pointsOfU» ∧ fst(P) ≠ fst(U) ∧ a ∉ fst(P)}",
		Abbrev: Abbrev{
			// The first chart of U with a inverted, as an object lying over the first chart alone.
			{Name: "firstOpen", Text: "(ring_away(field_ring(«separableField»), fst(U), a), " +
				"    ring_away(field_ring(«separableField»), snd(snd(U)), a), " +
				"    ring_away(field_ring(«separableField»), snd(snd(U)), a))"},
			// Its closed points, and their images in U along the inclusion.
			{Name: "openPoints", Text: "etale_chart_points(«separableField», «firstOpen»)"},
			{Name: "pointImage", Text: "etale_point_image(«inclusion»(«firstOpen», U))"},
			// The closed points of the basic open, as pairs of chart ideals.
			{Name: "awayPoint", Text: "curve_closed_point(field_ring(«separableField»), " +
				"    ring_away(field_ring(«separableField»), fst(U), a), " +
				"    ring_away(field_ring(«separableField»), snd(snd(U)), a), " +
				"    ring_away(field_ring(«separableField»), snd(snd(U)), a))"},
		},
	}, func(arg *Argument, x Fact, U *Expr[etaleChart], a *Expr[A], object, aIn, aNonzero Fact) {
		curveX := smooth_curve.ReadGeometricCurve(arg, x)
		t := curveX.Coordinate
		base := readCurveBase(arg, x)
		siteField := base.field
		F := arg.TermAs[FieldOps[A]]("«separableField»")
		ringF := arg.TermAs[RingOps[A]]("field_ring(«separableField»)")
		chart0 := arg.TermAs[Set[A]]("«geometricChart0»")
		chart1 := arg.TermAs[Set[A]]("«geometricChart1»")
		S := arg.TermAs[Set[A]]("fst(U)")
		T := arg.TermAs[Set[A]]("fst(snd(U))")
		O := arg.TermAs[Set[A]]("snd(snd(U))")
		inverse := arg.TermAs[A]("«separableField».inv(X.coordinate)")
		open := arg.TermAs[etaleChart]("«firstOpen»")
		awayS := arg.TermAs[Set[A]]("ring_away(field_ring(«separableField»), fst(U), a)")
		awayO := arg.TermAs[Set[A]]("ring_away(field_ring(«separableField»), snd(snd(U)), a)")
		rings := arg.Simplified(GroupPremises(object, curve_etale_objects.PlaceChartRings.Read(x).At(U)))
		pair := arg.Conjuncts(
			arg.Unfolded(
				arg.Have(
					"U is a chart pair over the base",
					"etale_chart_pair(«separableField», X.coordinate, «geometricChart0», «geometricChart1», U)",
					By(object, curve_etale_objects.EtaleCategoryObjectIff.At(F, t, chart0, chart1, U))),
				curve_etale_objects.EtaleChartPairDef),
			"its overlap ring lies in the field",
			"it is biaffine at t",
			"its first chart ring is a tower over the base's first chart",
			"its second over the base's second")
		nonzero := arg.Have(
			"a is a nonzero member of the separable field",
			"a ≠ «separableField».zero",
			By(aNonzero, field.RestrictFieldDef))
		steps := arg.Have(
			"inverting a is a standard étale step from S and from O, and O is T with t⁻¹ inverted",
			"standard_etale_extension(«separableField», "+
				"    fst(U), "+
				"    ring_away(field_ring(«separableField»), fst(U), a)) ∧ "+
				"standard_etale_extension(«separableField», fst(snd(U)), snd(snd(U))) ∧ "+
				"standard_etale_extension(«separableField», "+
				"    snd(snd(U)), "+
				"    ring_away(field_ring(«separableField»), snd(snd(U)), a))",
			BySets(
				rings,
				base.glue,
				aIn,
				nonzero,
				field.RestrictFieldDef,
				At(Read(etale_algebra.StandardEtaleExamples, siteField), S, a),
				At(Read(etale_algebra.StandardEtaleExamples, siteField), T, inverse),
				At(Read(etale_algebra.StandardEtaleExamples, siteField), O, a)))
		towers := arg.Have(
			"so S[1/a] is a tower over the first base chart and O[1/a] one over the second",
			"standard_etale_tower(«separableField», "+
				"    «geometricChart0», "+
				"    ring_away(field_ring(«separableField»), fst(U), a)) ∧ "+
				"standard_etale_tower(«separableField», "+
				"    «geometricChart1», "+
				"    ring_away(field_ring(«separableField»), snd(snd(U)), a))",
			By(
				steps,
				pair[2],
				pair[3],
				At(Read(etale_algebra.StandardEtaleTowerCompose, siteField), S, awayS, awayS),
				At(Read(etale_algebra.StandardEtaleTowerCompose, siteField), chart0, S, awayS),
				At(Read(etale_algebra.StandardEtaleTowerCompose, siteField), T, O, O),
				At(Read(etale_algebra.StandardEtaleTowerCompose, siteField), O, awayO, awayO),
				At(Read(etale_algebra.StandardEtaleTowerCompose, siteField), chart1, T, O),
				At(Read(etale_algebra.StandardEtaleTowerCompose, siteField), chart1, O, awayO)))
		members := arg.Have(
			"t and a lie in the separable field",
			"X.coordinate ∈ «separableField».carrier ∧ a ∈ «separableField».carrier",
			BySets(rings, aIn, comm_ring.SubringSubset.At(ringF, S)))
		commute := arg.Have(
			"t and a commute",
			"X.coordinate * a = a * X.coordinate",
			ByArith(siteField, members))
		overChart := arg.Have(
			"O[1/a] is S[1/a] with t inverted, both being S with t·a inverted",
			"ring_away(field_ring(«separableField»), snd(snd(U)), a) = "+
				"ring_away(field_ring(«separableField»), "+
				"    ring_away(field_ring(«separableField»), fst(U), a), "+
				"    X.coordinate)",
			By(
				rings,
				aIn,
				commute,
				At(Read(ring_away.RingAwayTwice, siteField), S, t, a),
				At(Read(ring_away.RingAwayTwice, siteField), S, a, t)))
		opened := arg.Have(
			"the basic open is an object over the first chart",
			"«firstOpen» ∈ «etaleSite».objects",
			By(
				base.glue,
				towers,
				overChart,
				At(Read(ObjectOverFirstChart, siteField), t, chart0, chart1, awayS, awayO)))
		inside := arg.Have(
			"S lies in S[1/a] and T in O[1/a], the chart rings of the basic open",
			"fst(U) ⊆ fst(«firstOpen») ∧ fst(snd(U)) ⊆ fst(snd(«firstOpen»))",
			Simp(Fwd(pairs.Fst), Fwd(pairs.Snd)),
			BySets(
				rings,
				aIn,
				Read(field.RingOn, siteField),
				ring_away.RingAwaySubring.At(ringF, S, a),
				ring_away.RingAwaySubring.At(ringF, O, a)))
		inclusion := arg.Conjuncts(
			GroupPremises(
				opened,
				object,
				inside,
				At(Read(curve_etale_objects.InclusionMorphism, siteField), t, chart0, chart1, open, U)),
			"the inclusion is a morphism",
			"which carries a point Q to (S ∩ fst Q, T ∩ snd Q)")
		names := arg.Conjuncts(
			GroupPremises(rings, base.glue, aIn, nonzero, At(Read(BasicOpenPoints, siteField), S, O, t, a)),
			"a closed point of the basic open meets S in a proper ideal avoiding a",
			"two with one trace on S are equal",
			"a maximal ideal of S avoiding a is such a trace")
		arrow := arg.TermAs[etaleArrow]("«inclusion»(«firstOpen», U)")
		ends := arg.Have(
			"the inclusion goes from the basic open to U",
			"«inclusion»(«firstOpen», U).source = «firstOpen» ∧ «inclusion»(«firstOpen», U).target = U",
			By(category.TripleSourceDef, category.TripleTargetDef))
		closed := arg.Have(
			"the image of a closed point of the basic open is a closed point of U",
			"∀Q:prod(set(A), set(A)). Q ∈ «openPoints» ⇒ «pointImage»(Q) ∈ «pointsOfU»",
			arg.ForEach(func(Q *Expr[etalePoint]) Action {
				return By(inclusion[0], ends, curve_etale_objects.EtaleMorphismKeepsOrders.Read(x).At(U, arrow))
			}))
		pointsOfOpen := arg.Have(
			"a closed point of the basic open is one of the triple (S[1/a], O[1/a], O[1/a])",
			"∀Q:prod(set(A), set(A)). Q ∈ «openPoints» ⇔ «awayPoint»(Q)",
			Simp(Fwd(curve_etale_objects.EtaleChartPointsDef), Fwd(pairs.Fst), Fwd(pairs.Snd)),
			BySets())
		pointsOfU := arg.Have(
			"a closed point of U is one of the triple (S, T, O)",
			"∀P:prod(set(A), set(A)). P ∈ «pointsOfU» ⇔ «chartPoint»(P)",
			Simp(Fwd(curve_etale_objects.EtaleChartPointsDef)),
			BySets())
		injective := arg.Have(
			"two points with one image have one trace on S, so they are equal",
			"injective_on(«openPoints», «pointImage»)",
			Simp(Fwd(functions.InjectiveOnDef)),
			Derive(func(b *Argument) {
				Q := b.FixAs[etalePoint]("Q")
				P := b.FixAs[etalePoint]("P")
				given := b.Conjuncts(
					b.Assume(),
					"Q is a closed point of the basic open",
					"so is P",
					"with one image")
				onOpen := b.Have(
					"both are closed points of (S[1/a], O[1/a], O[1/a])",
					"«awayPoint»(Q) ∧ «awayPoint»(P)",
					By(given[0], given[1], pointsOfOpen.At(Q), pointsOfOpen.At(P)))
				traces := b.Have(
					"one image is one trace on S and one on T",
					"fst(U) ∩ fst(Q) = fst(U) ∩ fst(P)",
					By(
						given[2],
						inclusion[1].At(Q),
						inclusion[1].At(P),
						pairs.Fst.At(b.TermAs[Set[A]]("fst(U) ∩ fst(Q)"), b.TermAs[Set[A]]("fst(snd(U)) ∩ snd(Q)")),
						pairs.Fst.At(b.TermAs[Set[A]]("fst(U) ∩ fst(P)"), b.TermAs[Set[A]]("fst(snd(U)) ∩ snd(P)"))))
				b.Show(
					"so they are equal",
					By(onOpen, traces, names[1].At(Q, P)))
			}))
		image := arg.Have(
			"the image is the closed points of U on the first chart where a does not vanish",
			"image(«pointImage», «openPoints») = "+
				"{P:prod(set(A), set(A)) | P ∈ «pointsOfU» ∧ fst(P) ≠ fst(U) ∧ a ∉ fst(P)}",
			Simp(Fwd(set_basic.Extension)),
			Derive(func(b *Argument) {
				P := b.FixAs[etalePoint]("P")
				b.Iff()
				b.Forward(
					"the image of a point of the basic open is a closed point of U on the first chart avoiding a",
					func(c *Argument, inImage Fact) {
						Q, found := c.UnpackAs[etalePoint](c.Simplified(inImage, Fwd(set_basic.InImage)), "Q")
						from := c.Conjuncts(
							found,
							"P is the image of Q",
							"a closed point of the basic open")
						proper := c.Have(
							"Q meets S in a proper ideal and avoids a",
							"fst(U) ∩ fst(Q) ≠ fst(U) ∧ a ∉ fst(Q)",
							By(from[1], pointsOfOpen.At(Q), names[0].At(Q)))
						first := c.Have(
							"the first component of P is the trace of Q on S",
							"fst(P) = fst(U) ∩ fst(Q)",
							By(
								Normalized,
								from[0],
								inclusion[1].At(Q),
								pairs.Fst.At(c.TermAs[Set[A]]("fst(U) ∩ fst(Q)"), c.TermAs[Set[A]]("fst(snd(U)) ∩ snd(Q)"))))
						c.Show(
							"so P is a closed point of U whose first component is proper and avoids a",
							BySets(from[0], closed.At(Q), from[1], proper, first))
					})
				b.Backward(
					"a closed point of U on the first chart avoiding a is the image of a point of the basic open",
					func(c *Argument, given Fact) {
						parts := c.Conjuncts(
							given,
							"P is a closed point of U",
							"off the first chart's whole ring",
							"avoiding a")
						first := c.TermAs[Set[A]]("fst(P)")
						onU := c.Have(
							"P is a closed point of (S, T, O)",
							"«chartPoint»(P)",
							By(parts[0], pointsOfU.At(P)))
						clauses := c.Conjuncts(
							c.Unfolded(onU, smooth_curve.CurveClosedPointDef),
							"its first component is S or maximal",
							"its second is T or maximal",
							"not both are whole",
							"the two generate one ideal of O",
							"and that ideal is proper when both are")
						maximal := c.Have(
							"its first component is a maximal ideal of S",
							"maximal_ideal(restrict_ring(field_ring(«separableField»), fst(U)), fst(P))",
							By(clauses[0], parts[1]))
						Q, reached := c.UnpackAs[etalePoint](GroupPremises(maximal, parts[2], names[2].At(first)), "Q")
						trace := c.Conjuncts(
							reached,
							"Q is a closed point of the basic open",
							"whose trace on S is fst(P)")
						image := c.TermAs[etalePoint]("«pointImage»(Q)")
						openQ := c.Have(
							"Q is a point of the basic open",
							"Q ∈ «openPoints»",
							By(trace[0], pointsOfOpen.At(Q)))
						imageFirst := c.Have(
							"the image of Q has first component fst(P)",
							"fst(«pointImage»(Q)) = fst(P)",
							By(
								trace[1],
								inclusion[1].At(Q),
								pairs.Fst.At(c.TermAs[Set[A]]("fst(U) ∩ fst(Q)"), c.TermAs[Set[A]]("fst(snd(U)) ∩ snd(Q)"))))
						imageOnU := c.Have(
							"and is a closed point of (S, T, O)",
							"«chartPoint»(«pointImage»(Q))",
							By(openQ, closed.At(Q), pointsOfU.At(image)))
						seconds := c.Have(
							"a closed point of U off the first chart's whole ring has second component T ∩ (fst(P))O",
							"snd(«pointImage»(Q)) = "+
								"fst(snd(U)) ∩ ideal_span(restrict_ring(field_ring(«separableField»), snd(snd(U))), fst(P)) ∧ "+
								"snd(P) = "+
								"fst(snd(U)) ∩ ideal_span(restrict_ring(field_ring(«separableField»), snd(snd(U))), fst(P))",
							By(
								pair[0],
								pair[1],
								onU,
								imageOnU,
								imageFirst,
								parts[1],
								At(Read(smooth_curve.ClosedPointSecondComponent, siteField), S, T, O, t, image),
								At(Read(smooth_curve.ClosedPointSecondComponent, siteField), S, T, O, t, P)))
						equal := c.Have(
							"so the image of Q is P",
							"«pointImage»(Q) = P",
							By(imageFirst, seconds, pairs.PairEta.At(image), pairs.PairEta.At(P)))
						c.Show(
							"P is the image of the point Q of the basic open",
							By(equal, openQ, set_basic.InImage))
					})
			}))
		arg.Show(
			"the four parts",
			By(opened, inclusion[0], injective, image))
	}),
})}

// BasicOpenSecond — Inverting a nonzero function b of the second chart ring of
// an object U gives an object, (O[1/b], T[1/b], O[1/b]) for U = (S, T, O),
// lying over its second chart; the inclusion of function fields is a morphism
// to U, injective on closed points, whose image is the closed points of U on
// the second chart where b does not vanish. Inverting b is a standard étale
// step, so T[1/b] is a tower over the second base chart and O[1/b], O being S
// with t inverted, one over the first (ObjectOverSecondChart). A closed point
// read from the second chart is the point with its components exchanged
// (ClosedPointSwap), so the closed points of the basic open are named by the
// maximal ideals of T avoiding b (BasicOpenPoints, at T glued at t⁻¹), and a
// closed point of U off the second chart's whole ring is determined by its
// second component (ClosedPointSecondComponent read from the second chart).
var BasicOpenSecond = basicOpenSecondThm{family.Add(registry.ProofEntry{
	Name: "BasicOpenSecond",
	Key:  "prop_135eea478764958b",
	Build: family.Theorem(Statement{
		Binders:    "∀X:geometric_curve_on(A). ∀U:prod(set(A), prod(set(A), set(A))). ∀b:A.",
		Hypotheses: []string{"U ∈ «etaleSite».objects", "b ∈ fst(snd(U))", "b ≠ X.ambient.zero"},
		Conclusion: "«secondOpen» ∈ «etaleSite».objects ∧ " +
			"«inclusion»(«secondOpen», U) ∈ «etaleSite».morphisms ∧ " +
			"injective_on(«openPoints», «pointImage») ∧ " +
			"image(«pointImage», «openPoints») = " +
			"{P:prod(set(A), set(A)) | P ∈ «pointsOfU» ∧ snd(P) ≠ fst(snd(U)) ∧ b ∉ snd(P)}",
		Abbrev: Abbrev{
			// The second chart of U with b inverted, as an object lying over the second chart alone.
			{Name: "secondOpen", Text: "(ring_away(field_ring(«separableField»), snd(snd(U)), b), " +
				"    ring_away(field_ring(«separableField»), fst(snd(U)), b), " +
				"    ring_away(field_ring(«separableField»), snd(snd(U)), b))"},
			// Its closed points, and their images in U along the inclusion.
			{Name: "openPoints", Text: "etale_chart_points(«separableField», «secondOpen»)"},
			{Name: "pointImage", Text: "etale_point_image(«inclusion»(«secondOpen», U))"},
			// The closed points of (T[1/b], O[1/b], O[1/b]), the basic open read from its second chart, as pairs
			// of chart ideals.
			{Name: "awayPoint", Text: "curve_closed_point(field_ring(«separableField»), " +
				"    ring_away(field_ring(«separableField»), fst(snd(U)), b), " +
				"    ring_away(field_ring(«separableField»), snd(snd(U)), b), " +
				"    ring_away(field_ring(«separableField»), snd(snd(U)), b))"},
		},
	}, func(arg *Argument, x Fact, U *Expr[etaleChart], b *Expr[A], object, bIn, bNonzero Fact) {
		curveX := smooth_curve.ReadGeometricCurve(arg, x)
		t := curveX.Coordinate
		base := readCurveBase(arg, x)
		siteField := base.field
		F := arg.TermAs[FieldOps[A]]("«separableField»")
		ringF := arg.TermAs[RingOps[A]]("field_ring(«separableField»)")
		chart0 := arg.TermAs[Set[A]]("«geometricChart0»")
		chart1 := arg.TermAs[Set[A]]("«geometricChart1»")
		S := arg.TermAs[Set[A]]("fst(U)")
		T := arg.TermAs[Set[A]]("fst(snd(U))")
		O := arg.TermAs[Set[A]]("snd(snd(U))")
		inverse := arg.TermAs[A]("«separableField».inv(X.coordinate)")
		open := arg.TermAs[etaleChart]("«secondOpen»")
		awayT := arg.TermAs[Set[A]]("ring_away(field_ring(«separableField»), fst(snd(U)), b)")
		awayO := arg.TermAs[Set[A]]("ring_away(field_ring(«separableField»), snd(snd(U)), b)")
		rings := arg.Simplified(GroupPremises(object, curve_etale_objects.PlaceChartRings.Read(x).At(U)))
		pair := arg.Conjuncts(
			arg.Unfolded(
				arg.Have(
					"U is a chart pair over the base",
					"etale_chart_pair(«separableField», X.coordinate, «geometricChart0», «geometricChart1», U)",
					By(object, curve_etale_objects.EtaleCategoryObjectIff.At(F, t, chart0, chart1, U))),
				curve_etale_objects.EtaleChartPairDef),
			"its overlap ring lies in the field",
			"it is biaffine at t",
			"its first chart ring is a tower over the base's first chart",
			"its second over the base's second")
		nonzero := arg.Have(
			"b is a nonzero member of the separable field",
			"b ≠ «separableField».zero",
			By(bNonzero, field.RestrictFieldDef))
		steps := arg.Have(
			"inverting b is a standard étale step from T and from O, and O is S with t inverted",
			"standard_etale_extension(«separableField», "+
				"    fst(snd(U)), "+
				"    ring_away(field_ring(«separableField»), fst(snd(U)), b)) ∧ "+
				"standard_etale_extension(«separableField», fst(U), snd(snd(U))) ∧ "+
				"standard_etale_extension(«separableField», "+
				"    snd(snd(U)), "+
				"    ring_away(field_ring(«separableField»), snd(snd(U)), b))",
			BySets(
				rings,
				base.glue,
				bIn,
				nonzero,
				At(Read(etale_algebra.StandardEtaleExamples, siteField), T, b),
				At(Read(etale_algebra.StandardEtaleExamples, siteField), S, t),
				At(Read(etale_algebra.StandardEtaleExamples, siteField), O, b)))
		towers := arg.Have(
			"so T[1/b] is a tower over the second base chart and O[1/b] one over the first",
			"standard_etale_tower(«separableField», "+
				"    «geometricChart1», "+
				"    ring_away(field_ring(«separableField»), fst(snd(U)), b)) ∧ "+
				"standard_etale_tower(«separableField», "+
				"    «geometricChart0», "+
				"    ring_away(field_ring(«separableField»), snd(snd(U)), b))",
			By(
				steps,
				pair[2],
				pair[3],
				At(Read(etale_algebra.StandardEtaleTowerCompose, siteField), T, awayT, awayT),
				At(Read(etale_algebra.StandardEtaleTowerCompose, siteField), chart1, T, awayT),
				At(Read(etale_algebra.StandardEtaleTowerCompose, siteField), S, O, O),
				At(Read(etale_algebra.StandardEtaleTowerCompose, siteField), O, awayO, awayO),
				At(Read(etale_algebra.StandardEtaleTowerCompose, siteField), chart0, S, O),
				At(Read(etale_algebra.StandardEtaleTowerCompose, siteField), chart0, O, awayO)))
		members := arg.Have(
			"t⁻¹ and b lie in the separable field",
			"«separableField».inv(X.coordinate) ∈ «separableField».carrier ∧ b ∈ «separableField».carrier",
			BySets(rings, bIn, comm_ring.SubringSubset.At(ringF, T)))
		commute := arg.Have(
			"t⁻¹ and b commute",
			"«separableField».inv(X.coordinate) * b = b * «separableField».inv(X.coordinate)",
			ByArith(siteField, members))
		overChart := arg.Have(
			"O[1/b] is T[1/b] with t⁻¹ inverted, both being T with t⁻¹·b inverted",
			"ring_away(field_ring(«separableField»), snd(snd(U)), b) = "+
				"ring_away(field_ring(«separableField»), "+
				"    ring_away(field_ring(«separableField»), fst(snd(U)), b), "+
				"    «separableField».inv(X.coordinate))",
			By(
				rings,
				bIn,
				commute,
				At(Read(ring_away.RingAwayTwice, siteField), T, inverse, b),
				At(Read(ring_away.RingAwayTwice, siteField), T, b, inverse)))
		opened := arg.Have(
			"the basic open is an object over the second chart",
			"«secondOpen» ∈ «etaleSite».objects",
			By(
				base.glue,
				towers,
				overChart,
				At(Read(ObjectOverSecondChart, siteField), t, chart0, chart1, awayT, awayO)))
		inside := arg.Have(
			"S lies in O[1/b] and T in T[1/b], the chart rings of the basic open",
			"fst(U) ⊆ fst(«secondOpen») ∧ fst(snd(U)) ⊆ fst(snd(«secondOpen»))",
			Simp(Fwd(pairs.Fst), Fwd(pairs.Snd)),
			BySets(
				rings,
				bIn,
				Read(field.RingOn, siteField),
				ring_away.RingAwaySubring.At(ringF, T, b),
				ring_away.RingAwaySubring.At(ringF, O, b)))
		inclusion := arg.Conjuncts(
			GroupPremises(
				opened,
				object,
				inside,
				At(Read(curve_etale_objects.InclusionMorphism, siteField), t, chart0, chart1, open, U)),
			"the inclusion is a morphism",
			"which carries a point Q to (S ∩ fst Q, T ∩ snd Q)")
		names := arg.Conjuncts(
			GroupPremises(
				rings, base.glue, bIn, nonzero, At(Read(BasicOpenPoints, siteField), T, O, inverse, b)),
			"a closed point of (T[1/b], O[1/b], O[1/b]) meets T in a proper ideal avoiding b",
			"two with one trace on T are equal",
			"a maximal ideal of T avoiding b is such a trace")
		arrow := arg.TermAs[etaleArrow]("«inclusion»(«secondOpen», U)")
		ends := arg.Have(
			"the inclusion goes from the basic open to U",
			"«inclusion»(«secondOpen», U).source = «secondOpen» ∧ «inclusion»(«secondOpen», U).target = U",
			By(category.TripleSourceDef, category.TripleTargetDef))
		closed := arg.Have(
			"the image of a closed point of the basic open is a closed point of U",
			"∀Q:prod(set(A), set(A)). Q ∈ «openPoints» ⇒ «pointImage»(Q) ∈ «pointsOfU»",
			arg.ForEach(func(Q *Expr[etalePoint]) Action {
				return By(inclusion[0], ends, curve_etale_objects.EtaleMorphismKeepsOrders.Read(x).At(U, arrow))
			}))
		pointsOfOpen := arg.Have(
			"a closed point of the basic open, its components exchanged, is one of (T[1/b], O[1/b], O[1/b])",
			"∀Q:prod(set(A), set(A)). Q ∈ «openPoints» ⇔ «awayPoint»((snd(Q), fst(Q)))",
			Simp(Fwd(curve_etale_objects.EtaleChartPointsDef), Fwd(pairs.Fst), Fwd(pairs.Snd)),
			arg.ForEach(func(Q *Expr[etalePoint]) Action {
				return BySets(smooth_curve.ClosedPointSwap.At(ringF, awayO, awayT, awayO, Q))
			}))
		pointsOfU := arg.Have(
			"a closed point of U is one of the triple (S, T, O)",
			"∀P:prod(set(A), set(A)). P ∈ «pointsOfU» ⇔ «chartPoint»(P)",
			Simp(Fwd(curve_etale_objects.EtaleChartPointsDef)),
			BySets())
		injective := arg.Have(
			"two points with one image have one trace on T, so they are equal",
			"injective_on(«openPoints», «pointImage»)",
			Simp(Fwd(functions.InjectiveOnDef)),
			Derive(func(c *Argument) {
				Q := c.FixAs[etalePoint]("Q")
				P := c.FixAs[etalePoint]("P")
				given := c.Conjuncts(
					c.Assume(),
					"Q is a closed point of the basic open",
					"so is P",
					"with one image")
				swapQ, swapP := c.TermAs[etalePoint]("(snd(Q), fst(Q))"), c.TermAs[etalePoint]("(snd(P), fst(P))")
				onOpen := c.Have(
					"both, their components exchanged, are closed points of (T[1/b], O[1/b], O[1/b])",
					"«awayPoint»((snd(Q), fst(Q))) ∧ «awayPoint»((snd(P), fst(P)))",
					By(given[0], given[1], pointsOfOpen.At(Q), pointsOfOpen.At(P)))
				traces := c.Have(
					"one image is one trace on S and one on T",
					"fst(snd(U)) ∩ fst((snd(Q), fst(Q))) = fst(snd(U)) ∩ fst((snd(P), fst(P)))",
					By(
						given[2],
						inclusion[1].At(Q),
						inclusion[1].At(P),
						pairs.Snd.At(c.TermAs[Set[A]]("fst(U) ∩ fst(Q)"), c.TermAs[Set[A]]("fst(snd(U)) ∩ snd(Q)")),
						pairs.Snd.At(c.TermAs[Set[A]]("fst(U) ∩ fst(P)"), c.TermAs[Set[A]]("fst(snd(U)) ∩ snd(P)")),
						pairs.Fst.At(c.TermAs[Set[A]]("snd(Q)"), c.TermAs[Set[A]]("fst(Q)")),
						pairs.Fst.At(c.TermAs[Set[A]]("snd(P)"), c.TermAs[Set[A]]("fst(P)"))))
				exchanged := c.Have(
					"so the exchanged points are equal",
					"(snd(Q), fst(Q)) = (snd(P), fst(P))",
					By(onOpen, traces, names[1].At(swapQ, swapP)))
				c.Show(
					"and so are the points",
					By(exchanged, pairs.PairEq, pairs.PairEta.At(Q), pairs.PairEta.At(P)))
			}))
		image := arg.Have(
			"the image is the closed points of U on the second chart where b does not vanish",
			"image(«pointImage», «openPoints») = "+
				"{P:prod(set(A), set(A)) | P ∈ «pointsOfU» ∧ snd(P) ≠ fst(snd(U)) ∧ b ∉ snd(P)}",
			Simp(Fwd(set_basic.Extension)),
			Derive(func(c *Argument) {
				P := c.FixAs[etalePoint]("P")
				c.Iff()
				c.Forward(
					"the image of a point of the basic open is a closed point of U on the second chart avoiding b",
					func(d *Argument, inImage Fact) {
						Q, found := d.UnpackAs[etalePoint](d.Simplified(inImage, Fwd(set_basic.InImage)), "Q")
						from := d.Conjuncts(
							found,
							"P is the image of Q",
							"a closed point of the basic open")
						proper := d.Have(
							"Q meets T in a proper ideal and avoids b",
							"fst(snd(U)) ∩ snd(Q) ≠ fst(snd(U)) ∧ b ∉ snd(Q)",
							By(
								from[1],
								pointsOfOpen.At(Q),
								names[0].At(d.TermAs[etalePoint]("(snd(Q), fst(Q))")),
								pairs.Fst.At(d.TermAs[Set[A]]("snd(Q)"), d.TermAs[Set[A]]("fst(Q)"))))
						second := d.Have(
							"the second component of P is the trace of Q on T",
							"snd(P) = fst(snd(U)) ∩ snd(Q)",
							By(
								Normalized,
								from[0],
								inclusion[1].At(Q),
								pairs.Snd.At(d.TermAs[Set[A]]("fst(U) ∩ fst(Q)"), d.TermAs[Set[A]]("fst(snd(U)) ∩ snd(Q)"))))
						d.Show(
							"so P is a closed point of U whose second component is proper and avoids b",
							BySets(from[0], closed.At(Q), from[1], proper, second))
					})
				c.Backward(
					"a closed point of U on the second chart avoiding b is the image of a point of the basic open",
					func(d *Argument, given Fact) {
						parts := d.Conjuncts(
							given,
							"P is a closed point of U",
							"off the second chart's whole ring",
							"avoiding b")
						second := d.TermAs[Set[A]]("snd(P)")
						onU := d.Have(
							"P is a closed point of (S, T, O)",
							"«chartPoint»(P)",
							By(parts[0], pointsOfU.At(P)))
						clauses := d.Conjuncts(
							d.Unfolded(onU, smooth_curve.CurveClosedPointDef),
							"its first component is S or maximal",
							"its second is T or maximal",
							"not both are whole",
							"the two generate one ideal of O",
							"and that ideal is proper when both are")
						maximal := d.Have(
							"its second component is a maximal ideal of T",
							"maximal_ideal(restrict_ring(field_ring(«separableField»), fst(snd(U))), snd(P))",
							By(clauses[1], parts[1]))
						R, reached := d.UnpackAs[etalePoint](GroupPremises(maximal, parts[2], names[2].At(second)), "R")
						trace := d.Conjuncts(
							reached,
							"R is a closed point of (T[1/b], O[1/b], O[1/b])",
							"whose trace on T is snd(P)")
						Q := d.TermAs[etalePoint]("(snd(R), fst(R))")
						image := d.TermAs[etalePoint]("«pointImage»((snd(R), fst(R)))")
						fstR, sndR := d.TermAs[Set[A]]("fst(R)"), d.TermAs[Set[A]]("snd(R)")
						openQ := d.Have(
							"R with its components exchanged is a point of the basic open",
							"(snd(R), fst(R)) ∈ «openPoints»",
							By(
								trace[0],
								pointsOfOpen.At(Q),
								pairs.Fst.At(sndR, fstR),
								pairs.Snd.At(sndR, fstR),
								pairs.PairEta.At(R)))
						imageSecond := d.Have(
							"its image has second component snd(P)",
							"snd(«pointImage»((snd(R), fst(R)))) = snd(P)",
							By(
								trace[1],
								inclusion[1].At(Q),
								pairs.Snd.At(
									d.TermAs[Set[A]]("fst(U) ∩ fst((snd(R), fst(R)))"),
									d.TermAs[Set[A]]("fst(snd(U)) ∩ snd((snd(R), fst(R)))")),
								pairs.Snd.At(sndR, fstR)))
						imageOnU := d.Have(
							"and is a closed point of (S, T, O)",
							"«chartPoint»(«pointImage»((snd(R), fst(R))))",
							By(openQ, closed.At(Q), pointsOfU.At(image)))
						firsts := d.Have(
							"both are cut from the ideal snd(P) generates in O",
							"fst(«pointImage»((snd(R), fst(R)))) = "+
								"fst(U) ∩ ideal_span(restrict_ring(field_ring(«separableField»), snd(snd(U))), snd(P)) ∧ "+
								"fst(P) = fst(U) ∩ ideal_span(restrict_ring(field_ring(«separableField»), snd(snd(U))), snd(P))",
							By(
								onU,
								imageOnU,
								imageSecond,
								parts[1],
								pair[0],
								pair[1],
								At(Read(smooth_curve.ClosedPointFirstComponent, siteField), S, T, O, t, image),
								At(Read(smooth_curve.ClosedPointFirstComponent, siteField), S, T, O, t, P)))
						equal := d.Have(
							"so the image is P",
							"«pointImage»((snd(R), fst(R))) = P",
							By(imageSecond, firsts, pairs.PairEta.At(image), pairs.PairEta.At(P)))
						d.Show(
							"P is the image of a point of the basic open",
							By(equal, openQ, set_basic.InImage))
					})
			}))
		arg.Show(
			"the four parts",
			By(opened, inclusion[0], injective, image))
	}),
})}

// BasicOpensSeparatePoints — A closed point P of an object U has a basic open
// neighbourhood W, an object with the same function field included in U and
// injective on closed points, that misses any finitely many other closed
// points. P lies on a chart of U, say with maximal ideal m there; the other
// points' ideals on that chart are the whole ring or other maximal ideals, a
// point being determined by its proper component (ClosedPointSecondComponent),
// so none lies in m, and prime avoidance (PrimeAvoidsFiniteIntersection) gives
// c in all of them and not in m. The basic open at c (BasicOpenFirst or
// BasicOpenSecond) holds P and none of the others, and inverting c changes no
// fractions (RingAwayFractionField).
var BasicOpensSeparatePoints = basicOpensSeparatePointsThm{family.Add(registry.ProofEntry{
	Name: "BasicOpensSeparatePoints",
	Key:  "prop_209fe89280577259",
	Build: family.Sections(Statement{
		Binders: "∀X:geometric_curve_on(A). " +
			"∀U:prod(set(A), prod(set(A), set(A))). " +
			"∀P:prod(set(A), set(A)). " +
			"∀T:set(prod(set(A), set(A))).",
		Hypotheses: []string{
			"U ∈ «etaleSite».objects",
			"P ∈ «pointsOfU»",
			"finite(T)",
			"T ⊆ «pointsOfU»",
			"P ∉ T",
		},
		Conclusion: "∃W:prod(set(A), prod(set(A), set(A))). " +
			"    W ∈ «etaleSite».objects ∧ " +
			"    «inclusion»(W, U) ∈ «etaleSite».morphisms ∧ " +
			"    etale_chart_field(«separableField», W) = etale_chart_field(«separableField», U) ∧ " +
			"    injective_on(«pointsOf»(W), «pointMap»(W)) ∧ " +
			"    P ∈ image(«pointMap»(W), «pointsOf»(W)) ∧ " +
			"    (∀Q:prod(set(A), set(A)). Q ∈ T ⇒ Q ∉ image(«pointMap»(W), «pointsOf»(W)))",
		Abbrev: Abbrev{
			// The closed points of an object, and their images in U along the inclusion.
			{Name: "pointsOf", Text: "λW:prod(set(A), prod(set(A), set(A))). " +
				"    etale_chart_points(«separableField», W)"},
			{Name: "pointMap", Text: "λW:prod(set(A), prod(set(A), set(A))). " +
				"    etale_point_image(«inclusion»(W, U))"},
			// The basic opens of U at c, on its first and on its second chart.
			{Name: "firstOpen", Text: "λc:A. " +
				"    (ring_away(field_ring(«separableField»), fst(U), c), " +
				"        ring_away(field_ring(«separableField»), snd(snd(U)), c), " +
				"        ring_away(field_ring(«separableField»), snd(snd(U)), c))"},
			{Name: "secondOpen", Text: "λc:A. " +
				"    (ring_away(field_ring(«separableField»), snd(snd(U)), c), " +
				"        ring_away(field_ring(«separableField»), fst(snd(U)), c), " +
				"        ring_away(field_ring(«separableField»), snd(snd(U)), c))"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		avoid := ctx.Lemma(Statement{
			Binders: "∀L:field_on(A). " +
				"∀C m:set(A). " +
				"∀Z:set(prod(set(A), set(A))). " +
				"∀f:(prod(set(A), set(A)) → set(A)).",
			Hypotheses: []string{
				"subring(field_ring(L), C)",
				"maximal_ideal(restrict_ring(field_ring(L), C), m)",
				"finite(Z)",
				"∀Q:prod(set(A), set(A)). " +
					"    Q ∈ Z ⇒ (f(Q) = C ∨ maximal_ideal(restrict_ring(field_ring(L), C), f(Q))) ∧ f(Q) ≠ m",
			},
			Conclusion: "∃c:A. c ∈ C ∧ c ≠ L.zero ∧ c ∉ m ∧ (∀Q:prod(set(A), set(A)). Q ∈ Z ⇒ c ∈ f(Q))",
		}, func(
			a *Argument,
			L field.FieldFact[on.L],
			C, m *Expr[Set[A]],
			Z *Expr[Set[etalePoint]],
			f *Arrow[etalePoint, Set[A]],
			subring, maximal, finiteZ, others Fact,
		) {
			chart := a.TermAs[RingOps[A]]("restrict_ring(field_ring(L), C)")
			ringC := a.Have(
				"C is a ring",
				"comm_ring_on(restrict_ring(field_ring(L), C))",
				By(subring, comm_ring.SubringRingOn.Read(field.RingOn.Read(L)).At(C)))
			ideals := a.TermAs[Set[Set[A]]]("image(f, Z)")
			apart := a.Have(
				"each ideal f(Q) of C is the whole ring or another maximal ideal, so none lies in m",
				"∀I:set(A). I ∈ image(f, Z) ⇒ ring_ideal(restrict_ring(field_ring(L), C), I) ∧ ¬(I ⊆ m)",
				Derive(func(b *Argument) {
					b.FixAs[Set[A]]("I")
					Q, found := b.UnpackAs[etalePoint](b.Simplified(b.Assume(), Fwd(set_basic.InImage)), "Q")
					from := b.Conjuncts(
						found,
						"I is f(Q)",
						"for Q in Z")
					about := b.Conjuncts(
						GroupPremises(from[1], others.At(Q)),
						"f(Q) is C or maximal",
						"and is not m")
					b.Cases(b.TermAs[Bool]("f(Q) = C"))
					b.When(
						"the whole ring holds one, which m misses",
						func(c *Argument, whole Fact) {
							c.Show(
								"an ideal not inside m",
								BySets(
									from[0],
									whole,
									ringC,
									subring,
									maximal,
									ring_ideal.CarrierIdeal.Read(ringC),
									module_record.RestrictRingCarrier,
									ring_ideal.MaximalIdealProper.At(chart, m),
									comm_ring.SubringOne.At(a.TermAs[RingOps[A]]("field_ring(L)"), C)))
						})
					b.Otherwise(
						"a maximal ideal other than m does not lie in m",
						func(c *Argument, proper Fact) {
							other := c.TermAs[Set[A]]("f(Q)")
							c.Show(
								"an ideal not inside m",
								By(
									from[0],
									proper,
									about[0],
									about[1],
									maximal,
									ring_ideal.MaximalIdealIdeal.At(chart, other),
									ring_ideal.MaximalIdealIdeal.At(chart, m),
									ring_ideal.MaximalIdealProper.At(chart, m),
									ring_ideal.MaximalIdealMaximal.At(chart, other, m)))
						})
				}))
			prime := a.Have(
				"m is prime",
				"prime_ideal(restrict_ring(field_ring(L), C), m)",
				By(maximal, ring_ideal.MaximalIsPrime.Read(ringC).At(m)))
			finitely := a.Have(
				"there are finitely many ideals f(Q)",
				"finite(image(f, Z))",
				By(finiteZ, finite_set.FiniteImage.At(f, Z)))
			c, chosen := a.UnpackAs[A](
				GroupPremises(
					prime, finitely, apart, ring_ideal.PrimeAvoidsFiniteIntersection.Read(ringC).At(m, ideals)),
				"c")
			found := a.Conjuncts(
				chosen,
				"c lies in C",
				"outside m",
				"and in every f(Q)")
			a.Take(c)
			a.Show(
				"c is nonzero, zero lying in m, and lies in f(Q) for each Q in Z",
				BySets(
					found[0],
					found[1],
					found[2],
					maximal,
					module_record.RestrictRingCarrier,
					ring_ideal.MaximalIdealIdeal.At(chart, m),
					ring_ideal.IdealZero.At(chart, m),
					set_basic.InImage))
		})
		return ctx.Theorem(headline, func(
			arg *Argument,
			x Fact,
			U *Expr[etaleChart],
			P *Expr[etalePoint],
			T *Expr[Set[etalePoint]],
			object, onPoints, finiteT, insideT, outsideT Fact,
		) {
			curveX := smooth_curve.ReadGeometricCurve(arg, x)
			t := curveX.Coordinate
			base := readCurveBase(arg, x)
			siteField := base.field
			F := arg.TermAs[FieldOps[A]]("«separableField»")
			ringF := arg.TermAs[RingOps[A]]("field_ring(«separableField»)")
			chart0 := arg.TermAs[Set[A]]("«geometricChart0»")
			chart1 := arg.TermAs[Set[A]]("«geometricChart1»")
			first := arg.TermAs[Set[A]]("fst(U)")
			second := arg.TermAs[Set[A]]("fst(snd(U))")
			overlap := arg.TermAs[Set[A]]("snd(snd(U))")
			rings := arg.Simplified(GroupPremises(object, curve_etale_objects.PlaceChartRings.Read(x).At(U)))
			pair := arg.Conjuncts(
				arg.Unfolded(
					arg.Have(
						"U is a chart pair over the base",
						"etale_chart_pair(«separableField», X.coordinate, «geometricChart0», «geometricChart1», U)",
						By(object, curve_etale_objects.EtaleCategoryObjectIff.At(F, t, chart0, chart1, U))),
					curve_etale_objects.EtaleChartPairDef),
				"its overlap ring lies in the field",
				"it is biaffine at t",
				"its first chart ring is a tower over the base's first chart",
				"its second over the base's second")
			pointsOfU := arg.Have(
				"a closed point of U is one of the triple (S, T, O)",
				"∀Q:prod(set(A), set(A)). Q ∈ «pointsOfU» ⇔ «chartPoint»(Q)",
				Simp(Fwd(curve_etale_objects.EtaleChartPointsDef)),
				BySets())
			onU := arg.Have(
				"P is a closed point of (S, T, O)",
				"«chartPoint»(P)",
				By(onPoints, pointsOfU.At(P)))
			clauses := arg.Conjuncts(
				arg.Unfolded(onU, smooth_curve.CurveClosedPointDef),
				"its first component is S or maximal",
				"its second is T or maximal",
				"not both are whole",
				"the two generate one ideal of O",
				"and that ideal is proper when both are")
			others := arg.Have(
				"the other points are closed points of (S, T, O) other than P",
				"∀Q:prod(set(A), set(A)). Q ∈ T ⇒ «chartPoint»(Q) ∧ Q ≠ P",
				arg.ForEach(func(Q *Expr[etalePoint]) Action {
					return BySets(insideT, outsideT, pointsOfU.At(Q))
				}))
			unchanged := arg.Have(
				"inverting a nonzero c of the overlap ring changes no fractions",
				Statement{
					Binders:    "∀c:A.",
					Hypotheses: []string{"c ∈ snd(snd(U))", "c ≠ «separableField».zero"},
					Conclusion: "subring_localization(field_ring(«separableField»), " +
						"    ring_away(field_ring(«separableField»), snd(snd(U)), c), " +
						"    {«separableField».zero}) = " +
						"subring_localization(field_ring(«separableField»), snd(snd(U)), {«separableField».zero})",
				},
				Derive(func(b *Argument) {
					c := b.FixAs[A]("c")
					given := b.Conjuncts(
						b.Assume(),
						"c lies in O",
						"and is nonzero")
					away := b.TermAs[Set[A]]("ring_away(field_ring(«separableField»), snd(snd(U)), c)")
					b.Show(
						"O[1/c] and O generate one field",
						By(
							rings,
							given[0],
							given[1],
							Read(field.RingOn, siteField),
							ring_away.RingAwaySubring.At(ringF, overlap, c),
							At(Read(ring_away.RingAwayFractionField, siteField), overlap, c),
							At(Read(subring_localization.SubringLocalizationAtZero, siteField), overlap),
							At(Read(subring_localization.SubringLocalizationAtZero, siteField), away)))
				}))
			arg.Cases(arg.TermAs[Bool]("fst(P) = fst(U)"))
			arg.When(
				"P lies off the first chart, so on the second, and a basic open of the second chart serves",
				func(b *Argument, offFirst Fact) {
					onSecond := b.Have(
						"the second component of P is a maximal ideal of T",
						"snd(P) ≠ fst(snd(U)) ∧ "+
							"maximal_ideal(restrict_ring(field_ring(«separableField»), fst(snd(U))), snd(P))",
						By(Normalized, offFirst, clauses[1], clauses[2]))
					parts := b.Conjuncts(
						onSecond,
						"snd(P) is proper",
						"and maximal")
					determined := b.Have(
						"a closed point of U with the proper second component of P is P",
						"∀Q:prod(set(A), set(A)). «chartPoint»(Q) ∧ snd(Q) = snd(P) ⇒ Q = P",
						Derive(func(c *Argument) {
							Q := c.FixAs[etalePoint]("Q")
							given := c.Conjuncts(
								c.Assume(),
								"Q is a closed point of U",
								"with the second component of P")
							c.Show(
								"both are cut from the ideal snd(P) generates",
								By(
									given[0],
									given[1],
									onU,
									parts[0],
									pair[0],
									pair[1],
									At(Read(smooth_curve.ClosedPointFirstComponent, siteField), first, second, overlap, t, Q),
									At(Read(smooth_curve.ClosedPointFirstComponent, siteField), first, second, overlap, t, P),
									pairs.PairEta.At(Q),
									pairs.PairEta.At(P)))
						}))
					c, chosen := b.UnpackAs[A](
						GroupPremises(
							rings,
							parts[1],
							finiteT,
							b.Have(
								"the second components of the other points are T or maximal, and not snd(P)",
								Statement{
									Binders:    "∀Q:prod(set(A), set(A)).",
									Hypotheses: []string{"Q ∈ T"},
									Conclusion: "(snd(Q) = fst(snd(U)) ∨ " +
										"    maximal_ideal(restrict_ring(field_ring(«separableField»), fst(snd(U))), snd(Q))) ∧ " +
										"snd(Q) ≠ snd(P)",
								},
								b.ForEach(func(Q *Expr[etalePoint]) Action {
									return By(others.At(Q), determined.At(Q), smooth_curve.CurveClosedPointDef)
								})),
							At(
								Read(avoid, siteField),
								second,
								b.TermAs[Set[A]]("snd(P)"),
								T,
								b.TermAs[Fun[etalePoint, Set[A]]]("λQ:prod(set(A), set(A)). snd(Q)"))),
						"c")
					found := b.Conjuncts(
						chosen,
						"c lies in T",
						"is nonzero",
						"lies outside snd(P)",
						"and in every other snd(Q)")
					opened := b.Conjuncts(
						GroupPremises(
							object,
							found[0],
							found[1],
							At(Read(BasicOpenSecond, x), U, c)),
						"the basic open at c is an object",
						"included in U",
						"injective on closed points",
						"with the points of U on the second chart avoiding c as image")
					sameField := b.Have(
						"the basic open has the function field of U, inverting c changing no fractions",
						"etale_chart_field(«separableField», «secondOpen»(c)) = etale_chart_field(«separableField», U)",
						Simp(Fwd(curve_etale_objects.EtaleChartFieldDef), Fwd(pairs.Snd)),
						BySets(rings, found[0], found[1], unchanged.At(c)))
					reaches := b.Have(
						"its image holds P and none of the others",
						"P ∈ image(«pointMap»(«secondOpen»(c)), «pointsOf»(«secondOpen»(c))) ∧ "+
							"(∀Q:prod(set(A), set(A)). "+
							"    Q ∈ T ⇒ Q ∉ image(«pointMap»(«secondOpen»(c)), «pointsOf»(«secondOpen»(c))))",
						BySets(opened[3], onPoints, parts[0], found[2], found[3]))
					b.Take(b.TermAs[etaleChart]("«secondOpen»(c)"))
					b.Show(
						"the basic open at c serves",
						By(opened[0], opened[1], sameField, opened[2], reaches))
				})
			arg.Otherwise(
				"P lies on the first chart, and a basic open of the first chart serves",
				func(b *Argument, onFirst Fact) {
					maximal := b.Have(
						"the first component of P is a maximal ideal of S",
						"maximal_ideal(restrict_ring(field_ring(«separableField»), fst(U)), fst(P))",
						By(onFirst, clauses[0]))
					determined := b.Have(
						"a closed point of U with the proper first component of P is P",
						"∀Q:prod(set(A), set(A)). «chartPoint»(Q) ∧ fst(Q) = fst(P) ⇒ Q = P",
						Derive(func(c *Argument) {
							Q := c.FixAs[etalePoint]("Q")
							given := c.Conjuncts(
								c.Assume(),
								"Q is a closed point of U",
								"with the first component of P")
							c.Show(
								"both are cut from the ideal fst(P) generates",
								By(
									given[0],
									given[1],
									onU,
									onFirst,
									pair[0],
									pair[1],
									At(Read(smooth_curve.ClosedPointSecondComponent, siteField), first, second, overlap, t, Q),
									At(Read(smooth_curve.ClosedPointSecondComponent, siteField), first, second, overlap, t, P),
									pairs.PairEta.At(Q),
									pairs.PairEta.At(P)))
						}))
					c, chosen := b.UnpackAs[A](
						GroupPremises(
							rings,
							maximal,
							finiteT,
							b.Have(
								"the first components of the other points are S or maximal, and not fst(P)",
								Statement{
									Binders:    "∀Q:prod(set(A), set(A)).",
									Hypotheses: []string{"Q ∈ T"},
									Conclusion: "(fst(Q) = fst(U) ∨ " +
										"    maximal_ideal(restrict_ring(field_ring(«separableField»), fst(U)), fst(Q))) ∧ " +
										"fst(Q) ≠ fst(P)",
								},
								b.ForEach(func(Q *Expr[etalePoint]) Action {
									return By(others.At(Q), determined.At(Q), smooth_curve.CurveClosedPointDef)
								})),
							At(
								Read(avoid, siteField),
								first,
								b.TermAs[Set[A]]("fst(P)"),
								T,
								b.TermAs[Fun[etalePoint, Set[A]]]("λQ:prod(set(A), set(A)). fst(Q)"))),
						"c")
					found := b.Conjuncts(
						chosen,
						"c lies in S",
						"is nonzero",
						"lies outside fst(P)",
						"and in every other fst(Q)")
					opened := b.Conjuncts(
						GroupPremises(
							object,
							found[0],
							found[1],
							At(Read(BasicOpenFirst, x), U, c)),
						"the basic open at c is an object",
						"included in U",
						"injective on closed points",
						"with the points of U on the first chart avoiding c as image")
					sameField := b.Have(
						"the basic open has the function field of U, inverting c changing no fractions",
						"etale_chart_field(«separableField», «firstOpen»(c)) = etale_chart_field(«separableField», U)",
						Simp(Fwd(curve_etale_objects.EtaleChartFieldDef), Fwd(pairs.Snd)),
						BySets(rings, found[0], found[1], unchanged.At(c)))
					reaches := b.Have(
						"its image holds P and none of the others",
						"P ∈ image(«pointMap»(«firstOpen»(c)), «pointsOf»(«firstOpen»(c))) ∧ "+
							"(∀Q:prod(set(A), set(A)). "+
							"    Q ∈ T ⇒ Q ∉ image(«pointMap»(«firstOpen»(c)), «pointsOf»(«firstOpen»(c))))",
						BySets(opened[3], onPoints, onFirst, found[2], found[3]))
					b.Take(b.TermAs[etaleChart]("«firstOpen»(c)"))
					b.Show(
						"the basic open at c serves",
						By(opened[0], opened[1], sameField, opened[2], reaches))
				})
		})
	}),
})}
