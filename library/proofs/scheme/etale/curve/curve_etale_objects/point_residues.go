// point_residues.go — the closed points of an object of the étale site of
// the geometric curve: the charts of the base are regular of dimension
// one inside the ambient field, so the chart rings of every object are,
// the ideals of a closed point are not zero, and its residue field is the
// field of closed constants.

package curve_etale_objects

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/chart_ideal"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/residue_points"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/separable_closure"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/fractional_ideal"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_ideal"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/scheme/algebraic_curve"
	"github.com/euc-ai/xugo/library/proofs/scheme/geometric_curve"
	"github.com/euc-ai/xugo/library/proofs/scheme/lattice_pair"
	"github.com/euc-ai/xugo/library/proofs/scheme/smooth_curve"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/proofs/sets/set_product"
	"github.com/euc-ai/xugo/library/registry"
)

// BaseChartsRegular — the charts of the geometric curve are Dedekind charts over the closed constants inside the ambient field of its site: they hold the closed constants, an algebraically closed subfield of it, and each nonzero ideal of a chart is invertible there with a quotient of finite dimension over the closed constants. Both hold in the geometric function field, and neither sees the larger field: the ideals and their quotients are read on the chart alone, and an invertible ideal stays invertible in a larger field.
var BaseChartsRegular = baseChartsRegularThm{family.Add(registry.ProofEntry{
	Name: "BaseChartsRegular",
	Key:  "prop_50785055708aebf3",
	Build: family.Theorem(Statement{
		Binders: "∀X:geometric_curve_on(A).",
		Conclusion: "subfield(«separableField», algebraic_elements(X.ambient, X.constants)) ∧ " +
			"algebraically_closed_field( " +
			"    restrict_field(«separableField», algebraic_elements(X.ambient, X.constants))) ∧ " +
			"algebraic_elements(X.ambient, X.constants) ⊆ «geometricChart0» ∧ " +
			"algebraic_elements(X.ambient, X.constants) ⊆ «geometricChart1» ∧ " +
			"dedekind_chart(«separableField», " +
			"    algebraic_elements(X.ambient, X.constants), " +
			"    «geometricChart0») ∧ " +
			"dedekind_chart(«separableField», algebraic_elements(X.ambient, X.constants), «geometricChart1»)",
	}, func(
		a *Argument,
		x Fact,
	) {
		curveX := smooth_curve.ReadGeometricCurve(a, x)
		algebraicallyClosed := curveX.Closed
		inField := curveX.Subfield
		smooth := curveX.Smooth
		M, K, k, A0, A1, A01, t :=
			curveX.Ambient,
			curveX.Functions,
			curveX.Constants,
			curveX.Chart0,
			curveX.Chart1,
			curveX.Overlap,
			curveX.Coordinate
		ambient := a.TermAs[FieldOps[A]]("X.ambient")
		ringM := a.TermAs[RingOps[A]]("field_ring(X.ambient)")
		site := a.TermAs[FieldOps[A]]("«separableField»")
		G := a.TermAs[Set[A]]("«geometricField»")
		closure := a.TermAs[Set[A]]("separable_closure(X.ambient, «geometricField»)")
		constants := a.TermAs[Set[A]]("algebraic_elements(X.ambient, X.constants)")
		chart0 := a.TermAs[Set[A]]("«geometricChart0»")
		chart1 := a.TermAs[Set[A]]("«geometricChart1»")
		overlap := a.TermAs[Set[A]]("«geometricOverlap»")
		line := a.Conjuncts(
			GroupPremises(
				inField, smooth, geometric_curve.GeometricCurveOverLine.Read(M).At(K, k, A0, A1, A01, t)),
			"the geometric function field is a subfield of M",
			"it is a field",
			"the geometric curve lies over its line",
			"its overlap ring lies in the geometric function field",
			"it is biaffine at t")
		first := a.Conjuncts(
			GroupPremises(
				line[0],
				line[2],
				algebraic_curve.CurveOverLineFirstChart.Read(M).At(G, constants, chart0, chart1, overlap, t)),
			"the first chart is a subring of M",
			"the overlap ring is a subring of M",
			"the first chart lies in the geometric function field",
			"so does the overlap ring",
			"the first chart holds the closed constants",
			"it lies in the overlap ring",
			"it holds t",
			"a power of t carries the overlap ring into it",
			"the polynomials in t are a subring of M",
			"they lie in the first chart",
			"the first chart is finite over them",
			"its fractions are the geometric function field")
		swapped := a.Have(
			"with the charts exchanged the curve lies over the line of the inverse of t",
			"curve_over_line(«geometricFunctionField», "+
				"    algebraic_elements(X.ambient, X.constants), "+
				"    «geometricFunctionField».inv(X.coordinate), "+
				"    «geometricChart1», "+
				"    «geometricChart0», "+
				"    «geometricOverlap»)",
			By(
				line[1],
				line[2],
				algebraic_curve.CurveSwap.At(
					a.TermAs[FieldOps[A]]("«geometricFunctionField»"), constants, chart0, chart1, overlap, t)))
		second := a.Conjuncts(
			GroupPremises(
				line[0],
				swapped,
				algebraic_curve.CurveOverLineFirstChart.Read(M).At(
					G, constants, chart1, chart0, overlap, a.TermAs[A]("«geometricFunctionField».inv(X.coordinate)"))),
			"the second chart is a subring of M",
			"the overlap ring is a subring of M",
			"the second chart lies in the geometric function field",
			"so does the overlap ring",
			"the second chart holds the closed constants",
			"it lies in the overlap ring",
			"it holds the inverse of t",
			"a power of the inverse of t carries the overlap ring into it",
			"the polynomials in the inverse of t are a subring of M",
			"they lie in the second chart",
			"the second chart is finite over them",
			"its fractions are the geometric function field")
		separable := a.Have(
			"the separable closure is a subfield of M that holds the geometric function field",
			"subfield(X.ambient, separable_closure(X.ambient, «geometricField»)) ∧ "+
				"«geometricField» ⊆ separable_closure(X.ambient, «geometricField»)",
			By(algebraicallyClosed, line[0], separable_closure.SeparableClosureUnion.Read(M).At(G)))
		siteField := a.Have(
			"the ambient field of the site is a field",
			"field_on(«separableField»)",
			By(separable, field.SubfieldFieldOn.Read(M).At(closure)))
		geometricInSite := a.Have(
			"the geometric function field is a subfield of the ambient field",
			"subfield(«separableField», «geometricField»)",
			By(line[0], separable, field.SubfieldRestrict.At(ambient, closure, G)))
		inClosure := a.Have(
			"the two charts and the closed constants lie in the separable closure",
			"«geometricChart0» ⊆ separable_closure(X.ambient, «geometricField») ∧ "+
				"«geometricChart1» ⊆ separable_closure(X.ambient, «geometricField») ∧ "+
				"algebraic_elements(X.ambient, X.constants) ⊆ separable_closure(X.ambient, «geometricField»)",
			BySets(first[2], second[2], first[4], separable))
		geometricConstants := a.Have(
			"the closed constants are a subfield of the geometric function field",
			"subfield(«geometricFunctionField», algebraic_elements(X.ambient, X.constants))",
			By(
				line[1],
				line[2],
				smooth_curve.ChartSubring.At(
					a.TermAs[FieldOps[A]]("«geometricFunctionField»"), constants, chart0, chart1, overlap, t)))
		subrings := a.Have(
			"the two charts are subrings of the ambient field",
			"subring(field_ring(«separableField»), «geometricChart0») ∧ "+
				"subring(field_ring(«separableField»), «geometricChart1»)",
			By(
				first[0],
				second[0],
				inClosure,
				comm_ring.SubringRestrict.At(ringM, chart0, closure),
				comm_ring.SubringRestrict.At(ringM, chart1, closure),
				field.RestrictFieldRing.At(ambient, closure)))
		closedField := a.Have(
			"the closed constants are an algebraically closed field",
			"algebraically_closed_field( "+
				"    restrict_field(«separableField», algebraic_elements(X.ambient, X.constants)))",
			Derive(func(b *Argument) {
				_, _, data := b.Unpack2As[Set[A], Set[A]](
					GroupPremises(geometric_curve.GeometricComparisonChartData.Read(x)),
					"E",
					"F")
				b.Show(
					"read as a subfield of the geometric function field or of the ambient field, they are one field",
					By(
						data,
						field.RestrictFieldTwice.At(ambient, G, constants),
						field.RestrictFieldTwice.At(ambient, closure, constants)))
			}))
		regular := a.Conjuncts(
			GroupPremises(geometric_curve.GeometricPointsRegular.Read(x)),
			"the nonzero ideals of the first chart are invertible in the geometric function field",
			"so are those of the second chart",
			"the closed points are the regular points of the biaffine curve",
			"there are infinitely many of them")
		ideals0 := a.Have(
			"a nonzero ideal of the first chart is invertible in the ambient field and of finite codimension",
			Statement{
				Binders: "∀I:set(A).",
				Hypotheses: []string{
					"ring_ideal(restrict_ring(field_ring(«separableField»), «geometricChart0»), I)",
					"I ≠ {«separableField».zero}",
				},
				Conclusion: "invertible_fractional(field_ring(«separableField»), «geometricChart0», I) ∧ " +
					"finite_dimensional( " +
					"    restrict_ring(field_ring(«separableField»), algebraic_elements(X.ambient, X.constants)), " +
					"    quotient_module( " +
					"        restrict_module(regular_module(field_ring(«separableField»)), «geometricChart0»), I))",
			},
			Derive(func(b *Argument) {
				I := b.FixAs[Set[A]]("I")
				given := b.Conjuncts(
					b.Assume(),
					"I is an ideal of the first chart",
					"I is not zero")
				inM := b.Have(
					"I is an ideal of the first chart read in M",
					"ring_ideal(restrict_ring(field_ring(X.ambient), «geometricChart0»), I)",
					By(given[0], field.RestrictFieldRecords.At(ambient, closure, chart0)))
				geometric := b.Have(
					"I is invertible in the geometric function field",
					"invertible_fractional(field_ring(«geometricFunctionField»), «geometricChart0», I)",
					By(
						inM,
						given[1],
						field.RestrictFieldRing.At(ambient, G),
						field.RestrictFieldRecords.At(ambient, G, chart0),
						regular[0]))
				invertible := b.Have(
					"so it is invertible in the ambient field, a larger one",
					"invertible_fractional(field_ring(«separableField»), «geometricChart0», I)",
					By(
						geometric,
						siteField,
						geometricInSite,
						subrings,
						first[2],
						field.RestrictFieldTwice.At(ambient, closure, G),
						fractional_ideal.InvertibleFieldExtension.At(site, G, chart0, I)))
				finite := b.Have(
					"its quotient is the one read in the geometric function field, of finite dimension",
					"finite_dimensional( "+
						"    restrict_ring(field_ring(«separableField»), algebraic_elements(X.ambient, X.constants)), "+
						"    quotient_module( "+
						"        restrict_module(regular_module(field_ring(«separableField»)), «geometricChart0»), I))",
					By(
						line[1],
						line[2],
						inM,
						given[1],
						field.RestrictFieldRecords.At(ambient, G, chart0),
						field.RestrictFieldRecords.At(ambient, G, constants),
						field.RestrictFieldRecords.At(ambient, closure, constants),
						field.RestrictFieldRecords.At(ambient, closure, chart0),
						algebraic_curve.NonzeroIdealFiniteColength.At(
							a.TermAs[FieldOps[A]]("«geometricFunctionField»"), constants, chart0, chart1, overlap, t, I)))
				b.Show(
					"both",
					By(invertible, finite))
			}))
		ideals1 := a.Have(
			"so is a nonzero ideal of the second chart",
			Statement{
				Binders: "∀I:set(A).",
				Hypotheses: []string{
					"ring_ideal(restrict_ring(field_ring(«separableField»), «geometricChart1»), I)",
					"I ≠ {«separableField».zero}",
				},
				Conclusion: "invertible_fractional(field_ring(«separableField»), «geometricChart1», I) ∧ " +
					"finite_dimensional( " +
					"    restrict_ring(field_ring(«separableField»), algebraic_elements(X.ambient, X.constants)), " +
					"    quotient_module( " +
					"        restrict_module(regular_module(field_ring(«separableField»)), «geometricChart1»), I))",
			},
			Derive(func(b *Argument) {
				I := b.FixAs[Set[A]]("I")
				given := b.Conjuncts(
					b.Assume(),
					"I is an ideal of the second chart",
					"I is not zero")
				inM := b.Have(
					"I is an ideal of the second chart read in M",
					"ring_ideal(restrict_ring(field_ring(X.ambient), «geometricChart1»), I)",
					By(given[0], field.RestrictFieldRecords.At(ambient, closure, chart1)))
				geometric := b.Have(
					"I is invertible in the geometric function field",
					"invertible_fractional(field_ring(«geometricFunctionField»), «geometricChart1», I)",
					By(
						inM,
						given[1],
						field.RestrictFieldRing.At(ambient, G),
						field.RestrictFieldRecords.At(ambient, G, chart1),
						regular[1]))
				invertible := b.Have(
					"so it is invertible in the ambient field, a larger one",
					"invertible_fractional(field_ring(«separableField»), «geometricChart1», I)",
					By(
						geometric,
						siteField,
						geometricInSite,
						subrings,
						second[2],
						field.RestrictFieldTwice.At(ambient, closure, G),
						fractional_ideal.InvertibleFieldExtension.At(site, G, chart1, I)))
				finite := b.Have(
					"its quotient is the one read in the geometric function field, of finite dimension",
					"finite_dimensional( "+
						"    restrict_ring(field_ring(«separableField»), algebraic_elements(X.ambient, X.constants)), "+
						"    quotient_module( "+
						"        restrict_module(regular_module(field_ring(«separableField»)), «geometricChart1»), I))",
					By(
						line[1],
						line[2],
						inM,
						given[1],
						field.RestrictFieldRecords.At(ambient, G, chart1),
						field.RestrictFieldRecords.At(ambient, G, constants),
						field.RestrictFieldRecords.At(ambient, closure, constants),
						field.RestrictFieldRecords.At(ambient, closure, chart1),
						algebraic_curve.NonzeroIdealFiniteColength.At(
							a.TermAs[FieldOps[A]]("«geometricFunctionField»"), constants, chart0, chart1, overlap, t, I)))
				b.Show(
					"both",
					By(invertible, finite))
			}))
		a.Show(
			"the constants lie in both charts, and each chart is a Dedekind chart over them",
			SplitConjAll(
				Case(
					"the closed constants are a subfield of the ambient field",
					By(
						line[0],
						geometricConstants,
						inClosure,
						field.SubfieldTrans.At(ambient, G, constants),
						field.SubfieldRestrict.At(ambient, closure, constants))),
				Case(
					"they are algebraically closed",
					By(closedField)),
				Case(
					"the first chart holds the closed constants",
					By(first[4])),
				Case(
					"the second chart holds the closed constants",
					By(second[4])),
				Case(
					"the first chart is a Dedekind chart over them",
					By(ideals0, chart_ideal.DedekindChartDef.At(site, constants, chart0))),
				Case(
					"so is the second",
					By(ideals1, chart_ideal.DedekindChartDef.At(site, constants, chart1)))))
	}),
})}

// ChartPrimeResidues — a nonzero prime ideal of a chart ring of an object of the étale site is maximal, with the closed constants as residue field: the chart ring is a tower of standard étale extensions over a chart of the base, so its nonzero ideals have quotients of finite dimension over the closed constants, a prime of finite codimension is maximal, and the residue field, finite over an algebraically closed field, is that field.
var ChartPrimeResidues = chartPrimeResiduesThm{family.Add(registry.ProofEntry{
	Name: "ChartPrimeResidues",
	Key:  "prop_19abb9741a7fd180",
	Build: family.Theorem(Statement{
		Binders: "∀X:geometric_curve_on(A). ∀U:prod(set(A), prod(set(A), set(A))). ∀p:set(A).",
		Hypotheses: []string{
			"U ∈ «etaleSite».objects",
		},
		Conclusion: "(prime_ideal(restrict_ring(field_ring(«separableField»), fst(U)), p) ∧ " +
			"    p ≠ {«separableField».zero} ⇒ " +
			"    maximal_ideal(restrict_ring(field_ring(«separableField»), fst(U)), p) ∧ " +
			"    rational_ideal(field_ring(«separableField»), " +
			"        algebraic_elements(X.ambient, X.constants), " +
			"        fst(U), " +
			"        p)) ∧ " +
			"(prime_ideal(restrict_ring(field_ring(«separableField»), fst(snd(U))), p) ∧ " +
			"    p ≠ {«separableField».zero} ⇒ " +
			"    maximal_ideal(restrict_ring(field_ring(«separableField»), fst(snd(U))), p) ∧ " +
			"    rational_ideal(field_ring(«separableField»), " +
			"        algebraic_elements(X.ambient, X.constants), " +
			"        fst(snd(U)), " +
			"        p))",
	}, func(
		a *Argument,
		x Fact,
		U *Expr[etaleChart],
		isObject Fact,
		p *Expr[Set[A]],
	) {
		site := a.TermAs[FieldOps[A]]("«separableField»")
		constants := a.TermAs[Set[A]]("algebraic_elements(X.ambient, X.constants)")
		first := a.TermAs[Set[A]]("fst(U)")
		second := a.TermAs[Set[A]]("fst(snd(U))")
		base := a.Conjuncts(
			GroupPremises(BaseChartsRegular.Read(x)),
			"the closed constants are a subfield of the ambient field",
			"they are algebraically closed",
			"the base's first chart holds them",
			"so does its second chart",
			"the first chart is a Dedekind chart over them",
			"so is the second chart")
		rings := a.Conjuncts(
			GroupPremises(isObject, PlaceChartRings.Read(x).At(U)),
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
		pair := a.Conjuncts(
			GroupPremises(isObject, objectDedekindPair.Read(x).At(U)),
			"the function field of U is a subfield of M",
			"it holds the geometric function field",
			"and is finite over it",
			"and over k(t)",
			"it is made of the fractions of the overlap ring",
			"the charts glue at t",
			"the first chart ring holds the first geometric chart",
			"the second holds the second",
			"the first chart ring holds the closed constants",
			"so does the second",
			"the first chart ring is a Dedekind chart over the closed constants",
			"so is the second",
			"the first chart ring is unramified over the first geometric chart",
			"the second over the second",
			"the first chart ring is of finite type over k[t]",
			"the closed points are the regular points of the pair")
		ideals0 := a.Unfolded(pair[10], chart_ideal.DedekindChartDef)
		ideals1 := a.Unfolded(pair[11], chart_ideal.DedekindChartDef)
		a.Show(
			"on either chart ring a nonzero prime has finite "+
				"codimension, hence is maximal with the constants as residues",
			SplitConj(
				Case(
					"a nonzero prime of the first chart ring",
					Derive(func(b *Argument) {
						given := b.Conjuncts(
							b.Assume(),
							"p is a prime ideal",
							"p is not zero")
						finite := b.Have(
							"its quotient has finite dimension over the closed constants",
							"finite_dimensional( "+
								"    restrict_ring(field_ring(«separableField»), algebraic_elements(X.ambient, X.constants)), "+
								"    quotient_module(restrict_module(regular_module(field_ring(«separableField»)), fst(U)), p))",
							By(given[0], given[1], ring_ideal.PrimeIdealDef, ideals0.At(p)))
						maximal := b.Have(
							"a prime of finite codimension over a field is maximal",
							"maximal_ideal(restrict_ring(field_ring(«separableField»), fst(U)), p)",
							By(
								rings[0],
								base[0],
								rings[1],
								pair[8],
								given[0],
								finite,
								residue_points.FiniteResiduesPrimeMaximal.At(site, constants, first, p)))
						b.Show(
							"and its residues are the closed constants, an algebraically closed field",
							By(
								maximal,
								rings[0],
								base[1],
								base[0],
								rings[1],
								pair[8],
								finite,
								residue_points.ClosedConstantsResidues.At(site, constants, first, p)))
					})),
				Case(
					"a nonzero prime of the second chart ring",
					Derive(func(b *Argument) {
						given := b.Conjuncts(
							b.Assume(),
							"p is a prime ideal",
							"p is not zero")
						finite := b.Have(
							"its quotient has finite dimension over the closed constants",
							"finite_dimensional( "+
								"    restrict_ring(field_ring(«separableField»), algebraic_elements(X.ambient, X.constants)), "+
								"    quotient_module(restrict_module(regular_module(field_ring(«separableField»)), fst(snd(U))), "+
								"        p))",
							By(given[0], given[1], ring_ideal.PrimeIdealDef, ideals1.At(p)))
						maximal := b.Have(
							"a prime of finite codimension over a field is maximal",
							"maximal_ideal(restrict_ring(field_ring(«separableField»), fst(snd(U))), p)",
							By(
								rings[0],
								base[0],
								rings[2],
								pair[9],
								given[0],
								finite,
								residue_points.FiniteResiduesPrimeMaximal.At(site, constants, second, p)))
						b.Show(
							"and its residues are the closed constants, an algebraically closed field",
							By(
								maximal,
								rings[0],
								base[1],
								base[0],
								rings[2],
								pair[9],
								finite,
								residue_points.ClosedConstantsResidues.At(site, constants, second, p)))
					}))))
	}),
})}

// PointIdealsNonzero — neither ideal of a closed point of an object of the étale site is zero: were one zero, so would be the other, the two spanning one ideal of the overlap ring; zero would then be a maximal ideal of both chart rings and their only one, so every closed point of the object would carry the whole chart ring or zero on each chart, four pairs at most, while an object has infinitely many closed points.
var PointIdealsNonzero = pointIdealsNonzeroThm{family.Add(registry.ProofEntry{
	Name: "PointIdealsNonzero",
	Key:  "prop_9464309797e2a025",
	Build: family.Theorem(Statement{
		Binders: "∀X:geometric_curve_on(A). " +
			"∀U:prod(set(A), prod(set(A), set(A))). " +
			"∀P:prod(set(A), set(A)).",
		Hypotheses: []string{
			"U ∈ «etaleSite».objects",
			"P ∈ etale_chart_points(«separableField», U)",
		},
		Conclusion: "fst(P) ≠ {«separableField».zero} ∧ snd(P) ≠ {«separableField».zero}",
	}, func(
		a *Argument,
		x Fact,
		U *Expr[etaleChart],
		isObject Fact,
		P *Expr[etalePoint],
		point Fact,
	) {
		ringF := a.TermAs[RingOps[A]]("field_ring(«separableField»)")
		first := a.TermAs[Set[A]]("fst(U)")
		second := a.TermAs[Set[A]]("fst(snd(U))")
		overlap := a.TermAs[Set[A]]("snd(snd(U))")
		firstRing := a.TermAs[RingOps[A]]("restrict_ring(field_ring(«separableField»), fst(U))")
		secondRing := a.TermAs[RingOps[A]]("restrict_ring(field_ring(«separableField»), fst(snd(U)))")
		overlapRing := a.TermAs[RingOps[A]]("restrict_ring(field_ring(«separableField»), snd(snd(U)))")
		zero := a.TermAs[Set[A]]("{«separableField».zero}")
		firstIdeal := a.TermAs[Set[A]]("fst(P)")
		secondIdeal := a.TermAs[Set[A]]("snd(P)")
		points := a.TermAs[Set[etalePoint]]("etale_chart_points(«separableField», U)")
		pairs := a.TermAs[Set[etalePoint]](
			"set_cross({fst(U), {«separableField».zero}}, {fst(snd(U)), {«separableField».zero}})")
		rings := a.Conjuncts(
			GroupPremises(isObject, PlaceChartRings.Read(x).At(U)),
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
		closed := a.Conjuncts(
			a.Have(
				"P is a closed point of the chart rings of U",
				"(fst(P) = fst(U) ∨ "+
					"    maximal_ideal(restrict_ring(field_ring(«separableField»), fst(U)), fst(P))) ∧ "+
					"(snd(P) = fst(snd(U)) ∨ "+
					"    maximal_ideal(restrict_ring(field_ring(«separableField»), fst(snd(U))), snd(P))) ∧ "+
					"ideal_span(restrict_ring(field_ring(«separableField»), snd(snd(U))), fst(P)) = "+
					"ideal_span(restrict_ring(field_ring(«separableField»), snd(snd(U))), snd(P))",
				By(a.Unfolded(a.Unfolded(point, EtaleChartPointsDef), smooth_curve.CurveClosedPointDef))),
			"on the first chart ring P is the whole ring or a maximal ideal",
			"and on the second",
			"its two ideals span one ideal of the overlap ring")
		inIdeals := a.Have(
			"zero lies in both ideals of P",
			"«separableField».zero ∈ fst(P) ∧ «separableField».zero ∈ snd(P)",
			By(
				closed[0],
				closed[1],
				rings[1],
				rings[2],
				At(ring_ideal.MaximalIdealDef.Inst[A](), firstRing, firstIdeal),
				At(ring_ideal.MaximalIdealDef.Inst[A](), secondRing, secondIdeal),
				At(ring_ideal.IdealZero.Inst[A](), firstRing, firstIdeal),
				At(ring_ideal.IdealZero.Inst[A](), secondRing, secondIdeal),
				At(comm_ring.SubringZero.Inst[A](), ringF, first),
				At(comm_ring.SubringZero.Inst[A](), ringF, second)))
		overlapCommutative := a.Have(
			"the overlap ring is a commutative ring",
			"comm_ring_on(restrict_ring(field_ring(«separableField»), snd(snd(U))))",
			By(rings[3], comm_ring.SubringRingOn.Read(Read(field.RingOn, rings[0])).At(overlap)))
		zeroIdeal := a.Have(
			"zero is an ideal of it",
			"ring_ideal(restrict_ring(field_ring(«separableField»), snd(snd(U))), {«separableField».zero})",
			By(ring_ideal.ZeroIdeal.Read(overlapCommutative)))
		spanZero := a.Have(
			"so zero spans only zero there",
			"ideal_span(restrict_ring(field_ring(«separableField»), snd(snd(U))), {«separableField».zero}) ⊆ "+
				"{«separableField».zero}",
			By(
				zeroIdeal,
				At(ring_ideal.SpanLeast.Inst[A](), overlapRing, zero, zero),
				set_order.SubsetRefl.At(zero)))
		infinite := a.Have(
			"an object has infinitely many closed points",
			"infinite(etale_chart_points(«separableField», U))",
			By(GroupPremises(isObject, EtaleChartIsCurve.Read(x).At(U))))
		finitePairs := a.Have(
			"there are four pairs of the whole chart ring or zero on each chart",
			"finite(set_cross({fst(U), {«separableField».zero}}, {fst(snd(U)), {«separableField».zero}}))",
			By(
				finite_set.FiniteProduct.At(
					a.TermAs[Set[Set[A]]]("{fst(U), {«separableField».zero}}"),
					a.TermAs[Set[Set[A]]]("{fst(snd(U)), {«separableField».zero}}")),
				finite_set.FiniteInsert.At(first, a.TermAs[Set[Set[A]]]("{{«separableField».zero}}")),
				finite_set.FiniteInsert.At(second, a.TermAs[Set[Set[A]]]("{{«separableField».zero}}")),
				finite_set.FiniteSing.At(zero)))
		contrary := a.SupposeNot()
		zeroSide := a.Have(
			"suppose one ideal of P is zero",
			"fst(P) = {«separableField».zero} ∨ snd(P) = {«separableField».zero}",
			By(contrary))
		both := a.Have(
			"then so is the other, lying in its span in the overlap ring, the span of zero",
			"fst(P) = {«separableField».zero} ∧ snd(P) = {«separableField».zero}",
			zeroSide.SplitDisj(
				LeftHolds(
					"the first ideal is zero",
					Given(func(b *Argument, firstZero Fact) {
						spans := b.Simplified(closed[2], Fwd(firstZero))
						inside := b.Have(
							"the second ideal lies in its span, the span of zero",
							"snd(P) ⊆ {«separableField».zero}",
							By(
								spans,
								spanZero,
								At(ring_ideal.SpanContains.Inst[A](), overlapRing, secondIdeal),
								set_order.SubsetTrans.At(
									secondIdeal,
									b.TermAs[Set[A]]("ideal_span(restrict_ring(field_ring(«separableField»), snd(snd(U))), snd(P))"),
									zero)))
						b.Show(
							"and holds zero",
							BySets(firstZero, inside, inIdeals))
					})),
				RightHolds(
					"the second ideal is zero",
					Given(func(b *Argument, secondZero Fact) {
						spans := b.Simplified(closed[2], Fwd(secondZero))
						inside := b.Have(
							"the first ideal lies in its span, the span of zero",
							"fst(P) ⊆ {«separableField».zero}",
							By(
								spans,
								spanZero,
								At(ring_ideal.SpanContains.Inst[A](), overlapRing, firstIdeal),
								set_order.SubsetTrans.At(
									firstIdeal,
									b.TermAs[Set[A]]("ideal_span(restrict_ring(field_ring(«separableField»), snd(snd(U))), fst(P))"),
									zero)))
						b.Show(
							"and holds zero",
							BySets(secondZero, inside, inIdeals))
					}))))
		maximalAt := a.Have(
			"neither ideal of P is then a whole chart ring, which holds one, so both are maximal",
			"maximal_ideal(restrict_ring(field_ring(«separableField»), fst(U)), fst(P)) ∧ "+
				"maximal_ideal(restrict_ring(field_ring(«separableField»), fst(snd(U))), snd(P))",
			BySets(
				both,
				closed[0],
				closed[1],
				rings[1],
				rings[2],
				At(comm_ring.SubringOne.Inst[A](), ringF, first),
				At(comm_ring.SubringOne.Inst[A](), ringF, second),
				field.OneNotZeroOn.Read(rings[0])))
		maximal := a.Have(
			"so zero is a maximal ideal of both chart rings",
			"maximal_ideal(restrict_ring(field_ring(«separableField»), fst(U)), {«separableField».zero}) ∧ "+
				"maximal_ideal(restrict_ring(field_ring(«separableField»), fst(snd(U))), {«separableField».zero})",
			By(maximalAt, both))
		wholeOrZero := a.Have(
			"so it is their only maximal ideal, and every closed "+
				"point of U has the whole chart ring or zero on each chart",
			Statement{
				Binders:    "∀Q:prod(set(A), set(A)).",
				Hypotheses: []string{"Q ∈ etale_chart_points(«separableField», U)"},
				Conclusion: "(fst(Q) = fst(U) ∨ fst(Q) = {«separableField».zero}) ∧ " +
					"(snd(Q) = fst(snd(U)) ∨ snd(Q) = {«separableField».zero})",
			},
			Derive(func(b *Argument) {
				b.FixAs[etalePoint]("Q")
				isPoint := b.Assume()
				ideals := b.Have(
					"on each chart Q is the whole ring or a maximal ideal",
					"(fst(Q) = fst(U) ∨ "+
						"    maximal_ideal(restrict_ring(field_ring(«separableField»), fst(U)), fst(Q))) ∧ "+
						"(snd(Q) = fst(snd(U)) ∨ "+
						"    maximal_ideal(restrict_ring(field_ring(«separableField»), fst(snd(U))), snd(Q)))",
					By(b.Unfolded(b.Unfolded(isPoint, EtaleChartPointsDef), smooth_curve.CurveClosedPointDef)))
				b.Show(
					"and a maximal ideal is zero",
					By(
						Normalized,
						ideals,
						maximal,
						ring_ideal.ZeroMaximalIdealUnique.At(firstRing, b.TermAs[Set[A]]("fst(Q)")),
						ring_ideal.ZeroMaximalIdealUnique.At(secondRing, b.TermAs[Set[A]]("snd(Q)"))))
			}))
		bounded := a.Have(
			"so the closed points of U lie among those four pairs",
			"etale_chart_points(«separableField», U) ⊆ "+
				"set_cross({fst(U), {«separableField».zero}}, {fst(snd(U)), {«separableField».zero}})",
			Simp(Fwd(set_basic.SubsetDef)),
			Derive(func(b *Argument) {
				Q := b.FixAs[etalePoint]("x")
				isPoint := b.Assume()
				b.Show(
					"each of its ideals is one of two",
					By(
						wholeOrZero.At(Q),
						isPoint,
						set_product.InCrossProjections.At(
							b.TermAs[Set[Set[A]]]("{fst(U), {«separableField».zero}}"),
							b.TermAs[Set[Set[A]]]("{fst(snd(U)), {«separableField».zero}}"),
							Q),
						set_basic.InInsert.At(
							b.TermAs[Set[Set[A]]]("{{«separableField».zero}}"),
							first,
							b.TermAs[Set[A]]("fst(x)")),
						set_basic.InInsert.At(
							b.TermAs[Set[Set[A]]]("{{«separableField».zero}}"),
							second,
							b.TermAs[Set[A]]("snd(x)")),
						set_basic.InSing.At(b.TermAs[Set[A]]("fst(x)"), zero),
						set_basic.InSing.At(b.TermAs[Set[A]]("snd(x)"), zero)))
			}))
		a.Show(
			"but a set inside a finite one is finite",
			By(
				bounded,
				finitePairs,
				infinite,
				finite_set.FiniteSubset.At(points, pairs),
				finite_set.InfiniteDef.At(points)))
	}),
})}

// ChartIdealPoint — a nonzero maximal ideal of either chart ring of an object is the ideal on that chart of exactly one closed point of the object. The ideal is a nonzero prime, so it has the closed constants as residues (ChartPrimeResidues), and the object's rings are a biaffine datum holding the constants in both charts: on the first chart RationalIdealClosedPoint gives the point, and on the second it does so read from the other chart, the point then read back by exchanging its ideals. When the two chart rings are one ring, t is a unit of it, so outside m; the ideal m spans in the overlap ring is then proper, and the second ideal of the point, its meet with the second chart ring (ClosedPointSecondFromFirst), is a proper ideal above m, so m.
var ChartIdealPoint = chartIdealPointThm{family.Add(registry.ProofEntry{
	Name: "ChartIdealPoint",
	Key:  "prop_587593ae013f237e",
	Build: family.Theorem(Statement{
		Binders: "∀X:geometric_curve_on(A). ∀U:prod(set(A), prod(set(A), set(A))). ∀R m:set(A).",
		Hypotheses: []string{
			"U ∈ «etaleSite».objects",
			"R = fst(U) ∨ R = fst(snd(U))",
			"maximal_ideal(restrict_ring(field_ring(«separableField»), R), m)",
			"m ≠ {«separableField».zero}",
		},
		Conclusion: "∃P:prod(set(A), set(A)). " +
			"    P ∈ etale_chart_points(«separableField», U) ∧ " +
			"    (R = fst(U) ⇒ fst(P) = m) ∧ " +
			"    (R = fst(snd(U)) ⇒ snd(P) = m) ∧ " +
			"    (∀Q:prod(set(A), set(A)). " +
			"        Q ∈ etale_chart_points(«separableField», U) ∧ " +
			"        (R = fst(U) ⇒ fst(Q) = m) ∧ " +
			"        (R = fst(snd(U)) ⇒ snd(Q) = m) ⇒ " +
			"        Q = P)",
	}, func(
		a *Argument,
		curveFact Fact,
		U *Expr[etaleChart],
		R, m *Expr[Set[A]],
		object, which, maximal, nonzero Fact,
	) {
		curveX := smooth_curve.ReadGeometricCurve(a, curveFact)
		t := curveX.Coordinate
		F := a.TermAs[FieldOps[A]]("«separableField»")
		ring := a.TermAs[RingOps[A]]("field_ring(«separableField»)")
		constants := a.TermAs[Set[A]]("algebraic_elements(X.ambient, X.constants)")
		chart0 := a.TermAs[Set[A]]("«geometricChart0»")
		chart1 := a.TermAs[Set[A]]("«geometricChart1»")
		first := a.TermAs[Set[A]]("fst(U)")
		second := a.TermAs[Set[A]]("fst(snd(U))")
		overlap := a.TermAs[Set[A]]("snd(snd(U))")
		inverse := a.TermAs[A]("«separableField».inv(X.coordinate)")
		inv := a.TermAs[Fun[A, A]]("«separableField».inv")
		base := a.Conjuncts(
			GroupPremises(BaseChartsRegular.Read(curveFact)),
			"the closed constants are a subfield of the ambient field",
			"they are algebraically closed",
			"the base's first chart holds them",
			"so does its second chart",
			"the first chart is a Dedekind chart over them",
			"so is the second chart")
		rings := a.Conjuncts(
			GroupPremises(object, PlaceChartRings.Read(curveFact).At(U)),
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
		fieldF := rings[0]
		towers := a.Conjuncts(
			a.Unfolded(
				a.Have(
					"an object is a chart pair over the base",
					"etale_chart_pair(«separableField», X.coordinate, «geometricChart0», «geometricChart1», U)",
					By(object, EtaleCategoryObjectIff.At(F, t, chart0, chart1, U))),
				EtaleChartPairDef),
			"the overlap ring lies in the ambient field",
			"it is biaffine at t",
			"the first chart ring is a tower of standard étale extensions of the base's first chart",
			"the second chart ring is one of the base's second chart")
		biaffine := towers[1]
		swapped := a.Have(
			"read from the second chart, it is biaffine at the inverse of t",
			"biaffine(restrict_ring(field_ring(«separableField»), snd(snd(U))), "+
				"    fst(snd(U)), "+
				"    fst(U), "+
				"    «separableField».inv(X.coordinate), "+
				"    X.coordinate)",
			By(
				biaffine,
				lattice_pair.BiaffineSwap.At(
					a.TermAs[RingOps[A]]("restrict_ring(field_ring(«separableField»), snd(snd(U)))"),
					first,
					second,
					t,
					inverse)))
		overlapRing := a.Conjuncts(
			a.Unfolded(biaffine, lattice_pair.BiaffineDef),
			"the overlap ring is a commutative ring",
			"the first chart ring is a subring of it",
			"and so is the second",
			"t lies in the first chart ring",
			"its inverse in the second",
			"the two are inverse to one another",
			"the overlap ring is the first chart ring with t inverted",
			"the overlap ring is the second chart ring with the inverse of t inverted")
		constantsIn := a.Have(
			"both chart rings hold the closed constants",
			"algebraic_elements(X.ambient, X.constants) ⊆ fst(U) ∧ "+
				"algebraic_elements(X.ambient, X.constants) ⊆ fst(snd(U))",
			BySets(base[2], base[3], rings[4], rings[5]))
		constantsField := a.Have(
			"the closed constants are a field under the operations of the overlap ring",
			"ring_subfield(restrict_ring(field_ring(«separableField»), snd(snd(U))), "+
				"    «separableField».inv, "+
				"    algebraic_elements(X.ambient, X.constants))",
			By(base[0], field.SubfieldRingSubfield.Read(fieldF).At(constants, overlap)))
		commR := a.Have(
			"R, a chart ring of U, is a commutative ring in which m is a prime ideal",
			"comm_ring_on(restrict_ring(field_ring(«separableField»), R)) ∧ "+
				"prime_ideal(restrict_ring(field_ring(«separableField»), R), m)",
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
					By(commutative, maximal, ring_ideal.MaximalIsPrime.Read(commutative).At(m)))
			}))
		commParts := a.Conjuncts(
			commR,
			"R is a commutative ring",
			"m is a prime ideal of it")
		a.Cases(a.Term("R = fst(U)"))
		a.When(
			"m is an ideal of the first chart ring",
			func(b *Argument, onFirst Fact) {
				rational := b.Have(
					"a nonzero prime of the first chart ring has the closed constants as residues",
					"rational_ideal(field_ring(«separableField»), "+
						"    algebraic_elements(X.ambient, X.constants), "+
						"    fst(U), "+
						"    m)",
					By(
						onFirst,
						commParts[1],
						nonzero,
						GroupPremises(object, ChartPrimeResidues.Read(curveFact).At(U, m))))
				over := b.Conjuncts(
					GroupPremises(
						biaffine,
						constantsField,
						constantsIn,
						rational,
						At(
							smooth_curve.RationalIdealClosedPoint,
							ring,
							first,
							second,
							overlap,
							t,
							inverse,
							constants,
							inv,
							m)),
					"exactly one closed point of U has first ideal m",
					"off t the ideal m spans in the overlap ring is proper")
				P, unique := b.UnpackAs[Prod[Set[A], Set[A]]](over[0], "P")
				point := b.Conjuncts(
					b.Have(
						"P is a closed point of U with first ideal m",
						"curve_closed_point(field_ring(«separableField»), fst(U), fst(snd(U)), snd(snd(U)), P) ∧ "+
							"fst(P) = m",
						By(unique.At(P))),
					"P is a closed point of U",
					"its first ideal is m")
				secondToo := b.Have(
					"when R is the second chart ring too, the second ideal of P is m",
					"R = fst(snd(U)) ⇒ snd(P) = m",
					Derive(func(c *Argument) {
						alsoSecond := c.Assume()
						chartR := c.TermAs[RingOps[A]]("restrict_ring(field_ring(«separableField»), R)")
						overlapR := c.TermAs[RingOps[A]]("restrict_ring(field_ring(«separableField»), snd(snd(U)))")
						unit := c.Have(
							"t is a unit of R, its inverse lying in the second chart ring, which is R",
							"ring_unit(restrict_ring(field_ring(«separableField»), R), X.coordinate)",
							By(onFirst, alsoSecond, rings[8], rings[9], rings[10], ring_ideal.RingUnitDef.At(chartR, t)))
						outside := c.Have(
							"so t lies outside the proper ideal m",
							"X.coordinate ∉ m",
							By(
								maximal,
								unit,
								ring_ideal.MaximalIdealIdeal,
								ring_ideal.MaximalIdealProper,
								ring_ideal.UnitNotInProperIdeal.Read(commParts[0]).At(m, t)))
						meet := c.Have(
							"the second ideal of P is the meet of the second chart ring "+
								"with the ideal m spans in the overlap ring, which is proper",
							"snd(P) = "+
								"fst(snd(U)) ∩ ideal_span(restrict_ring(field_ring(«separableField»), snd(snd(U))), m) ∧ "+
								"«separableField».one ∉ ideal_span(restrict_ring(field_ring(«separableField»), snd(snd(U))), m)",
							By(
								outside,
								over[1],
								overlapRing[0],
								overlapRing[1],
								overlapRing[2],
								point[0],
								point[1],
								maximal,
								onFirst,
								rings[1],
								ring_ideal.MaximalIdealProper,
								comm_ring.SubringOne,
								At(smooth_curve.ClosedPointSecondFromFirst, ring, first, second, overlap, P)))
						meetParts := c.Conjuncts(
							meet,
							"the second ideal of P is that meet",
							"the span is proper")
						secondProper := c.Have(
							"so the second ideal of P is proper, the second chart ring holding one",
							"snd(P) ≠ fst(snd(U))",
							BySets(meet, rings[2], comm_ring.SubringOne))
						secondMaximal := c.Have(
							"hence maximal in the second chart ring",
							"maximal_ideal(restrict_ring(field_ring(«separableField»), fst(snd(U))), snd(P))",
							By(secondProper, point[0], smooth_curve.CurveClosedPointDef))
						holds := c.Have(
							"m lies in the second ideal of P, lying in R, the second chart ring, and in its own span",
							"m ⊆ snd(P)",
							BySets(
								alsoSecond,
								meetParts[0],
								maximal,
								ring_ideal.MaximalIdealIdeal.At(chartR, m),
								ring_ideal.IdealSubset.At(chartR, m),
								ring_ideal.SpanContains.At(overlapR, m)))
						c.Show(
							"a proper ideal of the second chart ring above the maximal ideal m is m",
							BySets(
								alsoSecond,
								meetParts[0],
								meetParts[1],
								maximal,
								secondMaximal,
								holds,
								ring_ideal.MaximalIdealIdeal,
								ring_ideal.MaximalIdealMaximal.At(
									c.TermAs[RingOps[A]]("restrict_ring(field_ring(«separableField»), fst(snd(U)))"),
									m,
									c.TermAs[Set[A]]("snd(P)"))))
					}))
				b.Take(P)
				b.Show(
					"P is a closed point of U over m, and the only one",
					BySets(onFirst, unique, secondToo, EtaleChartPointsDef))
			})
		a.Otherwise(
			"R is the second chart ring and not the first",
			func(b *Argument, notFirst Fact) {
				rational := b.Have(
					"a nonzero prime of the second chart ring has the closed constants as residues",
					"rational_ideal(field_ring(«separableField»), "+
						"    algebraic_elements(X.ambient, X.constants), "+
						"    fst(snd(U)), "+
						"    m)",
					By(
						which,
						notFirst,
						commParts[1],
						nonzero,
						GroupPremises(object, ChartPrimeResidues.Read(curveFact).At(U, m))))
				over := b.Conjuncts(
					GroupPremises(
						swapped,
						constantsField,
						constantsIn,
						rational,
						At(
							smooth_curve.RationalIdealClosedPoint,
							ring,
							second,
							first,
							overlap,
							inverse,
							t,
							constants,
							inv,
							m)),
					"exactly one closed point read from the second chart has first ideal m",
					"off the inverse of t the ideal m spans in the overlap ring is proper")
				Q, unique := b.UnpackAs[Prod[Set[A], Set[A]]](over[0], "Q")
				point := b.Conjuncts(
					b.Have(
						"Q is a closed point read from the second chart with first ideal m",
						"curve_closed_point(field_ring(«separableField»), fst(snd(U)), fst(U), snd(snd(U)), Q) ∧ "+
							"fst(Q) = m",
						By(unique.At(Q))),
					"Q is a closed point read from the second chart",
					"its first ideal is m")
				exchanged := b.TermAs[Prod[Set[A], Set[A]]]("(snd(Q), fst(Q))")
				closedPair := b.Have(
					"exchanging the ideals of Q reads it as a closed point of U",
					"curve_closed_point(field_ring(«separableField»), "+
						"    fst(U), "+
						"    fst(snd(U)), "+
						"    snd(snd(U)), "+
						"    (snd(Q), fst(Q)))",
					By(point[0], smooth_curve.ClosedPointSwap.At(ring, second, first, overlap, Q)))
				only := b.Have(
					"a closed point of U with second ideal m, read with its ideals exchanged, is Q",
					Statement{
						Binders: "∀P:prod(set(A), set(A)).",
						Hypotheses: []string{
							"curve_closed_point(field_ring(«separableField»), fst(U), fst(snd(U)), snd(snd(U)), P)",
							"snd(P) = m",
						},
						Conclusion: "P = (snd(Q), fst(Q))",
					},
					Derive(func(c *Argument) {
						P := c.FixAs[Prod[Set[A], Set[A]]]("P")
						over := c.Assume()
						c.Show(
							"so P is Q with its ideals exchanged back",
							By(
								unique,
								over,
								smooth_curve.ClosedPointSwap.At(ring, first, second, overlap, P),
								pairs.Fst,
								pairs.Snd,
								pairs.PairEta.At(P)))
					}))
				b.Take(exchanged)
				b.Show(
					"it is a closed point of U whose second ideal is m, and the only one",
					BySets(which, notFirst, closedPair, point[1], only, EtaleChartPointsDef, pairs.Fst, pairs.Snd))
			})
	}),
})}
