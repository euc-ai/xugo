// place_chart_rings.go — the rings of an object of the étale site of the
// geometric curve inside the ambient field: three subrings that hold the
// base's charts, glued at the base's parameter, with a subfield of the
// ambient field as their fractions.

package curve_etale_objects

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/separable_closure"
	"github.com/euc-ai/xugo/library/proofs/scheme/geometric_curve"
	"github.com/euc-ai/xugo/library/proofs/scheme/lattice_pair"
	"github.com/euc-ai/xugo/library/proofs/scheme/smooth_curve"
	"github.com/euc-ai/xugo/library/registry"
)

// SeparableFieldOn — the ambient field of the étale site, the separable closure of the geometric function field in M, is a field, on a subfield of M: the separable closure of a subfield of an algebraically closed field is a subfield.
var SeparableFieldOn = separableFieldOnThm{family.Add(registry.ProofEntry{
	Name: "SeparableFieldOn",
	Key:  "prop_a58d6da46682ff0a",
	Build: family.Theorem(
		"∀X:geometric_curve_on(A). "+
			"    field_on(«separableField») ∧ "+
			"    subfield(X.ambient, separable_closure(X.ambient, «geometricField»))",
		func(
			a *Argument,
			x Fact,
		) {
			curveX := smooth_curve.ReadGeometricCurve(a, x)
			M := curveX.Ambient
			closure := a.Have(
				"the separable closure of the geometric function field is a subfield of M",
				"subfield(X.ambient, separable_closure(X.ambient, «geometricField»))",
				By(
					curveX.Closed,
					geometric_curve.GeometricCurveNormal.Read(x),
					separable_closure.SeparableClosureSubfield.Read(M).At(a.TermAs[Set[A]]("«geometricField»"))))
			a.Show(
				"a subfield with the field's operations is a field",
				By(
					closure,
					field.SubfieldFieldOn.Read(M).At(
						a.TermAs[Set[A]]("separable_closure(X.ambient, «geometricField»)"))))
		}),
})}

// PlaceChartRings — the three rings of an object of the étale site are subrings of the ambient field; the chart rings hold the base's charts and lie in the overlap ring, which is each of them with the base's parameter or its inverse inverted; and the function field of the object is a subfield of the ambient field that holds the overlap ring. An object is a chart pair over the base, whose rings EtaleChartPairRings gives; the biaffine datum places the parameter and its inverse; and the function field, the fractions of the overlap ring, is a subfield by ChartFieldSubfield.
var PlaceChartRings = placeChartRingsThm{family.Add(registry.ProofEntry{
	Name: "PlaceChartRings",
	Key:  "prop_74bab2c5a800e925",
	Build: family.Theorem(Statement{
		Binders: "∀X:geometric_curve_on(A). ∀U:prod(set(A), prod(set(A), set(A))).",
		Hypotheses: []string{
			"U ∈ «etaleSite».objects",
		},
		Conclusion: "field_on(«separableField») ∧ " +
			"subring(field_ring(«separableField»), fst(U)) ∧ " +
			"subring(field_ring(«separableField»), fst(snd(U))) ∧ " +
			"subring(field_ring(«separableField»), snd(snd(U))) ∧ " +
			"«geometricChart0» ⊆ fst(U) ∧ " +
			"«geometricChart1» ⊆ fst(snd(U)) ∧ " +
			"fst(U) ⊆ snd(snd(U)) ∧ " +
			"fst(snd(U)) ⊆ snd(snd(U)) ∧ " +
			"X.coordinate ∈ fst(U) ∧ " +
			"X.ambient.inv(X.coordinate) ∈ fst(snd(U)) ∧ " +
			"X.coordinate * X.ambient.inv(X.coordinate) = X.ambient.one ∧ " +
			"snd(snd(U)) = ring_away(field_ring(«separableField»), fst(U), X.coordinate) ∧ " +
			"snd(snd(U)) = " +
			"ring_away(field_ring(«separableField»), fst(snd(U)), X.ambient.inv(X.coordinate)) ∧ " +
			"subfield(«separableField», etale_chart_field(«separableField», U)) ∧ " +
			"snd(snd(U)) ⊆ etale_chart_field(«separableField», U)",
	}, func(
		a *Argument,
		curveFact Fact,
		U *Expr[etaleChart],
		isObject Fact,
	) {
		curveX := smooth_curve.ReadGeometricCurve(a, curveFact)
		t := curveX.Coordinate
		F := a.TermAs[FieldOps[A]]("«separableField»")
		chart0 := a.TermAs[Set[A]]("«geometricChart0»")
		chart1 := a.TermAs[Set[A]]("«geometricChart1»")
		siteField := a.Have(
			"the ambient field is a field",
			"field_on(«separableField»)",
			By(SeparableFieldOn.Read(curveFact)))
		pair := a.Have(
			"an object is a chart pair over the base",
			"etale_chart_pair(«separableField», X.coordinate, «geometricChart0», «geometricChart1», U)",
			By(isObject, EtaleCategoryObjectIff.At(F, t, chart0, chart1, U)))
		units := a.Have(
			"the chart pair is glued at the base's parameter, which lies "+
				"in the first chart ring and has its inverse in the second",
			"X.coordinate ∈ fst(U) ∧ "+
				"X.ambient.inv(X.coordinate) ∈ fst(snd(U)) ∧ "+
				"X.coordinate * X.ambient.inv(X.coordinate) = X.ambient.one",
			By(
				pair,
				EtaleChartPairDef.At(F, t, chart0, chart1, U),
				lattice_pair.BiaffineDef.At(
					a.TermAs[RingOps[A]]("restrict_ring(field_ring(«separableField»), snd(snd(U)))"),
					a.TermAs[Set[A]]("fst(U)"),
					a.TermAs[Set[A]]("fst(snd(U))"),
					t,
					a.TermAs[A]("«separableField».inv(X.coordinate)"))))
		fieldOfU := a.Have(
			"its function field, the fractions of its overlap ring, is a subfield of the ambient field",
			"subfield(«separableField», etale_chart_field(«separableField», U))",
			By(
				pair,
				EtaleChartPairRings.Read(siteField).At(t, chart0, chart1, U),
				ChartFieldSubfield.Read(siteField).At(U)))
		a.Show(
			"the rings of the chart pair, read at the curve",
			By(siteField, pair, EtaleChartPairRings.Read(siteField).At(t, chart0, chart1, U), units, fieldOfU))
	}),
})}
