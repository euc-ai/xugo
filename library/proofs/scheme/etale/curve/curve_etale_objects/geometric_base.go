// geometric_base.go — the geometric curve as a base of the étale site:
// its charts lie in the separable field as a biaffine base, whose
// function field there is the geometric function field.

package curve_etale_objects

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/separable_closure"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/scheme/algebraic_curve"
	"github.com/euc-ai/xugo/library/proofs/scheme/geometric_curve"
	"github.com/euc-ai/xugo/library/proofs/scheme/smooth_curve"
	"github.com/euc-ai/xugo/library/registry"
)

// GeometricBaseBiaffine — The geometric curve's charts lie in the separable field as a biaffine base, and the function field of that base there is the geometric function field.
var GeometricBaseBiaffine = geometricBaseBiaffineThm{family.Add(registry.ProofEntry{
	Name: "GeometricBaseBiaffine",
	Key:  "prop_a4bab4a88a062c93",
	Build: family.Theorem(
		"∀X:geometric_curve_on(A). "+
			"    «geometricOverlap» ⊆ «separableField».carrier ∧ "+
			"    biaffine(restrict_ring(field_ring(«separableField»), «geometricOverlap»), "+
			"        «geometricChart0», "+
			"        «geometricChart1», "+
			"        X.coordinate, "+
			"        «separableField».inv(X.coordinate)) ∧ "+
			"    etale_chart_field(«separableField», «geometricBase») = «geometricField»",
		func(a *Argument, curveFact Fact) {
			curveX := smooth_curve.ReadGeometricCurve(a, curveFact)
			M, K, k, A0, A1, A01, t :=
				curveX.Ambient,
				curveX.Functions,
				curveX.Constants,
				curveX.Chart0,
				curveX.Chart1,
				curveX.Overlap,
				curveX.Coordinate
			ambient := a.TermAs[FieldOps[A]]("X.ambient")
			geometric := a.TermAs[Set[A]]("«geometricField»")
			closure := a.TermAs[Set[A]]("separable_closure(X.ambient, «geometricField»)")
			normal := geometric_curve.GeometricCurveNormal.Read(curveFact)
			inClosure := a.Have(
				"the geometric function field lies in its separable closure",
				"«geometricField» ⊆ separable_closure(X.ambient, «geometricField»)",
				By(M, curveX.Closed, normal, separable_closure.SeparableClosureUnion.Read(M).At(geometric)))
			charts := a.Have(
				"the geometric charts are biaffine in the geometric function field, "+
					"which is a subfield of the separable field, so they are biaffine there",
				"«geometricOverlap» ⊆ «separableField».carrier ∧ "+
					"biaffine(restrict_ring(field_ring(«separableField»), «geometricOverlap»), "+
					"    «geometricChart0», "+
					"    «geometricChart1», "+
					"    X.coordinate, "+
					"    «separableField».inv(X.coordinate)) ∧ "+
					"subfield(«separableField», «geometricField»)",
				BySets(
					M,
					curveX.Subfield,
					curveX.Smooth,
					geometric_curve.GeometricCurveOverLine.Read(M).At(K, k, A0, A1, A01, t),
					inClosure,
					normal,
					field.SubfieldRestrict.At(ambient, closure, geometric),
					field.RestrictFieldRecords,
					module_record.RestrictRingTwice))
			fractions := a.Have(
				"every geometric function is a fraction of the overlap ring of the base",
				"fraction_field_carrier(restrict_ring(field_ring(«separableField»), «geometricField»), "+
					"    snd(snd(«geometricBase»)))",
				Simp(Fwd(pairs.Snd)),
				By(
					M,
					normal,
					field.SubfieldFieldOn.Read(M).At(geometric),
					At(
						algebraic_curve.FractionFieldBothCharts,
						a.TermAs[FieldOps[A]]("«geometricFunctionField»"),
						a.TermAs[Set[A]]("algebraic_elements(X.ambient, X.constants)"),
						a.TermAs[Set[A]]("«geometricChart0»"),
						a.TermAs[Set[A]]("«geometricChart1»"),
						a.TermAs[Set[A]]("«geometricOverlap»"),
						t),
					field.RestrictFieldRecords,
					field.RestrictFieldRing))
			a.Show(
				"the charts as a base, and the function field the fractions of its overlap ring",
				By(
					charts,
					fractions,
					SeparableFieldOn.Read(curveFact),
					At(
						ChartFieldIsFractionField,
						a.TermAs[FieldOps[A]]("«separableField»"),
						geometric,
						a.TermAs[etaleChart]("«geometricBase»"))))
		}),
})}
