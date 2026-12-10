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
			line := geometric_curve.ReadGeometricOverLine(a, curveFact)
			M, geometric := line.Curve.Ambient, line.Geometric
			ambient := a.TermAs[FieldOps[A]]("X.ambient")
			closure := a.TermAs[Set[A]]("separable_closure(X.ambient, «geometricField»)")
			inClosure := a.Have(
				"the geometric function field lies in its separable closure",
				"«geometricField» ⊆ separable_closure(X.ambient, «geometricField»)",
				By(
					M,
					line.Curve.Closed,
					line.Subfield,
					separable_closure.SeparableClosureUnion.Read(M).At(geometric)))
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
					line.Subfield,
					line.OverlapIn,
					line.Biaffine,
					inClosure,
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
					line.Field,
					line.OverLine,
					At(
						algebraic_curve.FractionFieldBothCharts,
						line.FunctionField,
						line.ClosedConstants,
						line.Chart0,
						line.Chart1,
						line.Overlap,
						line.Coordinate),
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

// EtaleBase is the geometric curve X read as the base of its étale site:
// the site's ambient field, the separable closure of the geometric function
// field inside X.ambient, the geometric charts glued at the coordinate, and
// the facts the laws stated over a general base ask of them, each read off
// a member that states it.
type EtaleBase struct {
	// Curve: X read off its structure fact.
	Curve smooth_curve.GeometricCurve
	// Separable: the site's ambient field, the separable closure of the
	// geometric function field with X.ambient's operations; Ring: its ring.
	Separable *Expr[FieldOps[A]]
	Ring      *Expr[RingOps[A]]
	// Closure: the separable closure, the carrier of Separable. Geometric:
	// the geometric function field, the composite of X.functions with the
	// closed constants, which ClosedConstants names.
	Closure, Geometric, ClosedConstants *Expr[Set[A]]
	// Chart0, Chart1, Overlap: the two geometric charts and their overlap,
	// the charts of X over the closed constants; Coordinate: the coordinate
	// t, at which they are glued.
	Chart0, Chart1, Overlap *Expr[Set[A]]
	Coordinate              *Expr[A]
	// Field: Separable is a field, the fact the laws stated over a general
	// base are read at. ClosureSubfield: the separable closure is a subfield
	// of X.ambient. The two conjuncts of SeparableFieldOn, resident from the
	// reading on.
	Field, ClosureSubfield Fact
	// Biaffine: the overlap lies in the separable closure, the charts are
	// biaffine there at t, and the function field of the base there is the
	// geometric function field (GeometricBaseBiaffine). Category: the étale
	// site is a category (EtaleSiteCategory). Each is a reading at the
	// structure fact, installed by the first premise group that lists it.
	Biaffine, Category Fact
}

// ReadEtaleBase reads the base of the étale site of the curve, bound as X,
// off its structure fact: the terms of the base, and SeparableFieldOn split
// into its two conjuncts.
func ReadEtaleBase(a *Argument, x Fact) EtaleBase {
	curveX := smooth_curve.ReadGeometricCurve(a, x)
	separable := a.Conjuncts(
		Read(SeparableFieldOn, x),
		"the separable closure of the geometric function field is a field",
		"a subfield of X.ambient")
	return EtaleBase{
		Curve: curveX,
		Separable: a.TermAs[FieldOps[A]](
			"restrict_field(X.ambient, " +
				"    separable_closure(X.ambient, " +
				"        constant_composite(X.ambient, X.functions, algebraic_elements(X.ambient, X.constants))))"),
		Ring: a.TermAs[RingOps[A]](
			"field_ring(restrict_field(X.ambient, " +
				"        separable_closure(X.ambient, " +
				"            constant_composite(X.ambient, " +
				"                X.functions, " +
				"                algebraic_elements(X.ambient, X.constants)))))"),
		Closure: a.TermAs[Set[A]](
			"separable_closure(X.ambient, " +
				"    constant_composite(X.ambient, X.functions, algebraic_elements(X.ambient, X.constants)))"),
		Geometric: a.TermAs[Set[A]](
			"constant_composite(X.ambient, X.functions, algebraic_elements(X.ambient, X.constants))"),
		ClosedConstants: a.TermAs[Set[A]]("algebraic_elements(X.ambient, X.constants)"),
		Chart0: a.TermAs[Set[A]](
			"constant_chart(field_ring(X.ambient), algebraic_elements(X.ambient, X.constants), X.chart0)"),
		Chart1: a.TermAs[Set[A]](
			"constant_chart(field_ring(X.ambient), algebraic_elements(X.ambient, X.constants), X.chart1)"),
		Overlap: a.TermAs[Set[A]](
			"constant_chart(field_ring(X.ambient), algebraic_elements(X.ambient, X.constants), X.overlap)"),
		Coordinate:      curveX.Coordinate,
		Field:           separable[0],
		ClosureSubfield: separable[1],
		Biaffine:        Read(GeometricBaseBiaffine, x),
		Category:        Read(EtaleSiteCategory, x),
	}
}
