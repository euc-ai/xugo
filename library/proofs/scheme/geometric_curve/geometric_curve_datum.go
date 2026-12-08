// geometric_curve_datum.go — the geometric curve of X read in its own
// function field: the facts of GeometricCurveOverLine and
// GeometricPointsRegular the chapter's proofs read, gathered once.

package geometric_curve

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/scheme/curve_constant_extension"
	"github.com/euc-ai/xugo/library/proofs/scheme/smooth_curve"
	"github.com/euc-ai/xugo/prover/proof"
)

// geometricCurve is the geometric curve of X read in its own function field
// «geometricFunctionField», X's ambient field restricted to the geometric
// field, as GeometricCurveOverLine presents it.
type geometricCurve struct {
	// subfield: the geometric field is a subfield of the ambient field.
	subfield Fact
	// field: the geometric function field is a field, the fact the laws of a
	// curve over the line are read at.
	field Fact
	// ring: its ring is the geometric ring, field_ring(«geometricFunctionField»)
	// = «geometricRing», the form in which a law read at field takes it.
	ring Fact
	// line: over it the geometric charts present a curve over the line of the
	// closed constants, with the coordinate of X.
	line Fact
	// overlapInField: the geometric overlap lies in the geometric field.
	overlapInField Fact
	// biaffine: the geometric overlap is biaffine over the two charts, with
	// coordinates t and its inverse.
	biaffine Fact
	// operations: the carrier of the geometric function field is the geometric
	// field, its zero, one, product and inverse are the ambient field's, and so
	// are the geometric ring's zero and one.
	operations Fact
	// The closed constants, the two geometric charts and their overlap.
	constants, chart0, chart1, overlap *Expr[Set[A]]
	// inGeometricRing rewrites a statement about the function field to one
	// about the geometric ring and the ambient field's operations.
	inGeometricRing []proof.SimpRule
	// x is the curve's structure fact, at which the chapter's laws are read.
	x Fact
}

// readGeometricCurve reads the geometric curve of X in its function field,
// GeometricCurveOverLine read at X's components.
func readGeometricCurve(a *Argument, x Fact) geometricCurve {
	c := smooth_curve.ReadGeometricCurve(a, x)
	geo := a.Conjuncts(
		GroupPremises(
			c.Subfield,
			c.Smooth,
			GeometricCurveOverLine.Read(c.Ambient).At(
				c.Functions, c.Constants, c.Chart0, c.Chart1, c.Overlap, c.Coordinate)),
		"the geometric field is a subfield of the ambient field",
		"the geometric function field is a field",
		"over it the geometric curve lies over its line",
		"the overlap lies in the geometric field",
		"the overlap is biaffine")
	ringG := a.Have(
		"its ring is the geometric ring",
		"field_ring(«geometricFunctionField») = «geometricRing»",
		By(field.RestrictFieldRing.At(
			a.TermAs[FieldOps[A]]("X.ambient"), a.TermAs[Set[A]]("«geometricField»"))))
	operations := a.Have(
		"its operations are the ambient field's",
		"«geometricFunctionField».carrier = «geometricField» ∧ "+
			"«geometricFunctionField».zero = X.ambient.zero ∧ "+
			"«geometricFunctionField».one = X.ambient.one ∧ "+
			"«geometricFunctionField».mul = X.ambient.mul ∧ "+
			"«geometricFunctionField».inv = X.ambient.inv ∧ "+
			"«geometricRing».zero = X.ambient.zero ∧ "+
			"«geometricRing».one = X.ambient.one",
		Simp(Fwd(field.RestrictFieldDef), Fwd(field.FieldRingDef), Fwd(module_record.RestrictRingDef)),
		Basic())
	ops := a.Conjuncts(
		operations,
		"its carrier is the geometric field",
		"its zero is the ambient field's",
		"its one is the ambient field's",
		"its product is the ambient field's",
		"its inverse is the ambient field's",
		"the geometric ring's zero is the ambient field's",
		"the geometric ring's one is the ambient field's")
	carrierG, zeroG, mulG, invG := ops[0], ops[1], ops[3], ops[4]
	return geometricCurve{
		subfield:        geo[0],
		field:           geo[1],
		ring:            ringG,
		line:            geo[2],
		overlapInField:  geo[3],
		biaffine:        geo[4],
		operations:      operations,
		inGeometricRing: []proof.SimpRule{Fwd(ringG), Fwd(carrierG), Fwd(zeroG), Fwd(mulG), Fwd(invG)},
		constants:       a.TermAs[Set[A]]("algebraic_elements(X.ambient, X.constants)"),
		chart0:          a.TermAs[Set[A]]("«geometricChart0»"),
		chart1:          a.TermAs[Set[A]]("«geometricChart1»"),
		overlap:         a.TermAs[Set[A]]("«geometricOverlap»"),
		x:               x,
	}
}

// geometricPoints is GeometricPointsRegular read on the geometric curve.
type geometricPoints struct {
	// invertible0, invertible1: a nonzero ideal of chart zero, of chart one,
	// is invertible.
	invertible0, invertible1 Fact
	// regular: the closed points are the regular points,
	// ∀P. «geometricClosedPoint»(P) ⇔ biaffine_regular_point(…, P); its
	// instance at a closed point P, listed with P's closedness, makes P regular.
	regular Fact
	// infinite: there are infinitely many closed points.
	infinite Fact
}

// regularPoints reads GeometricPointsRegular on the curve.
func (c geometricCurve) regularPoints(a *Argument) geometricPoints {
	parts := a.Conjuncts(
		GeometricPointsRegular.Read(c.x),
		"nonzero ideals are invertible in chart zero",
		"nonzero ideals are invertible in chart one",
		"the geometric closed points are the regular points",
		"there are infinitely many geometric closed points")
	return geometricPoints{
		invertible0: parts[0],
		invertible1: parts[1],
		regular:     parts[2],
		infinite:    parts[3],
	}
}

// levelCurve is the level r of X as a geometric curve, X over the constants of
// card(k)^r elements (curve_constant_extension.GeometricCurveConstantExtension),
// at which the chapter's laws read the level; r is bound as r and positive.
func levelCurve(a *Argument, x Fact, positive Fact) Fact {
	return a.Have(
		"the level r is a geometric curve",
		"geometric_curve_on(mk_curve(X.ambient, "+
			"        «levelField»(r), "+
			"        «levelConstants»(r), "+
			"        «levelChart0»(r), "+
			"        «levelChart1»(r), "+
			"        «levelOverlap»(r), "+
			"        X.coordinate))",
		By(
			positive,
			At(Read(curve_constant_extension.GeometricCurveConstantExtension, x), a.TermAs[Nat]("r"))))
}
