// Normality and genus after extending the constants to their algebraic closure.

package geometric_curve

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_element"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/constant_composite"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/integral_element"
	"github.com/euc-ai/xugo/library/proofs/scheme/algebraic_curve"
	"github.com/euc-ai/xugo/library/proofs/scheme/curve_constant_extension"
	"github.com/euc-ai/xugo/library/proofs/scheme/smooth_curve"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/registry"
)

// GeometricCurveOverLine — the geometric charts, with the coordinate t of X,
// present the geometric function field as a curve over the line over the
// closed constants: the composite is a field under M's operations, and its
// overlap lies in it and is biaffine over M's ring restricted to it. The charts of a
// curve over the line, spanned over an algebraic extension of the constants,
// are those of a curve over the line again.
var GeometricCurveOverLine = geometricCurveOverLineThm{family.Add(registry.ProofEntry{
	Name: "GeometricCurveOverLine",
	Key:  "prop_d2c0deafd71dfdb9",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). ∀K k A₀ A₁ A₀₁:set(A). ∀t:A.",
		Hypotheses: []string{
			"subfield(M, K)",
			"smooth_finite_curve(restrict_field(M, K), k, t, A₀, A₁, A₀₁)",
		},
		Abbrev: Abbrev{
			// The geometric curve: its function field, as a set and as a field, and its charts.
			{Name: "field", Text: "constant_composite(M, K, algebraic_elements(M, k))"},
			{Name: "functionField", Text: "restrict_field(M, «field»)"},
			{Name: "chart0", Text: "constant_chart(field_ring(M), algebraic_elements(M, k), A₀)"},
			{Name: "chart1", Text: "constant_chart(field_ring(M), algebraic_elements(M, k), A₁)"},
			{Name: "overlap", Text: "constant_chart(field_ring(M), algebraic_elements(M, k), A₀₁)"},
		},
		Conclusion: "subfield(M, «field») ∧ " +
			"field_on(«functionField») ∧ " +
			"curve_over_line(«functionField», algebraic_elements(M, k), t, «chart0», «chart1», «overlap») ∧ " +
			"«overlap» ⊆ «field» ∧ " +
			"biaffine(restrict_ring(restrict_ring(field_ring(M), «field»), «overlap»), " +
			"    «chart0», " +
			"    «chart1», " +
			"    t, " +
			"    «functionField».inv(t))",
	}, func(
		a *Argument,
		M field.FieldFact[on.M],
		K, k, A0, A1, A01 *Expr[Set[A]],
		t *Expr[A],
		fieldK, smooth Fact,
	) {
		closure := a.TermAs[Set[A]]("algebraic_elements(M, k)")
		geometricField := a.TermAs[Set[A]]("«field»")
		regular := a.Have(
			"the base curve is a curve over the line with a regular function field",
			"regular_function_field(M, k, K) ∧ "+
				"subfield(M, k) ∧ "+
				"curve_over_line(restrict_field(M, K), k, t, A₀, A₁, A₀₁)",
			By(
				fieldK,
				smooth,
				curve_constant_extension.SmoothCurveRegular.Read(M).At(K, k, A0, A1, A01, t),
				curve_constant_extension.CurveChartsInField.Read(M).At(K, k, A0, A1, A01, t),
				smooth_curve.SmoothFiniteFieldCurveDef.At(
					a.TermAs[FieldOps[A]]("restrict_field(M, K)"), k, A0, A1, A01, t)))
		constants := a.Have(
			"the closed constants form a subfield containing k",
			"subfield(M, algebraic_elements(M, k)) ∧ k ⊆ algebraic_elements(M, k)",
			By(regular, algebraic_element.AlgebraicElementsSubfield.Read(M).At(k)))
		fieldGeometric := a.Have(
			"the geometric function field is their composite with K, a field under the operations of M",
			"subfield(M, «field») ∧ field_on(«functionField»)",
			By(
				fieldK,
				constants,
				constant_composite.ConstantCompositeSubfield.Read(M).At(K, closure),
				field.SubfieldFieldOn.Read(M).At(geometricField)))
		curve := a.Have(
			"the charts spanned over the closed constants present a curve over the same line",
			"curve_over_line(«functionField», algebraic_elements(M, k), t, «chart0», «chart1», «overlap»)",
			By(
				regular,
				constants,
				curve_constant_extension.ConstantChartCurve.Read(M).At(K, k, closure, A0, A1, A01, t),
				set_order.SubsetRefl.At(closure)))
		a.Show(
			"its overlap lies in it and is biaffine over the ring of M restricted to it",
			By(
				fieldGeometric,
				curve,
				field.RestrictFieldRing.At(a.TermAs[FieldOps[A]]("M"), geometricField),
				algebraic_curve.CurveOverLineDef.At(
					a.TermAs[FieldOps[A]]("«functionField»"),
					closure,
					t,
					a.TermAs[Set[A]]("«chart0»"),
					a.TermAs[Set[A]]("«chart1»"),
					a.TermAs[Set[A]]("«overlap»"))))
	}),
})}

// GeometricCurveNormal — extending the constants preserves the curve over
// the line and its genus. An integral equation and its root are defined at
// one finite level, whose charts are integrally closed.
var GeometricCurveNormal = geometricCurveNormalThm{family.Add(registry.ProofEntry{
	Name: "GeometricCurveNormal",
	Key:  "prop_f5de79575bbe0b69",
	Reading: "The geometric curve is stated as a curve over the line with its two affine " +
		"charts integrally closed, not as a smooth_finite_curve, which asks for finite " +
		"constants. The genus on the left is read over the closed constants, on the right over k.",
	Build: family.Theorem(Statement{
		Binders: "∀X:geometric_curve_on(A).",
		Conclusion: "subfield(X.ambient, «geometricField») ∧ " +
			"curve_over_line(«geometricFunctionField», " +
			"    algebraic_elements(X.ambient, X.constants), " +
			"    X.coordinate, " +
			"    «geometricChart0», " +
			"    «geometricChart1», " +
			"    «geometricOverlap») ∧ " +
			"integrally_closed_in(restrict_ring(field_ring(X.ambient), «geometricChart0»), " +
			"    «geometricField») ∧ " +
			"integrally_closed_in(restrict_ring(field_ring(X.ambient), «geometricChart1»), " +
			"    «geometricField») ∧ " +
			"«geometricGenus» = " +
			"curve_genus(restrict_ring(field_ring(X.ambient), X.functions), " +
			"    X.constants, " +
			"    X.chart0, " +
			"    X.chart1, " +
			"    X.overlap)",
	}, func(
		a *Argument,
		x Fact,
	) {
		curveX := smooth_curve.ReadGeometricCurve(a, x)
		M, K, k, A0, A1, A01, t :=
			curveX.Ambient,
			curveX.Functions,
			curveX.Constants,
			curveX.Chart0,
			curveX.Chart1,
			curveX.Overlap,
			curveX.Coordinate
		closed, fieldK, smooth := curveX.Closed, curveX.Subfield, curveX.Smooth
		ops := a.TermAs[FieldOps[A]]("X.ambient")
		fieldRing := a.TermAs[RingOps[A]]("field_ring(X.ambient)")
		functionField := a.TermAs[FieldOps[A]]("restrict_field(X.ambient, X.functions)")
		closure := a.TermAs[Set[A]]("algebraic_elements(X.ambient, X.constants)")
		regular := a.Have(
			"the base curve is a curve over the line with a regular function field",
			"regular_function_field(X.ambient, X.constants, X.functions) ∧ "+
				"subfield(X.ambient, X.constants) ∧ "+
				"curve_over_line(restrict_field(X.ambient, X.functions), "+
				"    X.constants, "+
				"    X.coordinate, "+
				"    X.chart0, "+
				"    X.chart1, "+
				"    X.overlap)",
			By(
				fieldK,
				smooth,
				curve_constant_extension.SmoothCurveRegular.Read(M).At(K, k, A0, A1, A01, t),
				curve_constant_extension.CurveChartsInField.Read(M).At(K, k, A0, A1, A01, t),
				smooth_curve.SmoothFiniteFieldCurveDef.At(functionField, k, A0, A1, A01, t)))
		constants := a.Have(
			"the closed constants form a subfield containing k",
			"subfield(X.ambient, algebraic_elements(X.ambient, X.constants)) ∧ "+
				"X.constants ⊆ algebraic_elements(X.ambient, X.constants)",
			By(regular, algebraic_element.AlgebraicElementsSubfield.Read(M).At(k)))
		levels := a.Have(
			"the geometric field and the two chart rings are the directed unions of their finite levels",
			"«geometricField» = ⋃{«levelField»(r) | r:num | 0 < r} ∧ "+
				"«geometricChart0» = ⋃{«levelChart0»(r) | r:num | 0 < r} ∧ "+
				"«geometricChart1» = ⋃{«levelChart1»(r) | r:num | 0 < r} ∧ "+
				"(∀r s:num. "+
				"    0 < r ∧ 0 < s ∧ r ∣ s ⇒ "+
				"    «levelField»(r) ⊆ «levelField»(s) ∧ "+
				"    «levelChart0»(r) ⊆ «levelChart0»(s) ∧ "+
				"    «levelChart1»(r) ⊆ «levelChart1»(s))",
			By(M, closed, fieldK, smooth, GeometricCurveFiniteLevel.Read(x)))
		levelNormal := a.Have(
			"at every positive level the two affine charts are integrally closed",
			Statement{
				Binders:    "∀r:num.",
				Hypotheses: []string{"0 < r"},
				Conclusion: "integrally_closed_in(restrict_ring(field_ring(X.ambient), «levelChart0»(r)), " +
					"    «levelField»(r)) ∧ " +
					"integrally_closed_in(restrict_ring(field_ring(X.ambient), «levelChart1»(r)), «levelField»(r))",
			},
			Derive(func(b *Argument) {
				r := b.FixAs[Nat]("r")
				positive := b.Assume()
				levelField := b.TermAs[Set[A]]("«levelField»(r)")
				first, second := b.TermAs[Set[A]]("«levelChart0»(r)"), b.TermAs[Set[A]]("«levelChart1»(r)")
				levelSmooth := b.Have(
					"the extension to these finite constants is smooth",
					"«levelCurve»(r)",
					By(
						M,
						closed,
						fieldK,
						smooth,
						positive,
						curve_constant_extension.ConstantExtensionCurve.Read(x).At(r)))
				b.Show(
					"read each chart's integral closure in the ambient field operations",
					By(
						levelSmooth,
						smooth_curve.SmoothFiniteFieldCurveDef.At(
							b.TermAs[FieldOps[A]]("restrict_field(X.ambient, «levelField»(r))"),
							b.TermAs[Set[A]]("«levelConstants»(r)"),
							first,
							second,
							b.TermAs[Set[A]]("«levelOverlap»(r)"),
							t),
						field.RestrictFieldRecords.At(ops, levelField, first),
						field.RestrictFieldRecords.At(ops, levelField, second),
						field.RestrictFieldDef.At(ops, levelField)))
			}))
		functionLevels := a.TermAs[Fun[Nat, Set[A]]]("«levelField»")
		firstNormal := a.Have(
			"integral closure passes from the first affine charts to their union",
			"integrally_closed_in(restrict_ring(field_ring(X.ambient), «geometricChart0»), «geometricField»)",
			By(
				levels,
				levelNormal,
				integral_element.IntegrallyClosedDirectedUnion.At(
					fieldRing, functionLevels, a.TermAs[Fun[Nat, Set[A]]]("«levelChart0»"))))
		secondNormal := a.Have(
			"integral closure passes from the second affine charts to their union",
			"integrally_closed_in(restrict_ring(field_ring(X.ambient), «geometricChart1»), «geometricField»)",
			By(
				levels,
				levelNormal,
				integral_element.IntegrallyClosedDirectedUnion.At(
					fieldRing, functionLevels, a.TermAs[Fun[Nat, Set[A]]]("«levelChart1»"))))
		genus := a.Have(
			"extending the constants of a curve over the line keeps its genus",
			"«geometricGenus» = "+
				"curve_genus(restrict_ring(field_ring(X.ambient), X.functions), "+
				"    X.constants, "+
				"    X.chart0, "+
				"    X.chart1, "+
				"    X.overlap)",
			By(
				regular,
				constants,
				curve_constant_extension.ConstantChartGenus.Read(M).At(K, k, closure, A0, A1, A01, t),
				set_order.SubsetRefl.At(closure)))
		a.Show(
			"the geometric curve has the two normal charts and the original genus",
			By(
				fieldK,
				smooth,
				GeometricCurveOverLine.Read(M).At(K, k, A0, A1, A01, t),
				firstNormal,
				secondNormal,
				genus))
	}),
})}

// GeometricOverLine is the geometric curve of X read over its line: the
// geometric function field, the composite of X.functions with the closed
// constants inside X.ambient, with the geometric charts glued at the
// coordinate, and what GeometricCurveOverLine states of them at X.
type GeometricOverLine struct {
	// Curve: X read off its structure fact.
	Curve smooth_curve.GeometricCurve
	// FunctionField: the geometric function field with X.ambient's operations.
	FunctionField *Expr[FieldOps[A]]
	// Geometric: its carrier, the composite of X.functions with the closed
	// constants, which ClosedConstants names.
	Geometric, ClosedConstants *Expr[Set[A]]
	// Chart0, Chart1, Overlap: the two geometric charts and their overlap,
	// the charts of X over the closed constants; Coordinate: the coordinate
	// t, at which they are glued.
	Chart0, Chart1, Overlap *Expr[Set[A]]
	Coordinate              *Expr[A]
	// The five conjuncts of GeometricCurveOverLine read at X, resident from
	// the reading on. Subfield: the geometric function field is a subfield
	// of X.ambient. Field: it is a field, the fact the laws of a curve over
	// the line are read at. OverLine: over the closed constants, with the
	// coordinate and the geometric charts, it is a curve over the line.
	// OverlapIn: the overlap lies in it. Biaffine: the charts are biaffine
	// at t in X.ambient's ring restricted to it.
	Subfield, Field, OverLine, OverlapIn, Biaffine Fact
}

// ReadGeometricOverLine reads the geometric curve of the curve bound as X
// over its line, off its structure fact: the terms of the geometric curve,
// and GeometricCurveOverLine read at X's components, split into its five
// conjuncts.
func ReadGeometricOverLine(a *Argument, x Fact) GeometricOverLine {
	curveX := smooth_curve.ReadGeometricCurve(a, x)
	line := a.Conjuncts(
		GroupPremises(
			curveX.Subfield,
			curveX.Smooth,
			GeometricCurveOverLine.Read(curveX.Ambient).At(
				curveX.Functions,
				curveX.Constants,
				curveX.Chart0,
				curveX.Chart1,
				curveX.Overlap,
				curveX.Coordinate)),
		"the geometric function field is a subfield of X.ambient",
		"a field",
		"a curve over the line with the geometric charts",
		"which holds their overlap",
		"biaffine at the coordinate")
	return GeometricOverLine{
		Curve: curveX,
		FunctionField: a.TermAs[FieldOps[A]](
			"restrict_field(X.ambient, " +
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
		Coordinate: curveX.Coordinate,
		Subfield:   line[0],
		Field:      line[1],
		OverLine:   line[2],
		OverlapIn:  line[3],
		Biaffine:   line[4],
	}
}
