// curve_model.go — a smooth curve over a finite field as one record: the
// ambient field, the function field's carrier, the constants, the two charts
// and their overlap, and the coordinate; and the structure that makes it a
// smooth curve over its finite constants, inside an algebraically closed
// ambient field.

package smooth_curve

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/datatypes/datatype_universe"
	"github.com/euc-ai/xugo/library/registry"
	"github.com/euc-ai/xugo/prover/proof"
)

// CurveModelData — the record `curve_model(A)`: `mk_curve(M, K, k, A₀, A₁,
// A₀₁, t)` packs the ambient field M, the carrier K of the function field,
// the constants k, the coordinate rings A₀ and A₁ of the two charts and A₀₁
// of their overlap, and the coordinate t. Under a binder X of the type,
// `X.ambient` is M and `X.chart0` is A₀.
var CurveModelData = family.DefineData(registry.DataEntry{
	Name:   "CurveModel",
	Type:   "curve_model",
	Params: []string{"A"},
	Constructors: []proof.DataConstructorSpec{
		{
			Name: "mk_curve",
			Args: []string{"field_ops(A)", "set(A)", "set(A)", "set(A)", "set(A)", "set(A)", "A"},
		},
	},
	Fields: []registry.DataField{
		{Name: "CurveAmbientDef", Const: "curve_ambient", Field: "ambient"},
		{Name: "CurveFunctionsDef", Const: "curve_functions", Field: "functions"},
		{Name: "CurveConstantsDef", Const: "curve_constants", Field: "constants"},
		{Name: "CurveChartZeroDef", Const: "curve_chart_zero", Field: "chart0"},
		{Name: "CurveChartOneDef", Const: "curve_chart_one", Field: "chart1"},
		{Name: "CurveOverlapDef", Const: "curve_overlap", Field: "overlap"},
		{Name: "CurveCoordinateDef", Const: "curve_coordinate", Field: "coordinate"},
	},
	Principles: registry.DataPrinciples{
		Induction:      "CurveModelInduction",
		Recursion:      "CurveModelRecursion",
		Injective:      "MkCurveInjective",
		Extensionality: "CurveModelEq",
	},
	Deps: []registry.EntryLike{
		datatype_universe.Recursion,
		datatype_universe.FamilyCons,
		datatype_universe.NodeInjective,
		pairs.PairEq,
		pairs.Fst,
		pairs.Snd,
	},
})

// GeometricCurveOn — `geometric_curve_on(X)`: X is a smooth curve over its
// finite constants whose function field lies in an algebraically closed
// ambient field, where it is read over the algebraic closure of its
// constants. The ambient field is a field, algebraically closed; the function
// field's carrier is a subfield of it; and the function field, with the
// constants, the coordinate and the charts, is a smooth finite curve.
var GeometricCurveOn = geometricCurveOnThm{family.DefineStructure(registry.DefEntry{
	Name:    "GeometricCurveOn",
	Key:     "prop_52e2913cb097acad",
	Const:   "geometric_curve_on",
	Subject: "X",
	Type:    "curve_model(A) → bool",
	Equations: []string{
		"∀X:curve_model(A). " +
			"    geometric_curve_on(X) ⇔ " +
			"    field_on(X.ambient) ∧ " +
			"    algebraically_closed_field(X.ambient) ∧ " +
			"    subfield(X.ambient, X.functions) ∧ " +
			"    smooth_finite_curve(restrict_field(X.ambient, X.functions), " +
			"        X.constants, " +
			"        X.coordinate, " +
			"        X.chart0, " +
			"        X.chart1, " +
			"        X.overlap)",
	},
	Deps: []registry.EntryLike{
		CurveAmbientDef,
		CurveFunctionsDef,
		CurveConstantsDef,
		CurveChartZeroDef,
		CurveChartOneDef,
		CurveOverlapDef,
		CurveCoordinateDef,
		SmoothFiniteFieldCurveDef,
	},
})}

// GeometricCurveAmbientField — the ambient field of a curve is a field: the
// projection at which the field chapter's laws read it.
var GeometricCurveAmbientField = geometricCurveAmbientFieldThm{family.Add(registry.ProofEntry{
	Name:  "GeometricCurveAmbientField",
	Key:   "prop_f395d388d2f62485",
	Build: GeometricCurveOn.Axiom("field_on(X.ambient)"),
})}

// GeometricCurveAmbientClosed — the ambient field of a curve is algebraically closed.
var GeometricCurveAmbientClosed = geometricCurveAmbientClosedThm{family.Add(registry.ProofEntry{
	Name:  "GeometricCurveAmbientClosed",
	Key:   "prop_fa322e9e11358332",
	Build: GeometricCurveOn.Axiom("algebraically_closed_field(X.ambient)"),
})}

// GeometricCurveFunctionsSubfield — the function field's carrier is a subfield
// of the ambient field.
var GeometricCurveFunctionsSubfield = geometricCurveFunctionsSubfieldThm{family.Add(registry.ProofEntry{
	Name:  "GeometricCurveFunctionsSubfield",
	Key:   "prop_53124bb9e65a75d8",
	Build: GeometricCurveOn.Axiom("subfield(X.ambient, X.functions)"),
})}

// GeometricCurveSmooth — the function field, with the constants, the coordinate
// and the charts, is a smooth curve over the finite constants.
var GeometricCurveSmooth = geometricCurveSmoothThm{family.Add(registry.ProofEntry{
	Name: "GeometricCurveSmooth",
	Key:  "prop_b33437828bd88e40",
	Build: GeometricCurveOn.Axiom("smooth_finite_curve(restrict_field(X.ambient, X.functions), " +
		"    X.constants, " +
		"    X.coordinate, " +
		"    X.chart0, " +
		"    X.chart1, " +
		"    X.overlap)"),
})}

// GeometricCurveSwap — a geometric curve read from its other chart, with the
// inverse coordinate, is a geometric curve: the ambient field, the function
// field and the constants are the same, and the swapped charts are a smooth
// curve (SmoothCurveSwap).
var GeometricCurveSwap = geometricCurveSwapThm{family.Add(registry.ProofEntry{
	Name: "GeometricCurveSwap",
	Key:  "prop_b41deddc983c0e55",
	Build: family.Theorem(
		"∀X:geometric_curve_on(A). "+
			"    geometric_curve_on(mk_curve(X.ambient, "+
			"            X.functions, "+
			"            X.constants, "+
			"            X.chart1, "+
			"            X.chart0, "+
			"            X.overlap, "+
			"            X.ambient.inv(X.coordinate)))",
		func(a *Argument, x Fact) {
			c := ReadGeometricCurve(a, x)
			function := a.Have(
				"the function field is a field under the ambient field's operations",
				"field_on(restrict_field(X.ambient, X.functions))",
				By(c.Subfield, field.SubfieldFieldOn.Read(c.Ambient).At(c.Functions)))
			swapped := a.Have(
				"read from its other chart with the inverse coordinate it is a smooth curve",
				"smooth_finite_curve(restrict_field(X.ambient, X.functions), "+
					"    X.constants, "+
					"    X.ambient.inv(X.coordinate), "+
					"    X.chart1, "+
					"    X.chart0, "+
					"    X.overlap)",
				By(
					c.Smooth,
					field.RestrictFieldDef.At(a.TermAs[FieldOps[A]]("X.ambient"), c.Functions),
					SmoothCurveSwap.Read(function).At(c.Constants, c.Chart0, c.Chart1, c.Overlap, c.Coordinate)))
			a.Show(
				"so the swapped record is a geometric curve",
				Simp(Fwd(GeometricCurveOn), CurveModelData.Parts),
				By(c.Ambient, c.Closed, c.Subfield, swapped))
		}),
})}

// GeometricCurve is a curve X read off its structure fact `geometric_curve_on(X)`:
// its ambient field as a field, its components as terms, and the three facts
// the structure states of them besides the field.
type GeometricCurve struct {
	// Ambient: X.ambient is a field, the fact the field chapter's laws read.
	Ambient field.FieldFact[on.M]
	// Functions, Constants, Chart0, Chart1, Overlap: the function field's
	// carrier, the constants, the two charts and their overlap.
	Functions, Constants, Chart0, Chart1, Overlap *Expr[Set[A]]
	// Coordinate: the coordinate t.
	Coordinate *Expr[A]
	// Closed: the ambient field is algebraically closed. Subfield: the
	// function field's carrier is a subfield of it. Smooth: the function field
	// with the constants, the coordinate and the charts is a smooth curve over
	// the finite constants. Each is a reading at the structure fact: the first
	// premise group that lists one installs it, and a later group listing it
	// again reads the hypothesis the first left.
	Closed, Subfield, Smooth Fact
}

// ReadGeometricCurve reads the curve, bound as X, off its structure fact.
func ReadGeometricCurve(a *Argument, x Fact) GeometricCurve {
	return GeometricCurve{
		Ambient: proof.ReadAs(
			field.FieldFact[on.M]{},
			GeometricCurveAmbientField,
			GeometricCurveAmbientField.Entry().StatementProp(),
			x),
		Functions:  a.TermAs[Set[A]]("X.functions"),
		Constants:  a.TermAs[Set[A]]("X.constants"),
		Chart0:     a.TermAs[Set[A]]("X.chart0"),
		Chart1:     a.TermAs[Set[A]]("X.chart1"),
		Overlap:    a.TermAs[Set[A]]("X.overlap"),
		Coordinate: a.TermAs[A]("X.coordinate"),
		Closed:     Read(GeometricCurveAmbientClosed, x),
		Subfield:   Read(GeometricCurveFunctionsSubfield, x),
		Smooth:     Read(GeometricCurveSmooth, x),
	}
}
