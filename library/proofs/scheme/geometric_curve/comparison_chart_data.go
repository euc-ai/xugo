package geometric_curve

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/linear_independence"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/fractional_ideal"
	"github.com/euc-ai/xugo/library/proofs/scheme/algebraic_curve"
	"github.com/euc-ai/xugo/library/proofs/scheme/smooth_curve"
	"github.com/euc-ai/xugo/library/registry"
)

// GeometricComparisonChartData supplies the chart bases over the geometric
// constants and identifies regular closed points and the finite complement.
var GeometricComparisonChartData = geometricComparisonChartDataThm{family.Add(registry.ProofEntry{
	Name: "GeometricComparisonChartData", Key: "prop_7a706ce42226944b",
	Build: family.Sections(Statement{
		Abbrev: Abbrev{
			{Name: "geometry", Text: "curve_over_line( " +
				"    «geometricFunctionField»,algebraic_elements(X.ambient,X.constants),X.coordinate,«geometricChart0»,«geometricChart1»,«geometricOverlap»)"},
			{Name: "regularPoint", Text: "biaffine_regular_point( " +
				"    «geometricRing»,algebraic_elements(X.ambient,X.constants),«geometricChart0»,«geometricChart1»,«geometricOverlap»)"},
			{Name: "line", Text: "λu:A. " +
				"    polynomial_image(«geometricRing»,algebraic_elements(X.ambient,X.constants),u)"},
			{Name: "B", Text: "λx:A. restrict_ring(«geometricRing»,«line»(x))"},
			{Name: "N", Text: "λT:set(A). restrict_module(regular_module(«geometricRing»),T)"},
		},
		Binders: "∀X:geometric_curve_on(A).",
		Conclusion: "∃E F:set(A). " +
			"    finite(E) ∧ " +
			"    finite(F) ∧ " +
			"    E⊆«geometricChart0» ∧ " +
			"    X.coordinate∈«geometricChart0» ∧ " +
			"    field_on(«geometricFunctionField») ∧ " +
			"    field_on(«closedConstantField») ∧ " +
			"    algebraically_closed_field(«closedConstantField») ∧ " +
			"    «closedConstantField».carrier=algebraic_elements(X.ambient,X.constants) ∧ " +
			"    «closedConstantField».zero=«geometricFunctionField».zero ∧ " +
			"    «geometry» ∧ " +
			"    (∀P:prod(set(A),set(A)). «geometricClosedPoint»(P) ⇒ «regularPoint»(P)) ∧ " +
			"    finite(«pointsAtInfinity») ∧ " +
			"    module_on(«B»(X.coordinate),«N»(«geometricChart0»)) ∧ " +
			"    module_basis(«B»(X.coordinate),«N»(«geometricChart0»),E) ∧ " +
			"    module_on(«B»(«geometricFunctionField».inv(X.coordinate)),«N»(«geometricChart1»)) ∧ " +
			"    module_basis(«B»(«geometricFunctionField».inv(X.coordinate)),«N»(«geometricChart1»),F)",
	}, func(ctx *Script, headline string) *GoalStackNode {
		fields := geometricPointFieldData(ctx)
		return ctx.Theorem(headline, func(
			a *Argument,
			x Fact,
		) {
			curveX := smooth_curve.ReadGeometricCurve(a, x)
			M, t := curveX.Ambient, curveX.Coordinate
			given := GroupPremises(curveX.Closed, curveX.Subfield, curveX.Smooth)
			L := a.TermAs[FieldOps[A]]("«geometricFunctionField»")
			l := a.TermAs[Set[A]]("algebraic_elements(X.ambient,X.constants)")
			U := a.TermAs[Set[A]]("«geometricChart0»")
			V := a.TermAs[Set[A]]("«geometricChart1»")
			W := a.TermAs[Set[A]]("«geometricOverlap»")
			geometry := a.Have(
				"the function field and the closed constants carry the geometric curve",
				"field_on(«geometricFunctionField») ∧ "+
					"«geometry» ∧ "+
					"algebraically_closed_field(«closedConstantField») ∧ "+
					"field_ring(«geometricFunctionField») = «geometricRing»",
				By(M, given, Read(fields, x)))
			line := At(algebraic_curve.CurveOverItsLine, L, l, U, V, W, t)
			constants := a.Have(
				"the constant field has its prescribed carrier and inherited zero",
				"field_on(«closedConstantField») ∧ "+
					"«closedConstantField».carrier=algebraic_elements(X.ambient,X.constants) ∧ "+
					"«closedConstantField».zero=«geometricFunctionField».zero",
				By(geometry, line, field.RestrictFieldDef.At(L, l)))
			charts := a.Have(
				"the two charts contain their scalar rings and the first contains the coordinate",
				"X.coordinate∈«geometricChart0» ∧ "+
					"subring(«geometricRing»,«geometricChart0») ∧ "+
					"subring(«geometricRing»,«line»(X.coordinate)) ∧ "+
					"«line»(X.coordinate)⊆«geometricChart0» ∧ "+
					"subring(«geometricRing»,«geometricChart1») ∧ "+
					"subring(«geometricRing»,«line»(«geometricFunctionField».inv(X.coordinate))) ∧ "+
					"«line»(«geometricFunctionField».inv(X.coordinate))⊆«geometricChart1»",
				By(geometry, line))
			pointsInTheGeometricRing := a.Have(
				"regularity of closed points in the geometric ring",
				Statement{
					Binders:    "∀P:prod(set(A), set(A)).",
					Hypotheses: []string{"«geometricClosedPoint»(P)"},
					Conclusion: "biaffine_regular_point(«geometricRing», " +
						"    algebraic_elements(X.ambient, X.constants), " +
						"    «geometricChart0», " +
						"    «geometricChart1», " +
						"    «geometricOverlap», " +
						"    P)",
				},
				By(given, GeometricPointsRegular.Read(x)))
			outside := a.Have(
				"the geometric chart complement is finite",
				"finite(«pointsAtInfinity»)",
				By(given, FiniteChartComplement.Read(x)))
			module0 := a.Have(
				"the first chart is a module over its line",
				"module_on(«B»(X.coordinate),«N»(«geometricChart0»))",
				By(
					geometry,
					charts,
					fractional_ideal.SubringModuleOn.At(L, a.TermAs[Set[A]]("«line»(X.coordinate)"), U)))
			E, basis0 := a.ObtainAs[Set[A]](
				"choose a finite basis of the first chart",
				"∃E:set(A). finite(E) ∧ module_basis(«B»(X.coordinate),«N»(«geometricChart0»),E)",
				By(geometry, line),
				Named("E"))
			module1 := a.Have(
				"the second chart is a module over its inverse line",
				"module_on(«B»(«geometricFunctionField».inv(X.coordinate)),«N»(«geometricChart1»))",
				By(
					geometry,
					charts,
					fractional_ideal.SubringModuleOn.At(
						L, a.TermAs[Set[A]]("«line»(«geometricFunctionField».inv(X.coordinate))"), V)))
			F, basis1 := a.ObtainAs[Set[A]](
				"choose a finite basis of the second chart",
				"∃F:set(A). "+
					"    finite(F) ∧ "+
					"    module_basis(«B»(«geometricFunctionField».inv(X.coordinate)),«N»(«geometricChart1»),F)",
				By(geometry, line),
				Named("F"))
			carrier := a.Have(
				"the first chart module has the chart as carrier",
				"«N»(«geometricChart0»).carrier=«geometricChart0»",
				Simp(Fwd(module_record.RestrictModuleDef)),
				Basic())
			inside := a.Have(
				"the first basis consists of elements of its chart",
				"E⊆«geometricChart0»",
				By(
					carrier,
					basis0,
					linear_independence.BasisInCarrier.At(
						a.TermAs[RingOps[A]]("«B»(X.coordinate)"),
						a.TermAs[module_record.ModuleOps[A, A]]("«N»(«geometricChart0»)"),
						E)))
			a.Take(E)
			a.Take(F)
			a.Show(
				"the chart modules, bases and geometric points have the required properties",
				By(
					basis0,
					basis1,
					inside,
					charts,
					geometry,
					constants,
					pointsInTheGeometricRing,
					outside,
					module0,
					module1))
		})
	}),
})}
