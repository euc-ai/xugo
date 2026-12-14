package plane_model

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_element"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/constant_field_extension"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/fractional_ideal"
	"github.com/euc-ai/xugo/library/proofs/scheme/algebraic_curve"
	"github.com/euc-ai/xugo/library/proofs/scheme/curve_constant_extension"
	"github.com/euc-ai/xugo/library/registry"
)

// PlaneModelBaseChange — a plane model after extending its constants to a
// finite extension l of k: the charts spanned over l are a curve over the line
// over l inside the composite, of the genus of the model, and the powers of z
// below deg F stay a basis of the extended first chart over l[t]. The model's
// charts are a curve over the line with that power basis
// (PlaneEquationBiaffineCurve), and K is regular over k, so the extended curve
// and its genus are the constant extension's
// (curve_constant_extension.ConstantChartCurve, ConstantChartGenus). Read in M,
// the first chart is a subring lying in K and holding k[t]
// (algebraic_curve.CurveOverLineFirstChart), so a k[t]-submodule of K, and its
// basis stays a basis of its chart over the chart of k[t] (ConstantChartBasis),
// which is l[t] (ConstantPolynomialChart).
var PlaneModelBaseChange = planeModelBaseChangeThm{family.Add(registry.ProofEntry{
	Name: "PlaneModelBaseChange",
	Key:  "prop_eb5efb9c2b8b210b",
	Build: family.Theorem(Statement{
		Binders: "∀P:integral_plane_model(A). ∀l:set(A).",
		Hypotheses: []string{
			"subfield(P.ambient, l)",
			"P.constants ⊆ l",
			"finite_extension(P.ambient, P.constants, l)",
		},
		Conclusion: "curve_over_line(«pmExtendedField», " +
			"    l, " +
			"    P.parameter, " +
			"    «pmExtendedChart0», " +
			"    «pmExtendedChart1», " +
			"    «pmExtendedOverlap») ∧ " +
			"curve_genus( " +
			"    restrict_ring(field_ring(P.ambient), constant_composite(P.ambient, P.functions, l)), " +
			"    l, " +
			"    «pmExtendedChart0», " +
			"    «pmExtendedChart1», " +
			"    «pmExtendedOverlap») = " +
			"curve_genus(«pmRing», P.constants, «pmChart0», «pmChart1», «pmOverlap») ∧ " +
			"module_basis(restrict_ring(field_ring(P.ambient), " +
			"        polynomial_image(field_ring(P.ambient), l, P.parameter)), " +
			"    restrict_module(regular_module(field_ring(P.ambient)), «pmExtendedChart0»), " +
			"    «pmPowersZ»)",
	},
		func(
			a *Argument,
			model Fact,
			l *Expr[Set[A]],
			subfieldL, kInL, finiteExtension Fact,
		) {
			P := ReadPlaneModel(a, model)
			subfieldK := PlaneModelFunctionsSubfield.Read(model).AsFact()
			fieldM := a.TermAs[FieldOps[A]]("P.ambient")
			chart := a.TermAs[Set[A]]("«pmChart0»")
			second := a.TermAs[Set[A]]("«pmChart1»")
			overlap := a.TermAs[Set[A]]("«pmOverlap»")
			polynomials := a.TermAs[Set[A]]("«pmPolynomials»")
			ambient := a.Conjuncts(
				a.Have(
					"read in M, K is regular over k, k is a subfield, and t lies in K and in M",
					"regular_function_field(P.ambient, P.constants, P.functions) ∧ "+
						"subfield(P.ambient, P.constants) ∧ "+
						"P.parameter ∈ P.functions ∧ "+
						"P.parameter ∈ P.ambient.carrier",
					By(Read(PlaneModelInAmbient, model))),
				"K is regular over k read in M",
				"k is a subfield of M",
				"t lies in K",
				"t lies in M")
			regular, kSubfield, tInK := ambient[0], ambient[1], ambient[2]
			tm := a.MemberOf[on.M](P.Parameter, ambient[3])
			plane := a.Conjuncts(
				GroupPremises(Read(PlaneEquationBiaffineCurve, model)),
				"the charts of the model are a curve over the line",
				"the powers of z below deg F are a finite basis of the first chart over k[t]")
			curve := plane[0]
			E, basisData := a.UnpackAs[Set[A]](plane[1], "E")
			chartData := a.Conjuncts(
				a.Have(
					"read in M, the first chart is a subring lying in K and holding k[t]",
					"subring(field_ring(P.ambient), «pmChart0») ∧ "+
						"«pmChart0» ⊆ P.functions ∧ "+
						"«pmPolynomials» ⊆ «pmChart0»",
					By(
						subfieldK,
						curve,
						algebraic_curve.CurveOverLineFirstChart.Read(P.Ambient).At(
							P.Functions, P.Constants, chart, second, overlap, P.Parameter))),
				"the first chart is a subring of M",
				"it lies in K",
				"it holds k[t]")
			chartRing, chartInK, lineInChart := chartData[0], chartData[1], chartData[2]
			line := a.Conjuncts(
				GroupPremises(kSubfield, algebraic_element.PolynomialImageRing.Read(P.Ambient).At(P.Constants, tm)),
				"k[t] is a subring of M",
				"it holds k",
				"it holds t",
				"it lies in k(t)")
			lineInK := a.Have(
				"k[t] lies in K, as the first chart does",
				"«pmPolynomials» ⊆ P.functions",
				BySets(chartInK, lineInChart))
			overLine := a.Have(
				"the first chart is a submodule over k[t]",
				"submodule(restrict_ring(field_ring(P.ambient), «pmPolynomials»), "+
					"    regular_module(field_ring(P.ambient)), "+
					"    «pmChart0»)",
				By(
					P.Ambient,
					chartRing,
					lineInChart,
					fractional_ideal.SubringSubmodule.At(fieldM, polynomials, chart)))
			algebraic := a.Have(
				"of finite degree over k, l is algebraic over k",
				"l ⊆ algebraic_elements(P.ambient, P.constants)",
				By(
					kSubfield,
					subfieldL,
					kInL,
					finiteExtension,
					algebraic_element.FiniteExtensionAlgebraicElements.Read(P.Ambient).At(P.Constants, l)))
			a.Show(
				"the extended charts and the extended power basis",
				SplitConj(
					Case(
						"the charts spanned over l are a curve over the line of the same genus",
						By(
							P.Ambient,
							regular,
							curve,
							subfieldL,
							kInL,
							algebraic,
							curve_constant_extension.ConstantChartCurve.At(
								fieldM, P.Functions, P.Constants, l, chart, second, overlap, P.Parameter),
							curve_constant_extension.ConstantChartGenus.At(
								fieldM, P.Functions, P.Constants, l, chart, second, overlap, P.Parameter))),
					Case(
						"a basis of the first chart, a k[t]-submodule of K, stays "+
							"a basis of its chart over the chart of k[t], which is l[t]",
						By(
							P.Ambient,
							regular,
							subfieldL,
							kInL,
							kSubfield,
							finiteExtension,
							algebraic,
							line[0],
							line[1],
							lineInK,
							chartInK,
							tInK,
							overLine,
							basisData,
							constant_field_extension.ConstantChartBasis.At(
								fieldM, P.Functions, P.Constants, l, polynomials, chart, E),
							constant_field_extension.ConstantPolynomialChart.At(
								fieldM, P.Functions, P.Constants, l, P.Parameter)))))
		}),
})}
