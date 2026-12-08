package geometric_curve

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_closure"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/finite_field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/residue_points"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_ideal"
	"github.com/euc-ai/xugo/library/proofs/scheme/algebraic_curve"
	"github.com/euc-ai/xugo/library/proofs/scheme/curve_constant_extension"
	"github.com/euc-ai/xugo/library/proofs/scheme/smooth_curve"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
)

// The geometric constants are algebraically closed and hence infinite. Both
// orderings of the charts present the same curve over these constants.
func geometricPointFieldData(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀X:geometric_curve_on(A).",
		Conclusion: "field_on(«geometricFunctionField») ∧ " +
			"«curve» ∧ " +
			"«swapped» ∧ " +
			"algebraically_closed_field(«closedConstantField») ∧ " +
			"field_ring(«geometricFunctionField»)=«geometricRing» ∧ " +
			"¬finite(algebraic_elements(X.ambient,X.constants))",
		Abbrev: Abbrev{
			{Name: "curve", Text: "curve_over_line( " +
				"    «geometricFunctionField»,algebraic_elements(X.ambient,X.constants),X.coordinate,«geometricChart0»,«geometricChart1»,«geometricOverlap»)"},
			{Name: "swapped", Text: "curve_over_line( " +
				"    «geometricFunctionField»,algebraic_elements(X.ambient,X.constants),«geometricFunctionField».inv(X.coordinate),«geometricChart1»,«geometricChart0»,«geometricOverlap»)"},
		},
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
		given := GroupPremises(curveX.Closed, curveX.Subfield, curveX.Smooth)
		f := a.TermAs[FieldOps[A]]("«geometricFunctionField»")
		fieldK := a.TermAs[FieldOps[A]]("«closedConstantField»")
		constants := a.TermAs[Set[A]]("algebraic_elements(X.ambient,X.constants)")
		u := a.TermAs[Set[A]]("«geometricChart0»")
		v := a.TermAs[Set[A]]("«geometricChart1»")
		w := a.TermAs[Set[A]]("«geometricOverlap»")
		curve := a.Have(
			"k is a subfield of M, and the geometric function field a field "+
				"with the geometric ring, over which the curve lies over its line",
			"subfield(X.ambient,X.constants) ∧ "+
				"field_on(«geometricFunctionField») ∧ "+
				"field_ring(«geometricFunctionField»)=«geometricRing» ∧ "+
				"«curve»",
			By(
				given,
				GeometricCurveOverLine.Read(M).At(K, k, A0, A1, A01, t),
				curve_constant_extension.CurveChartsInField.Read(M).At(K, k, A0, A1, A01, t),
				field.RestrictFieldRing.At(
					a.TermAs[FieldOps[A]]("X.ambient"), a.TermAs[Set[A]]("«geometricField»"))))
		closed := a.Have(
			"all positive-degree polynomials have a root in the algebraic constants",
			"algebraically_closed_field(«closedConstantField»)",
			By(
				given,
				curve,
				algebraic_closure.AlgebraicElementsClosed.Read(M).AsFact().At(k),
				algebraic_closure.AlgebraicallyClosedDef.At(fieldK),
				field.RestrictFieldDef))
		swap := a.Have(
			"the inverse coordinate presents the other chart first",
			"«swapped»",
			By(curve, algebraic_curve.CurveSwap.At(f, constants, u, v, w, t)))
		subfield := a.Have(
			"the algebraic constants form a field inside the geometric function field",
			"subfield(«geometricFunctionField»,algebraic_elements(X.ambient,X.constants)) ∧ "+
				"field_on(«closedConstantField»)",
			By(curve, algebraic_curve.CurveOverItsLine.At(f, constants, u, v, w, t)))
		infinite := a.Have(
			"an algebraically closed field has infinitely many elements",
			"¬finite(algebraic_elements(X.ambient,X.constants))",
			By(
				closed,
				subfield,
				finite_field.ClosedFieldInfinite.At(fieldK),
				finite_set.InfiniteDef.At(constants)))
		a.Show(
			"both presentations have the same infinite closed constant field",
			By(curve, swap, closed, infinite))
	})
}

// A maximal ideal in this chart is nonzero. Its finite-dimensional residue
// field over the algebraically closed constants is the constant field.
func maximalChartIdealRational(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀L:field_on(A). ∀k A₀ A₁ A₀₁:set(A). ∀t:A. ∀H:set(A).",
		Hypotheses: []string{
			"curve_over_line(L,k,t,A₀,A₁,A₀₁)",
			"algebraically_closed_field(restrict_field(L,k))",
			"maximal_ideal(«chart»,H)",
		},
		Conclusion: "rational_ideal(field_ring(L),k,A₀,H)",
		Abbrev: Abbrev{
			{Name: "chart", Text: "restrict_ring(field_ring(L),A₀)"},
			{Name: "scalars", Text: "restrict_ring(field_ring(L),k)"},
			{Name: "vectors", Text: "restrict_module(regular_module(field_ring(L)),A₀)"},
		},
	}, func(
		a *Argument,
		L field.FieldFact[on.L],
		k, A0, A1, A01 *Expr[Set[A]],
		t *Expr[A],
		H *Expr[Set[A]],
		given Fact,
	) {
		fld := a.TermAs[FieldOps[A]]("L")
		ring := a.TermAs[module_record.RingOps[A]]("«chart»")
		constants := a.Have(
			"the chart is a subring containing the constant field",
			"subring(field_ring(L),A₀) ∧ subfield(L,k) ∧ k⊆A₀",
			BySets(given, algebraic_curve.CurveOverItsLine.Read(L).At(k, A0, A1, A01, t)))
		ideal := a.Have(
			"a maximal ideal of the chart is nonzero",
			"ring_ideal(«chart»,H) ∧ H≠{L.zero}",
			By(
				given,
				L,
				smooth_curve.ChartMaximalNonzero.Read(L).At(k, A0, A1, A01, t, H),
				ring_ideal.MaximalIdealIdeal.At(ring, H)))
		colength := a.Have(
			"the quotient by this ideal has finite dimension over the constants",
			"finite_dimensional(«scalars»,quotient_module(«vectors»,H))",
			By(given, ideal, algebraic_curve.NonzeroIdealFiniteColength.Read(L).At(k, A0, A1, A01, t, H)))
		a.Show(
			"the residue field consists of constants",
			By(given, colength, constants, L, residue_points.ClosedConstantsResidues.At(fld, k, A0, H)))
	})
}
