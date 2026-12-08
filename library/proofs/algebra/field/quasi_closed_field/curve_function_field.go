// curve_function_field.go — the function field of a curve over an
// algebraically closed field is quasi-algebraically closed.

package quasi_closed_field

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/scheme/algebraic_curve"
	"github.com/euc-ai/xugo/library/registry"
)

// CurveFunctionFieldQuasiClosed — Tsen's theorem for a curve: the function
// field of a curve over an algebraically closed field of constants is
// quasi-algebraically closed. The rational functions in the coordinate over
// the constants are (TsenTheorem), and the function field is a finite
// extension of them (FiniteOverRationalFunctions), which keeps the property
// (QuasiClosedFiniteExtension).
var CurveFunctionFieldQuasiClosed = curveFunctionFieldQuasiClosedThm{family.Add(registry.ProofEntry{
	Name: "CurveFunctionFieldQuasiClosed",
	Key:  "prop_3572e420a05d6e5c",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀k A₀ A₁ A₀₁:set(A). ∀t:A.",
		Hypotheses: []string{
			"«wcDatum»",
			"algebraically_closed_field(restrict_field(L, k))",
		},
		Conclusion: "quasi_closed_field(L)",
	}, func(
		arg *Argument,
		L field.FieldFact[on.L],
		k, A0, A1, A01 *Expr[Set[A]],
		t *Expr[A],
		curve, closed Fact,
	) {
		rationalFunctions := arg.TermAs[Set[A]]("«wcRationalFunctions»")
		carrier := arg.TermAs[Set[A]]("L.carrier")
		rational := arg.Have(
			"by Tsen's theorem the rational functions in t over k are quasi-algebraically closed",
			"quasi_closed_field(restrict_field(L, «wcRationalFunctions»))",
			By(
				curve,
				closed,
				algebraic_curve.CurveOverItsLine.Read(L).At(k, A0, A1, A01, t),
				TsenTheorem.Read(L).AsFact().At(k, t)))
		finite := arg.Conjuncts(
			GroupPremises(curve, algebraic_curve.FiniteOverRationalFunctions.Read(L).At(k, A0, A1, A01, t)),
			"the rational functions are a subfield of L",
			"which is finite over them",
			"a basis of the first chart is one over them",
			"so is one of the second")
		whole := arg.Have(
			"so is L on its own carrier, a finite extension of them",
			"quasi_closed_field(restrict_field(L, L.carrier))",
			By(
				rational,
				finite[0],
				finite[1],
				field.CarrierSubfield.Read(L),
				field.SubfieldSubset.At(arg.TermAs[FieldOps[A]]("L"), rationalFunctions),
				QuasiClosedFiniteExtension.Read(L).At(rationalFunctions, carrier)))
		arg.Show(
			"which is L, L on its own carrier being L",
			By(whole, field.RestrictFieldDef.At(arg.TermAs[FieldOps[A]]("L"), carrier), field.FieldOpsData.Ext))
	}),
})}
