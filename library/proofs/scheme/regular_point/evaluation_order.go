package regular_point

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/signed_power"
	"github.com/euc-ai/xugo/library/registry"
)

// EvaluationZeroOrderPositive — a nonzero function in the local ring
// vanishes at the point exactly when its order is at least one.
var EvaluationZeroOrderPositive = evaluationZeroOrderPositiveThm{family.Add(registry.ProofEntry{
	Name: "EvaluationZeroOrderPositive",
	Key:  "prop_a5290c3f2c801205",
	Build: family.Theorem(Statement{
		Abbrev: Abbrev{
			{Name: "first", Text: "signed_ideal_power(field_ring(L),«local»,«maximal»,int_of_num(1))"},
		}, Binders: "∀L:field_on(A). ∀k A₀ A₁ A₀₁:set(A). ∀t:A. ∀P:prod(set(A),set(A)). ∀f:A.",
		Hypotheses: []string{
			"curve_over_line(L,k,t,A₀,A₁,A₀₁)",
			"biaffine_regular_point(field_ring(L),k,A₀,A₁,A₀₁,P)",
			"f ∈ L.carrier",
			"f ∈ «local»",
			"f ≠ L.zero",
		},
		Conclusion: "«rpEvaluation»(P, f)=L.zero ⇔ " +
			"int_of_num(1) ≤ regular_point_order(field_ring(L),A₀,A₁,P,f)",
	}, func(
		a *Argument,
		L field.FieldFact[on.L],
		k, A0, A1, A01 *Expr[Set[A]],
		t *Expr[A],
		P *Expr[Prod[Set[A], Set[A]]],
		f *Expr[A],
		curve, point, inside, localValue, nonzero Fact,
	) {
		chartData := a.Simplified(GroupPremises(curve, Read(CurveChartData, L).At(k, A0, A1, A01, t)))
		local := a.TermAs[Set[A]]("«local»")
		maximal := a.TermAs[Set[A]]("«maximal»")
		data := a.Have(
			"the local ring has an invertible maximal ideal",
			"subring(field_ring(L),«local») ∧ invertible_fractional(field_ring(L),«local»,«maximal»)",
			By(chartData, point, RegularPointLocalRing.Read(L).AsFact().At(k, A0, A1, A01, P)))
		power := a.Have(
			"the first signed power is the maximal ideal",
			"«first»=«maximal»",
			By(L, data, signed_power.SignedIdealPowerLaws.Read(L).At(local, maximal)))
		kernel := a.Have(
			"the residue map has the maximal ideal as kernel",
			"{x:A | x ∈ «local» ∧ «rpEvaluation»(P, x)=L.zero}=«maximal»",
			By(curve, point, RegularPointOrderAndFiltration.Read(L).At(k, A0, A1, A01, t, P)))
		member := a.Have(
			"a function in the local ring vanishes exactly when it belongs to the maximal ideal",
			"«rpEvaluation»(P, f)=L.zero ⇔ f ∈ «maximal»",
			BySets(kernel, localValue))
		a.Show(
			"the order reads membership in the first power",
			By(
				L,
				chartData,
				point,
				inside,
				nonzero,
				power,
				member,
				OrderReadsPowers.AsFact().At(
					a.TermAs[FieldOps[A]]("L"), k, A0, A1, A01, P, f, a.TermAs[Int]("int_of_num(1)"))))
	}),
})}
