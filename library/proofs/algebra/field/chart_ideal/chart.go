package chart_ideal

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_element"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/linear_independence"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/fractional_ideal"
	"github.com/euc-ai/xugo/library/registry"
)

// ChartOverLineDef — S is a chart over the line k[t] inside L, free on E: k
// is a subfield of L and t an element of L transcendental over it, S is a
// subring of L containing the polynomials k[t] in t, and E is a finite basis
// of S as a module over k[t].
var ChartOverLineDef = chartOverLineDefThm{family.Define(registry.DefEntry{
	Name:  "ChartOverLineDef",
	Key:   "prop_333196c5808f5239",
	Const: "chart_over_line",
	Type:  "field_ops(A) → set(A) → A → set(A) → set(A) → bool",
	Equations: []string{
		"∀L:field_ops(A). ∀k:set(A). ∀t:A. ∀S E:set(A). " +
			"    chart_over_line(L, k, t, S, E) ⇔ " +
			"    subfield(L, k) ∧ " +
			"    t ∈ L.carrier ∧ " +
			"    ¬algebraic_over(L, k, t) ∧ " +
			"    subring(field_ring(L), S) ∧ " +
			"    «line» ⊆ S ∧ " +
			"    finite(E) ∧ " +
			"    module_basis(«lineRing», «chartModule», E)",
	},
})}

// ChartOverItsLine — a chart over a line, read: besides its clauses, the
// constants form a field, the line k[t] is a subring of L containing k and
// isomorphic to the polynomials over k by evaluation at t, the chart is a
// commutative ring containing k and its basis, and a module over the line.
var ChartOverItsLine = chartOverItsLineThm{family.Add(registry.ProofEntry{
	Name: "ChartOverItsLine",
	Key:  "prop_d43b8aa09fb2476b",
	Reading: "Gathered so that a member over a chart cites one fact " +
		"for what each would otherwise re-derive from the chart's clauses.",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀k S E:set(A). ∀t:A.",
		Hypotheses: []string{
			"chart_over_line(L, k, t, S, E)",
		},
		Conclusion: "subfield(L, k) ∧ " +
			"field_on(restrict_field(L, k)) ∧ " +
			"t ∈ L.carrier ∧ " +
			"¬algebraic_over(L, k, t) ∧ " +
			"subring(field_ring(L), «line») ∧ " +
			"k ⊆ «line» ∧ " +
			"ring_isomorphism(«polynomials», «lineRing», «eval») ∧ " +
			"subring(field_ring(L), S) ∧ " +
			"comm_ring_on(«chart») ∧ " +
			"«line» ⊆ S ∧ " +
			"k ⊆ S ∧ " +
			"module_on(«lineRing», «chartModule») ∧ " +
			"finite(E) ∧ " +
			"E ⊆ S ∧ " +
			"module_basis(«lineRing», «chartModule», E)",
	}, func(
		a *Argument,
		L field.FieldFact[on.L],
		k, S, E *Expr[Set[A]],
		t *Expr[A],
		chart Fact,
	) {
		LL := a.TermAs[field.FieldOps[A]]("L")
		R := a.TermAs[module_record.RingOps[A]]("field_ring(L)")
		line := a.TermAs[Set[A]]("«line»")
		parts := a.Conjuncts(
			a.Unfolded(chart, ChartOverLineDef),
			"k is a subfield of L",
			"t lies in L",
			"t is transcendental over k",
			"S is a subring of L",
			"k[t] lies in S",
			"E is finite",
			"E is a basis of S over k[t]")
		constants := a.Have(
			"the constants form a field",
			"field_on(restrict_field(L, k))",
			By(L, parts[0], field.SubfieldFieldOn.At(LL, k)))
		lineRing := a.Have(
			"the line is a subring of L containing the constants",
			"subring(field_ring(L), «line») ∧ k ⊆ «line»",
			By(parts[0], parts[1], algebraic_element.PolynomialImageRing.Read(L).AsFact().At(k, t)))
		iso := a.Have(
			"evaluation at t identifies the polynomials over k with the line",
			"ring_isomorphism(«polynomials», «lineRing», «eval»)",
			By(
				L,
				parts[0],
				parts[1],
				parts[2],
				algebraic_element.PolynomialImageEvaluationIsomorphism.At(LL, k, t)))
		ring := a.Have(
			"the chart is a commutative ring",
			"comm_ring_on(«chart»)",
			By(field.RingOn.Read(L), parts[3], comm_ring.SubringRingOn.At(R, S)))
		module := a.Have(
			"the chart is a module over the line",
			"module_on(«lineRing», «chartModule»)",
			By(lineRing, parts[3], parts[4], fractional_ideal.SubringModuleOn.Read(L).At(line, S)))
		base := a.TermAs[module_record.RingOps[A]]("«lineRing»")
		V := a.TermAs[module_record.ModuleOps[A, A]]("«chartModule»")
		inChart := a.Have(
			"the constants and the basis lie in the chart",
			"k ⊆ S ∧ E ⊆ S",
			BySets(
				lineRing,
				parts[4],
				parts[6],
				linear_independence.ModuleBasisDef.At(base, V, E),
				linear_independence.ModuleIndependentDef.At(base, V, E)))
		a.Show(
			"collect the clauses and what they give",
			By(
				parts[0],
				parts[1],
				parts[2],
				parts[3],
				parts[4],
				parts[5],
				parts[6],
				constants,
				lineRing,
				iso,
				ring,
				module,
				inChart))
	}),
})}
