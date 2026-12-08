// ambient.go — a curve over the line in a subfield K of a field M, read in M.
// K keeps M's operations, so a subring of K is a subring of M: the charts and
// the overlap are subrings of M lying between k and K
// (CurveOverLineChartsInField), and the first chart holds k[t], is free of
// finite rank over it and has K for its field of fractions
// (CurveOverLineFirstChart).

package algebraic_curve

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_element"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_away"
	"github.com/euc-ai/xugo/library/registry"
)

// CurveOverLineChartsInField — the charts of a curve over the line in K, read
// in M: both charts and the overlap are subrings of M lying between k and K,
// and t lies in the first chart. Read in K the three are subrings, the overlap
// holds both charts and the charts meet in k (CurveOverItsLine); K keeps M's
// operations, so a subring of K is a subring of M.
var CurveOverLineChartsInField = curveOverLineChartsInFieldThm{family.Add(registry.ProofEntry{
	Name: "CurveOverLineChartsInField",
	Key:  "prop_594ec9f53f4dc1f9",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). ∀K k A₀ A₁ A₀₁:set(A). ∀t:A.",
		Hypotheses: []string{
			"subfield(M, K)",
			"curve_over_line(restrict_field(M, K), k, t, A₀, A₁, A₀₁)",
		},
		Conclusion: "subring(field_ring(M), A₀) ∧ " +
			"subring(field_ring(M), A₁) ∧ " +
			"subring(field_ring(M), A₀₁) ∧ " +
			"k ⊆ A₀ ∧ " +
			"k ⊆ A₁ ∧ " +
			"k ⊆ A₀₁ ∧ " +
			"A₀ ⊆ K ∧ " +
			"A₁ ⊆ K ∧ " +
			"A₀₁ ⊆ K ∧ " +
			"t ∈ A₀",
	},
		func(
			a *Argument,
			M field.FieldFact[on.M],
			K, k, A0, A1, A01 *Expr[Set[A]],
			t *Expr[A],
			inField, curve Fact,
		) {
			ops := a.TermAs[FieldOps[A]]("M")
			ring := a.TermAs[RingOps[A]]("field_ring(M)")
			functionRing := a.TermAs[RingOps[A]]("field_ring(restrict_field(M, K))")
			functionField := a.Have(
				"K is a field under M's operations",
				"field_on(restrict_field(M, K))",
				By(inField, field.SubfieldFieldOn.Read(M).At(K)))
			datum := a.Have(
				"read in K, the charts and the overlap are subrings, the "+
					"overlap holds both charts, the charts meet in k and t lies in A₀",
				"subring(field_ring(restrict_field(M, K)), A₀) ∧ "+
					"subring(field_ring(restrict_field(M, K)), A₁) ∧ "+
					"subring(field_ring(restrict_field(M, K)), A₀₁) ∧ "+
					"A₀ ⊆ A₀₁ ∧ "+
					"A₁ ⊆ A₀₁ ∧ "+
					"A₀ ∩ A₁ = k ∧ "+
					"t ∈ A₀",
				By(curve, CurveOverItsLine.Read(functionField).At(k, A0, A1, A01, t)))
			inM := a.Have(
				"a subring of K is a subring of M lying in K",
				"∀X:set(A). subring(field_ring(restrict_field(M, K)), X) ⇒ subring(field_ring(M), X) ∧ X ⊆ K",
				Derive(func(b *Argument) {
					X := b.FixAs[Set[A]]("X")
					inK := b.Assume()
					b.Show(
						"the two rings have M's operations, and K lies in M",
						BySets(
							inField,
							inK,
							comm_ring.SubringDef.At(ring, X),
							comm_ring.SubringDef.At(functionRing, X),
							field.SubfieldSubset.At(ops, K)))
				}))
			a.Show(
				"so each is a subring of M lying in K, and holds k = A₀ ∩ A₁",
				BySets(datum, inM.At(A0), inM.At(A1), inM.At(A01)))
		}),
})}

// CurveOverLineFirstChart — the first chart of a curve over the line read in
// the ambient field: the chart and the overlap are subrings lying in K, the
// chart holds k and t, a power of t carries the overlap into the chart, k[t] is
// a subring of M lying in the chart, the chart is free of finite rank over
// k[t], and K is its field of fractions. The subrings, K and k are
// CurveOverLineChartsInField; k is a subfield of K, so of M, and t lies in M,
// so k[t] is a subring; the rest are clauses of the curve read in K, which
// keeps M's operations, the overlap being the chart with t inverted.
var CurveOverLineFirstChart = curveOverLineFirstChartThm{family.Add(registry.ProofEntry{
	Name: "CurveOverLineFirstChart",
	Key:  "prop_fdcd9b6a7c0f1f29",
	Build: family.Theorem(Statement{
		Abbrev: Abbrev{
			{Name: "polynomials", Text: "polynomial_image(field_ring(M), k, t)"},
			{Name: "ambientRing", Text: "restrict_ring(field_ring(M), K)"},
		},
		Binders: "∀M:field_on(A). ∀K k A₀ A₁ A₀₁:set(A). ∀t:A.",
		Hypotheses: []string{
			"subfield(M, K)",
			"curve_over_line(restrict_field(M, K), k, t, A₀, A₁, A₀₁)",
		},
		Conclusion: "subring(field_ring(M), A₀) ∧ " +
			"subring(field_ring(M), A₀₁) ∧ " +
			"A₀ ⊆ K ∧ " +
			"A₀₁ ⊆ K ∧ " +
			"k ⊆ A₀ ∧ " +
			"A₀ ⊆ A₀₁ ∧ " +
			"t ∈ A₀ ∧ " +
			"(∀x:A. x ∈ A₀₁ ⇒ ∃n:num. monoid_pow(M.mul, M.one, t, n) * x ∈ A₀) ∧ " +
			"subring(field_ring(M), «polynomials») ∧ " +
			"«polynomials» ⊆ A₀ ∧ " +
			"(∃B:set(A). " +
			"    finite(B) ∧ " +
			"    module_basis(restrict_ring(field_ring(M), «polynomials»), " +
			"        restrict_module(regular_module(field_ring(M)), A₀), " +
			"        B)) ∧ " +
			"fraction_field_carrier(«ambientRing», A₀)",
	},
		func(
			a *Argument,
			M field.FieldFact[on.M],
			K, k, A0, A1, A01 *Expr[Set[A]],
			t *Expr[A],
			inField, curve Fact,
		) {
			ops := a.TermAs[FieldOps[A]]("M")
			overlapRing := a.TermAs[RingOps[A]]("restrict_ring(field_ring(M), A₀₁)")
			functionField := a.Have(
				"K is a field under M's operations",
				"field_on(restrict_field(M, K))",
				By(inField, field.SubfieldFieldOn.Read(M).At(K)))
			definition := a.Unfolded(curve, CurveOverLineDef)
			datum := a.Simplified(
				GroupPremises(curve, CurveOverItsLine.Read(functionField).At(k, A0, A1, A01, t)),
				Fwd(field.RestrictFieldRecords),
				Fwd(algebraic_element.RestrictFieldReadings))
			line := a.Conjuncts(
				a.Have(
					"read in M, the overlap holds the chart and is the chart with t "+
						"inverted, and the chart holds k[t] and is free of finite rank over it",
					"A₀ ⊆ A₀₁ ∧ "+
						"A₀₁ = ring_away(restrict_ring(field_ring(M), A₀₁), A₀, t) ∧ "+
						"«polynomials» ⊆ A₀ ∧ "+
						"(∃B:set(A). "+
						"    finite(B) ∧ "+
						"    module_basis(restrict_ring(field_ring(M), «polynomials»), "+
						"        restrict_module(regular_module(field_ring(M)), A₀), "+
						"        B))",
					By(datum)),
				"the overlap holds the chart",
				"the overlap is the chart with t inverted",
				"the chart holds k[t]",
				"the chart is free of finite rank over k[t]")
			clears := a.Have(
				"so a power of t carries each member of the overlap into the chart",
				"∀x:A. x ∈ A₀₁ ⇒ ∃n:num. monoid_pow(M.mul, M.one, t, n) * x ∈ A₀",
				a.ForEach(func(x *Expr[A]) Action {
					return By(line[1], ring_away.RingAwayMember.At(overlapRing, A0, t, x))
				}))
			tIn := a.Have(
				"t lies in K, so in M",
				"t ∈ M.carrier",
				BySets(inField, definition, field.SubfieldSubset.At(ops, K)))
			polynomialRing := a.Have(
				"k is a subfield of K, so of M, and k[t] is a subring of M",
				"subring(field_ring(M), «polynomials»)",
				By(
					inField,
					definition,
					field.SubfieldTrans.At(ops, K, k),
					algebraic_element.PolynomialImageRing.Read(M).At(k, a.MemberOf[on.M](t, tIn))))
			fractions := a.Have(
				"K is the field of fractions of the chart, M's ring on K being the ring of K",
				"fraction_field_carrier(«ambientRing», A₀)",
				By(definition, field.RestrictFieldRing.At(ops, K)))
			a.Show(
				"the charts read in M give the subrings, K and k, and the rest is in hand",
				By(
					inField,
					curve,
					line[0],
					line[2],
					line[3],
					clears,
					polynomialRing,
					fractions,
					CurveOverLineChartsInField.Read(M).At(K, k, A0, A1, A01, t)))
		}),
})}
