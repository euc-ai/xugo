// ambient.go — a smooth curve read inside a larger field. A smooth curve is
// stated over its own function field (scheme/smooth_curve); a constant
// extension compares subfields K ⊆ K' of one field M, so it reads those
// statements at restrict_field(M, K). That field keeps M's operations and its
// ring is M's ring restricted to K: InAmbient is that reading as one rewrite. A
// subring of K is a subring of M, which is no rewrite, so what is read of the
// curve is stated in M once: CurveChartsInField for its charts and overlap, and
// SmoothCurveRegular for its function field, regular over the constants in M.
// A curve over the line is read in M by algebraic_curve's
// CurveOverLineChartsInField and CurveOverLineFirstChart.

package curve_constant_extension

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/function_field"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_away"
	"github.com/euc-ai/xugo/library/proofs/scheme/algebraic_curve"
	"github.com/euc-ai/xugo/library/proofs/scheme/smooth_curve"
	"github.com/euc-ai/xugo/library/registry"
)

// InAmbient — read in M a statement at restrict_field(M, K): the ring of that
// field is M's ring restricted to K, and a further restriction forgets K. M's
// operations need no rule, a law read at the fact field_on(restrict_field(M, K))
// stating them already. A statement about that ring itself keeps K as its
// carrier, as in subring(«ambientRing», A₀).
var InAmbient = RuleSet(
	Rev(field.RestrictFieldRing),
	Fwd(module_record.RestrictRingTwice),
	Fwd(module_record.RegularModuleRestrict),
	Fwd(module_record.RestrictModuleTwice))

// CurveChartsInField — the charts of a smooth curve over K read in M: the
// constants are a subfield of M lying in A₀, the charts are subrings of M, and
// the overlap is A₀ with t inverted, inside itself and inside M, the powers of t
// lying in A₀ and inverting those of its inverse in the overlap; read from its
// other chart, the curve is a curve in the inverse of t under M's operations. K
// lies in M, so a subring of K is one of M; the rest is
// smooth_curve.ChartSubring, smooth_curve.ChartOverlap and
// smooth_curve.SmoothCurveSwap at K, whose operations are M's.
var CurveChartsInField = curveChartsInFieldThm{family.Add(registry.ProofEntry{
	Name: "CurveChartsInField",
	Key:  "prop_c0ef2f5e42dc20f0",
	Build: family.Theorem(Statement{
		Binders:    "∀M:field_on(A). ∀K k A₀ A₁ A₀₁:set(A). ∀t:A.",
		Hypotheses: []string{"subfield(M, K)", "«ambientCurve»"},
		Conclusion: "subfield(M, k) ∧ " +
			"k ⊆ A₀ ∧ " +
			"subring(field_ring(M), A₀) ∧ " +
			"subring(field_ring(M), A₀₁) ∧ " +
			"comm_ring_on(«overlap») ∧ " +
			"A₀ ⊆ A₀₁ ∧ " +
			"t ∈ A₀ ∧ " +
			"t ≠ M.zero ∧ " +
			"M.inv(t) ∈ A₀₁ ∧ " +
			"t * M.inv(t) = M.one ∧ " +
			"A₀₁ = ring_away(«overlap», A₀, t) ∧ " +
			"A₀₁ = ring_away(field_ring(M), A₀, t) ∧ " +
			"(∀j:num. «tPow»(j) ∈ A₀ ∧ «sPow»(j) ∈ A₀₁ ∧ «tPow»(j) * «sPow»(j) = M.one) ∧ " +
			"smooth_finite_curve(restrict_field(M, K), k, M.inv(t), A₁, A₀, A₀₁)",
		Abbrev: Abbrev{
			{Name: "overlap", Text: "«scalars»(A₀₁)"},
			{Name: "tPow", Text: "λj:num. monoid_pow(M.mul, M.one, t, j)"},
			{Name: "sPow", Text: "λj:num. monoid_pow(M.mul, M.one, M.inv(t), j)"},
		},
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
			functionRing := a.TermAs[RingOps[A]]("«ambientRing»")
			inverse := a.TermAs[A]("M.inv(t)")
			functionField := a.Have(
				"K is a field under M's operations",
				"field_on(restrict_field(M, K))",
				By(inField, field.SubfieldFieldOn.Read(M).At(K)))
			overLine := a.Have(
				"the curve lies over the line of t",
				"curve_over_line(restrict_field(M, K), k, t, A₀, A₁, A₀₁)",
				By(curve, smooth_curve.SmoothCurveOverLine.Read(functionField).At(k, A0, A1, A01, t)))
			chart := a.Simplified(
				GroupPremises(overLine, smooth_curve.ChartSubring.Read(functionField).At(k, A0, A1, A01, t)),
				InAmbient)
			lattice := a.Simplified(
				GroupPremises(overLine, algebraic_curve.CurveLatticeData.Read(functionField).At(k, A0, A1, A01, t)))
			overlap := a.Simplified(
				GroupPremises(lattice, smooth_curve.ChartOverlap.Read(functionField).At(A0, A1, A01, t)),
				InAmbient)
			inCarrier := a.Have(
				"the chart and the overlap lie in K, inside M",
				"A₀ ⊆ M.carrier ∧ A₀₁ ⊆ M.carrier",
				BySets(
					inField,
					overlap,
					comm_ring.SubringSubset.At(functionRing, A01),
					field.SubfieldSubset.At(ops, K)))
			rings := a.Have(
				"under M's operations, which are K's, the chart and the overlap are rings",
				"comm_ring_on(«scalars»(A₀)) ∧ comm_ring_on(«overlap»)",
				By(
					a.Simplified(
						GroupPremises(overLine, smooth_curve.ChartCommRing.Read(functionField).At(k, A0, A1, A01, t)),
						InAmbient),
					a.Simplified(
						GroupPremises(overLine, smooth_curve.OverlapCommRing.Read(functionField).At(k, A0, A1, A01, t)),
						InAmbient)))
			subrings := a.Have(
				"so they are subrings of M",
				"subring(field_ring(M), A₀) ∧ subring(field_ring(M), A₀₁)",
				By(
					inCarrier,
					rings,
					comm_ring.SubringRingOn.Read(field.RingOn.Read(M)).At(A0),
					comm_ring.SubringRingOn.Read(field.RingOn.Read(M)).At(A01)))
			coordinateIn := a.Have(
				"t lies in the overlap",
				"t ∈ A₀₁",
				BySets(overlap))
			away := a.Have(
				"inverting t inside the overlap and inside M give one ring",
				"ring_away(«overlap», A₀, t) = ring_away(field_ring(M), A₀, t)",
				By(
					subrings,
					coordinateIn,
					overlap,
					field.RingOn.Read(M),
					ring_away.RingAwayInSubring.At(ring, A01, A0, t, inverse)))
			swapped := a.Have(
				"read from its other chart, the curve is a curve in the inverse of t",
				"smooth_finite_curve(restrict_field(M, K), k, M.inv(t), A₁, A₀, A₀₁)",
				By(curve, smooth_curve.SmoothCurveSwap.Read(functionField).At(k, A0, A1, A01, t)))
			a.Show(
				"a subfield of K is a subfield of M, and the clauses stand",
				By(inField, chart, overlap, rings, subrings, away, swapped, field.SubfieldTrans.At(ops, K, k)))
		}),
})}

// SmoothCurveRegular — the function field of a smooth curve is regular over
// its constants read in any field holding it, the constants lie in it, and so
// does the coordinate: inside K the regularity is that of a curve with normal
// charts over a finite field, and it carries up through K ⊆ M.
var SmoothCurveRegular = smoothCurveRegularThm{family.Add(registry.ProofEntry{
	Name: "SmoothCurveRegular",
	Key:  "prop_9877f1ec804e9a8a",
	Build: family.Theorem(Statement{
		Binders:    "∀M:field_on(A). ∀K k A₀ A₁ A₀₁:set(A). ∀t:A.",
		Hypotheses: []string{"subfield(M, K)", "«ambientCurve»"},
		Conclusion: "regular_function_field(M, k, K) ∧ k ⊆ K ∧ t ∈ K",
	},
		func(
			a *Argument,
			M field.FieldFact[on.M],
			K, k, A0, A1, A01 *Expr[Set[A]],
			t *Expr[A],
			inField, curve Fact,
		) {
			ambient := a.TermAs[FieldOps[A]]("M")
			functionField := a.TermAs[FieldOps[A]]("restrict_field(M, K)")
			functionFieldOn := a.Have(
				"K is a field under M's operations",
				"field_on(restrict_field(M, K))",
				By(inField, field.SubfieldFieldOn.Read(M).At(K)))
			smooth := a.Unfolded(curve, smooth_curve.SmoothFiniteFieldCurveDef)
			regularInK := a.Have(
				"the charts are normal over the finite field k, so K is regular over k",
				"regular_function_field(restrict_field(M, K), k, K)",
				By(smooth, smooth_curve.NormalChartsRegular.Read(functionFieldOn).At(k, A0, A1, A01, t)))
			a.Show(
				"regularity over K carries up to M, and its clause k ⊆ K and the curve's t ∈ K stand",
				By(
					inField,
					regularInK,
					smooth,
					function_field.RegularFunctionFieldInAmbient.Read(M).At(k, K),
					function_field.RegularFunctionFieldDef.At(ambient, k, K),
					algebraic_curve.CurveOverLineDef.At(functionField, k, t, A0, A1, A01)))
		}),
})}
