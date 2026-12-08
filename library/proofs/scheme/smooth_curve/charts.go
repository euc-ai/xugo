package smooth_curve

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_element"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/constant_field_extension"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/function_field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/residue_points"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/submodule"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/fractional_ideal"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ideal_factorization"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/integral_element"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_away"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_ideal"
	"github.com/euc-ai/xugo/library/proofs/scheme/algebraic_curve"
	"github.com/euc-ai/xugo/library/proofs/scheme/invertible_lattice_pair"
	"github.com/euc-ai/xugo/library/proofs/scheme/lattice_pair"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/registry"
)

// SmoothCurveSwap — a smooth curve read from its other chart: the coordinate
// inverted and the charts exchanged, it is the same smooth curve. CurveSwap
// exchanges the curve datum, the two normality clauses trade places, and the
// rest names no chart.
var SmoothCurveSwap = smoothCurveSwapThm{family.Add(registry.ProofEntry{
	Name: "SmoothCurveSwap",
	Key:  "prop_5b493bb70b6a987e",
	Build: family.Theorem(Statement{
		Binders:    "∀L:field_on(A). ∀k A₀ A₁ A₀₁:set(A). ∀t:A.",
		Hypotheses: []string{"«scCurve»"},
		Conclusion: "smooth_finite_curve(L, k, L.inv(t), A₁, A₀, A₀₁)",
	},
		func(a *Argument, L field.FieldFact[on.L], k, A0, A1, A01 *Expr[Set[A]], t *Expr[A], curve Fact) {
			a.Show(
				"the curve swaps its charts, and with them the two normality clauses",
				Simp(Fwd(SmoothFiniteFieldCurveDef)),
				By(
					curve,
					SmoothCurveOverLine.Read(L).At(k, A0, A1, A01, t),
					SmoothCurveFiniteConstants.Read(curve),
					SmoothCurveChartZeroNormal.Read(curve),
					SmoothCurveChartOneNormal.Read(curve),
					algebraic_curve.CurveSwap.Read(L).At(k, A0, A1, A01, t)))
		}),
})}

// SmoothCurveOverLine — what a smooth curve over L gives first: its charts make
// a curve over the line of t.
var SmoothCurveOverLine = smoothCurveOverLineThm{family.Add(registry.ProofEntry{
	Name: "SmoothCurveOverLine",
	Key:  "prop_d71cc3819dbeec1c",
	Build: family.Theorem(Statement{
		Binders:    "∀L:field_on(A). ∀k A₀ A₁ A₀₁:set(A). ∀t:A.",
		Hypotheses: []string{"«scCurve»"},
		Conclusion: "curve_over_line(L, k, t, A₀, A₁, A₀₁)",
	},
		func(a *Argument, L field.FieldFact[on.L], k, A0, A1, A01 *Expr[Set[A]], t *Expr[A], curve Fact) {
			a.Show(
				"the curve is a clause of the smooth curve",
				By(a.Unfolded(curve, SmoothFiniteFieldCurveDef)))
		}),
})}

// SmoothCurveFiniteConstants — the constants k of a smooth curve are finite.
var SmoothCurveFiniteConstants = smoothCurveFiniteConstantsThm{family.Add(registry.ProofEntry{
	Name:  "SmoothCurveFiniteConstants",
	Key:   "prop_a0507d8c2cb20b17",
	Build: SmoothFiniteFieldCurveDef.Entry().Conjunct("finite(k)"),
})}

// SmoothCurveChartZeroNormal — the chart A₀ of a smooth curve is integrally
// closed in its function field.
var SmoothCurveChartZeroNormal = smoothCurveChartZeroNormalThm{family.Add(registry.ProofEntry{
	Name: "SmoothCurveChartZeroNormal",
	Key:  "prop_665337129f6890c6",
	Build: SmoothFiniteFieldCurveDef.Entry().Conjunct(
		"integrally_closed_in(restrict_ring(field_ring(R), A₀), R.carrier)"),
})}

// SmoothCurveChartOneNormal — the chart A₁ of a smooth curve is integrally
// closed in its function field.
var SmoothCurveChartOneNormal = smoothCurveChartOneNormalThm{family.Add(registry.ProofEntry{
	Name: "SmoothCurveChartOneNormal",
	Key:  "prop_b0ff6e31c288a385",
	Build: SmoothFiniteFieldCurveDef.Entry().Conjunct(
		"integrally_closed_in(restrict_ring(field_ring(R), A₁), R.carrier)"),
})}

// ChartCommRing — a chart of a curve over the line is a ring under L's
// operations: it is a subring of L.
var ChartCommRing = chartCommRingThm{family.Add(registry.ProofEntry{
	Name: "ChartCommRing",
	Key:  "prop_a75c329ab1132c3a",
	Build: family.Theorem(Statement{
		Binders:    "∀L:field_on(A). ∀k A₀ A₁ A₀₁:set(A). ∀t:A.",
		Hypotheses: []string{"curve_over_line(L, k, t, A₀, A₁, A₀₁)"},
		Conclusion: "comm_ring_on(restrict_ring(field_ring(L), A₀))",
	},
		func(a *Argument, L field.FieldFact[on.L], k, A0, A1, A01 *Expr[Set[A]], t *Expr[A], curve Fact) {
			a.Show(
				"as a subring of L, the chart is a ring",
				By(
					curve,
					algebraic_curve.CurveOverItsLine.Read(L).At(k, A0, A1, A01, t),
					comm_ring.SubringRingOn.Read(field.RingOn.Read(L)).At(A0)))
		}),
})}

// OverlapCommRing — the overlap of a curve over the line is a ring under L's
// operations: it is a subring of L.
var OverlapCommRing = overlapCommRingThm{family.Add(registry.ProofEntry{
	Name: "OverlapCommRing",
	Key:  "prop_257332edd8c0ea7c",
	Build: family.Theorem(Statement{
		Binders:    "∀L:field_on(A). ∀k A₀ A₁ A₀₁:set(A). ∀t:A.",
		Hypotheses: []string{"curve_over_line(L, k, t, A₀, A₁, A₀₁)"},
		Conclusion: "comm_ring_on(restrict_ring(field_ring(L), A₀₁))",
	},
		func(a *Argument, L field.FieldFact[on.L], k, A0, A1, A01 *Expr[Set[A]], t *Expr[A], curve Fact) {
			a.Show(
				"as a subring of L, the overlap is a ring",
				By(
					curve,
					algebraic_curve.CurveOverItsLine.Read(L).At(k, A0, A1, A01, t),
					comm_ring.SubringRingOn.Read(field.RingOn.Read(L)).At(A01)))
		}),
})}

// ChartOverlap — a biaffine triple inside L, read from its chart A₀: the
// overlap is a subring of L above A₀, which holds t; the overlap holds the
// inverse of t and is A₀ with t inverted, inside itself and inside L; the
// powers of t lie in A₀ and invert the powers of its inverse in the overlap.
var ChartOverlap = chartOverlapThm{family.Add(registry.ProofEntry{
	Name: "ChartOverlap",
	Key:  "prop_72431e5418d89b6",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀A₀ A₁ A₀₁:set(A). ∀t:A.",
		Hypotheses: []string{
			"A₀₁ ⊆ L.carrier",
			"biaffine(«overlap», A₀, A₁, t, L.inv(t))",
		},
		Conclusion: "subring(field_ring(L), A₀₁) ∧ " +
			"A₀ ⊆ A₀₁ ∧ " +
			"t ∈ A₀ ∧ " +
			"t ≠ L.zero ∧ " +
			"L.inv(t) ∈ A₀₁ ∧ " +
			"t * L.inv(t) = L.one ∧ " +
			"A₀₁ = ring_away(«overlap», A₀, t) ∧ " +
			"A₀₁ = ring_away(field_ring(L), A₀, t) ∧ " +
			"(∀j:num. «tPow»(j) ∈ A₀ ∧ «sPow»(j) ∈ A₀₁ ∧ «tPow»(j) * «sPow»(j) = L.one)",
		Abbrev: Abbrev{
			{Name: "tPow", Text: "λj:num. monoid_pow(L.mul, L.one, t, j)"},
			{Name: "sPow", Text: "λj:num. monoid_pow(L.mul, L.one, L.inv(t), j)"},
		},
	},
		func(
			a *Argument,
			L field.FieldFact[on.L],
			A0, A1, A01 *Expr[Set[A]],
			t *Expr[A],
			inField, biaffine Fact,
		) {
			ring := a.TermAs[RingOps[A]]("field_ring(L)")
			inverse := a.TermAs[A]("L.inv(t)")
			rings := a.Conjuncts(
				GroupPremises(
					inField, biaffine, invertible_lattice_pair.ChartRingsInField.Read(L).At(A0, A1, A01, t)),
				"the chart lies in the overlap",
				"and so does the other chart",
				"the overlap is a subring of L",
				"and so is the chart",
				"and so is the other chart")
			datum := a.Conjuncts(
				a.Unfolded(biaffine, lattice_pair.BiaffineDef),
				"the overlap is a ring under L's operations",
				"the chart is a subring of the overlap",
				"and so is the other chart",
				"the chart holds t",
				"the other chart holds the inverse of t",
				"t and its inverse multiply to one",
				"the overlap is the chart with t inverted",
				"and the other chart with the inverse inverted")
			overlapRing := datum[0]
			chartRing := a.Have(
				"the chart is a ring under L's operations, as a subring of L",
				"comm_ring_on(«chart»)",
				By(rings[3], comm_ring.SubringRingOn.Read(field.RingOn.Read(L)).At(A0)))
			members := a.Have(
				"t and its inverse lie in the overlap, and so in L",
				"t ∈ A₀₁ ∧ L.inv(t) ∈ A₀₁ ∧ t ∈ L.carrier ∧ L.inv(t) ∈ L.carrier",
				BySets(inField, rings[0], rings[1], datum[3], datum[4]))
			nonzero := a.Have(
				"t has an inverse, so it is not zero",
				"t ≠ L.zero",
				ByArith(L, members, datum[5]))
			powers := a.Have(
				"the powers of t lie in A₀, those of its inverse in the overlap, and the two invert each other",
				"∀j:num. «tPow»(j) ∈ A₀ ∧ «sPow»(j) ∈ A₀₁ ∧ «tPow»(j) * «sPow»(j) = L.one",
				a.ForEach(func(j *Expr[Nat]) Action {
					return By(
						overlapRing,
						datum[3],
						datum[5],
						members,
						comm_monoid.PowIn.Read(comm_ring.MulMonoidOn.Read(chartRing)).AsFact().At(t, j),
						comm_monoid.PowIn.Read(comm_ring.MulMonoidOn.Read(overlapRing)).AsFact().At(inverse, j),
						comm_monoid.PowInverseOn.Read(comm_ring.MulMonoidOn.Read(overlapRing)).AsFact().At(t, inverse, j))
				}))
			a.Show(
				"inverting t inside the overlap and inside L give one ring, the overlap holding t and its inverse",
				By(
					members,
					nonzero,
					rings[0],
					rings[2],
					datum[3],
					datum[5],
					datum[6],
					powers,
					field.RingOn.Read(L),
					ring_away.RingAwayInSubring.At(ring, A01, A0, t, inverse)))
		}),
})}

// OverlapPowerUnit — a power of t is a unit of the overlap of a biaffine
// triple inside L: it lies there with the same power of the inverse of t,
// and that power takes its multiple of an element of the overlap back to the
// element.
var OverlapPowerUnit = overlapPowerUnitThm{family.Add(registry.ProofEntry{
	Name: "OverlapPowerUnit",
	Key:  "prop_9a52af9014fadfe3",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀A₀ A₁ A₀₁:set(A). ∀t:A. ∀j:num. ∀z:A.",
		Hypotheses: []string{
			"A₀₁ ⊆ L.carrier",
			"biaffine(«overlap», A₀, A₁, t, L.inv(t))",
			"z ∈ A₀₁",
		},
		Conclusion: "«tPow»(j) ∈ A₀₁ ∧ «sPow»(j) ∈ A₀₁ ∧ z = «sPow»(j) * («tPow»(j) * z)",
		Abbrev: Abbrev{
			{Name: "tPow", Text: "λj:num. monoid_pow(L.mul, L.one, t, j)"},
			{Name: "sPow", Text: "λj:num. monoid_pow(L.mul, L.one, L.inv(t), j)"},
		},
	},
		func(
			a *Argument,
			L field.FieldFact[on.L],
			A0, A1, A01 *Expr[Set[A]],
			t *Expr[A],
			j *Expr[Nat],
			z *Expr[A],
			inField, biaffine, inOverlap Fact,
		) {
			datum := a.Conjuncts(
				GroupPremises(inField, biaffine, ChartOverlap.Read(L).At(A0, A1, A01, t)),
				"the overlap is a subring of L",
				"it contains the chart",
				"the chart holds t",
				"t is nonzero",
				"the overlap holds the inverse of t",
				"they multiply to one",
				"the overlap is the chart with t inverted, inside itself",
				"and inside L",
				"the powers of t and of its inverse")
			overlapRing := a.Have(
				"the overlap is a ring",
				"comm_ring_on(«overlap»)",
				By(biaffine, lattice_pair.BiaffineDef))
			unit := a.Conjuncts(
				datum[8].At(j),
				"the power of t lies in the chart",
				"the power of the inverse lies in the overlap",
				"the two invert each other")
			powerIn := a.Have(
				"so the power of t lies in the overlap",
				"«tPow»(j) ∈ A₀₁",
				BySets(unit[0], datum[1]))
			restored := a.Have(
				"multiplying by the inverse power restores z",
				"z = «sPow»(j) * («tPow»(j) * z)",
				ByArith(overlapRing, Scaled(z, unit[2]), inOverlap, powerIn, unit[1]))
			a.Show(
				"so the power lies in the overlap, with the inverse power undoing it",
				By(powerIn, unit[1], restored))
		}),
})}

// BiaffineFieldSwap — a biaffine triple inside L read from its other chart:
// the charts exchanged, at the inverse of t, whose own inverse is t again.
var BiaffineFieldSwap = biaffineFieldSwapThm{family.Add(registry.ProofEntry{
	Name: "BiaffineFieldSwap",
	Key:  "prop_8a45f77403c45a96",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀A₀ A₁ A₀₁:set(A). ∀t:A.",
		Hypotheses: []string{
			"A₀₁ ⊆ L.carrier",
			"biaffine(«overlap», A₀, A₁, t, L.inv(t))",
		},
		Conclusion: "biaffine(«overlap», A₁, A₀, L.inv(t), L.inv(L.inv(t)))",
	},
		func(
			a *Argument,
			L field.FieldFact[on.L],
			A0, A1, A01 *Expr[Set[A]],
			t *Expr[A],
			inField, biaffine Fact,
		) {
			rings := a.Conjuncts(
				GroupPremises(
					inField, biaffine, invertible_lattice_pair.ChartRingsInField.Read(L).At(A0, A1, A01, t)),
				"the chart lies in the overlap",
				"and so does the other chart",
				"the overlap is a subring of L",
				"and so is the chart",
				"and so is the other chart")
			tm := a.MemberOf[on.L](t, a.Have(
				"t lies in L, through the chart and the overlap",
				"t ∈ L.carrier",
				BySets(inField, rings[0], a.Unfolded(biaffine, lattice_pair.BiaffineDef))))
			involution := a.Have(
				"inverting twice returns t",
				"L.inv(L.inv(t)) = t",
				By(field.InvInvOn.Read(L).At(tm)))
			a.Show(
				"the charts exchanged, with the inverse of t and t exchanged, are again a biaffine datum",
				involution.Rw(),
				By(
					biaffine,
					lattice_pair.BiaffineSwap.At(
						a.TermAs[RingOps[A]]("«overlap»"), A0, A1, t, a.TermAs[A]("L.inv(t)"))))
		}),
})}

// ChartSubring — a chart of a curve over the line: the constants are a
// subfield of L lying in the chart, and the chart is a subring of L. Each is
// a clause of the curve over the line.
var ChartSubring = chartSubringThm{family.Add(registry.ProofEntry{
	Name: "ChartSubring",
	Key:  "prop_f2efcc32af6d7574",
	Build: family.Theorem(Statement{
		Binders:    "∀L:field_on(A). ∀k A₀ A₁ A₀₁:set(A). ∀t:A.",
		Hypotheses: []string{"curve_over_line(L, k, t, A₀, A₁, A₀₁)"},
		Conclusion: "subfield(L, k) ∧ k ⊆ A₀ ∧ subring(field_ring(L), A₀)",
		Abbrev: Abbrev{
			{Name: "polynomials", Text: "polynomial_image(field_ring(L), k, t)"},
		},
	},
		func(a *Argument, L field.FieldFact[on.L], k, A0, A1, A01 *Expr[Set[A]], t *Expr[A], curve Fact) {
			line := a.Have(
				"the constants are a subfield inside the polynomials, inside the chart, a subring of L",
				"subfield(L, k) ∧ subring(field_ring(L), A₀) ∧ k ⊆ «polynomials» ∧ «polynomials» ⊆ A₀",
				By(curve, algebraic_curve.CurveOverItsLine.Read(L).At(k, A0, A1, A01, t)))
			a.Show(
				"the constants lie in the polynomials, which lie in the chart",
				BySets(line))
		}),
})}

// NormalChartsRegular — a curve over the projective line over a finite field
// k whose two charts are integrally closed in L has a function field regular
// over k. L is finite over k(t), so it is regular over its field of constants,
// the elements of L algebraic over k. Such an element is integral over k,
// which both charts hold, so it lies in either chart, and the charts meet in
// k: the constants are k itself.
var NormalChartsRegular = normalChartsRegularThm{family.Add(registry.ProofEntry{
	Name: "NormalChartsRegular",
	Key:  "prop_c4e1c637a01ea498",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀k A₀ A₁ A₀₁:set(A). ∀t:A.",
		Hypotheses: []string{
			"curve_over_line(L, k, t, A₀, A₁, A₀₁)",
			"finite(k)",
			"integrally_closed_in(restrict_ring(field_ring(L), A₀), L.carrier)",
			"integrally_closed_in(restrict_ring(field_ring(L), A₁), L.carrier)",
		},
		Conclusion: "regular_function_field(L, k, L.carrier)",
		Abbrev: Abbrev{
			{Name: "constants", Text: "{x:A | x ∈ L.carrier ∧ algebraic_over(L, k, x)}"},
		},
	}, func(
		a *Argument,
		L field.FieldFact[on.L],
		k, A0, A1, A01 *Expr[Set[A]],
		t *Expr[A],
		curve, finiteK, normalZero, normalOne Fact,
	) {
		ops := a.TermAs[FieldOps[A]]("L")
		ring := a.TermAs[RingOps[A]]("field_ring(L)")
		chartZero := a.TermAs[RingOps[A]]("restrict_ring(field_ring(L), A₀)")
		chartOne := a.TermAs[RingOps[A]]("restrict_ring(field_ring(L), A₁)")
		carrier := a.TermAs[Set[A]]("L.carrier")
		datum := a.Have(
			"k is a subfield of L, t lies in L and is transcendental over k, and the charts meet in k",
			"subfield(L, k) ∧ t ∈ L.carrier ∧ ¬algebraic_over(L, k, t) ∧ A₀ ∩ A₁ = k",
			By(curve, algebraic_curve.CurveOverItsLine.Read(L).At(k, A0, A1, A01, t)))
		inCharts := a.Have(
			"so k lies in both charts",
			"k ⊆ A₀ ∧ k ⊆ A₁",
			BySets(datum))
		exact := a.Have(
			"an element of L algebraic over k lies in k",
			"∀x:A. x ∈ L.carrier ∧ algebraic_over(L, k, x) ⇒ x ∈ k",
			Derive(func(b *Argument) {
				x := b.FixAs[A]("x")
				given := b.Conjuncts(
					b.Assume(),
					"x lies in L",
					"x is algebraic over k")
				xm := b.MemberOf[on.L](x, given[0])
				integral := b.Have(
					"x, algebraic over k, is integral over k",
					"integral_over(restrict_ring(field_ring(L), k), x)",
					By(datum, given[1], integral_element.AlgebraicIntegral.Read(L).At(k, xm)))
				inBoth := b.Have(
					"so x is integral over either chart, which holds k, "+
						"and lies in it, the chart being integrally closed in L",
					"x ∈ A₀ ∧ x ∈ A₁",
					By(
						integral,
						given[0],
						inCharts,
						normalZero,
						normalOne,
						integral_element.IntegralOverMono.At(ring, k, A0, x),
						integral_element.IntegralOverMono.At(ring, k, A1, x),
						integral_element.IntegrallyClosedDef.At(chartZero, carrier),
						integral_element.IntegrallyClosedDef.At(chartOne, carrier)))
				b.Show(
					"x lies in the meet of the charts, which is k",
					BySets(inBoth, datum))
			}))
		constants := a.Have(
			"the constants of L over k are k itself: an element of k is algebraic over k and lies in L",
			"«constants» = k",
			BySets(exact, datum, algebraic_element.MemberAlgebraic.Read(L), field.SubfieldSubset.At(ops, k)))
		regular := a.Have(
			"L is finite over k(t), so it is regular over its field of constants",
			"regular_function_field(L, «constants», L.carrier)",
			By(
				datum,
				curve,
				finiteK,
				field.CarrierSubfield.Read(L),
				field.SubfieldSubset.At(ops, k),
				algebraic_curve.FiniteOverRationalFunctions.Read(L).At(k, A0, A1, A01, t),
				function_field.ExactConstantFieldFinite.Read(L).At(k, carrier, t)))
		a.Show(
			"and those constants are k",
			By(constants, regular))
	}),
})}

// ChartIdealFiniteQuotient — a nonzero ideal of a chart of a smooth curve has
// finite colength over the constants and finitely many cosets: the colength is
// finite on any curve over the line, and over the finite field k a quotient of
// dimension d has q^d elements.
var ChartIdealFiniteQuotient = chartIdealFiniteQuotientThm{family.Add(registry.ProofEntry{
	Name: "ChartIdealFiniteQuotient",
	Key:  "prop_30dc3441d802901b",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀k A₀ A₁ A₀₁:set(A). ∀t:A. ∀H:set(A).",
		Hypotheses: []string{
			"«scCurve»",
			"ring_ideal(«chart», H)",
			"H ≠ {L.zero}",
		},
		Conclusion: "finite_dimensional(«scalars», quotient_module(«chartVectors», H)) ∧ " +
			"finite(left_cosets(L.add, A₀, H))",
		Abbrev: Abbrev{
			{Name: "scalars", Text: "restrict_ring(field_ring(L), k)"},
			{Name: "vectors", Text: "regular_module(field_ring(L))"},
			{Name: "chartVectors", Text: "restrict_module(«vectors», A₀)"},
		},
	},
		func(
			a *Argument,
			L field.FieldFact[on.L],
			k, A0, A1, A01 *Expr[Set[A]],
			t *Expr[A],
			H *Expr[Set[A]],
			curve, ideal, nonzero Fact,
		) {
			overLine := a.Have(
				"the curve lies over the line of t",
				"curve_over_line(L, k, t, A₀, A₁, A₀₁)",
				By(curve, SmoothCurveOverLine.Read(L).At(k, A0, A1, A01, t)))
			read := a.Conjuncts(
				GroupPremises(overLine, ChartSubring.Read(L).At(k, A0, A1, A01, t)),
				"the constants are a subfield of L",
				"the constants lie in the chart",
				"the chart is a subring of L")
			constants, kInChart, subring := read[0], read[1], read[2]
			quotient := a.Have(
				"a nonzero ideal of a chart of a curve over the line has finite colength over k",
				"finite_dimensional(«scalars», quotient_module(«chartVectors», H))",
				By(
					overLine,
					ideal,
					nonzero,
					algebraic_curve.NonzeroIdealFiniteColength.Read(L).At(k, A0, A1, A01, t, H)))
			a.Show(
				"over the finite field k, finite colength means finitely many cosets",
				By(
					quotient,
					constants,
					SmoothCurveFiniteConstants.Read(curve),
					subring,
					kInChart,
					ideal,
					residue_points.ColengthCosetCount.Read(L).At(k, A0, H),
					cardinality.HasSizeDef))
		}),
})}

// ChartMaximalNonzero — the zero ideal is not maximal in a chart of a curve
// over the line: were it maximal, the nonzero coordinate t would be a unit of
// A₀, so its inverse would lie in both charts, hence in the constants, and the
// inverse coordinate would be algebraic.
var ChartMaximalNonzero = chartMaximalNonzeroThm{family.Add(registry.ProofEntry{
	Name: "ChartMaximalNonzero",
	Key:  "prop_923ced357195127e",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀k A₀ A₁ A₀₁:set(A). ∀t:A. ∀m:set(A).",
		Hypotheses: []string{
			"curve_over_line(L, k, t, A₀, A₁, A₀₁)",
			"maximal_ideal(restrict_ring(field_ring(L), A₀), m)",
		},
		Conclusion: "m ≠ {L.zero}",
	},
		func(
			a *Argument,
			L field.FieldFact[on.L],
			k, A0, A1, A01 *Expr[Set[A]],
			t *Expr[A],
			m *Expr[Set[A]],
			curve, maximal Fact,
		) {
			ring := a.TermAs[RingOps[A]]("field_ring(L)")
			inverse := a.TermAs[A]("L.inv(t)")
			line := a.Have(
				"t is a nonzero element of the subring A₀ whose inverse "+
					"lies in A₁ and is transcendental over A₀ ∩ A₁ = k",
				"subfield(L, k) ∧ "+
					"t ∈ A₀ ∧ "+
					"t ≠ L.zero ∧ "+
					"L.inv(t) ∈ A₁ ∧ "+
					"A₀ ∩ A₁ = k ∧ "+
					"¬algebraic_over(L, k, L.inv(t)) ∧ "+
					"subring(field_ring(L), A₀)",
				By(curve, algebraic_curve.CurveOverItsLine.Read(L).At(k, A0, A1, A01, t)))
			chartRing := a.Have(
				"the chart is a ring under L's operations",
				"comm_ring_on(restrict_ring(field_ring(L), A₀))",
				By(curve, ChartCommRing.Read(L).At(k, A0, A1, A01, t)))
			zero := a.SupposeNot()
			outside := a.Have(
				"t is outside the zero ideal",
				"t ∉ m",
				BySets(zero, line))
			v, unitModulo := a.ObtainAs[A](
				"a maximal ideal inverts what lies outside it",
				"∃v:A. v ∈ A₀ ∧ v * t - L.one ∈ m",
				By(maximal, line, outside, At(ring_ideal.MaximalUnitModulo.Read(chartRing), m, t)))
			vanishing := a.Have(
				"modulo the zero ideal, v * t - 1 is zero",
				"v * t - L.one = L.zero",
				BySets(unitModulo, zero))
			unit := a.Have(
				"so v inverts t in the chart",
				"v * t = L.one",
				ByArith(chartRing, unitModulo, vanishing, line))
			identified := a.Have(
				"so v is the inverse of t in L",
				"L.inv(t) = v",
				By(
					unit,
					unitModulo,
					line,
					comm_ring.SubringSubset.At(ring, A0),
					At(field.InvLeftUniqueOn.Read(L), v, t),
					set_basic.SubsetDef))
			constant := a.Have(
				"so the inverse of t lies in both charts, hence in the constants",
				"L.inv(t) ∈ k",
				BySets(identified, unitModulo, line))
			a.Show(
				"a constant is algebraic, and the inverse coordinate is not",
				By(constant, line, algebraic_element.MemberAlgebraic.Read(L).At(k, inverse)))
		}),
})}

// ChartIdealInvertible — every nonzero ideal of a chart of a smooth curve is
// invertible: nonzero ideals have finitely many cosets, hence finite height,
// and the chart is integrally closed, so its nonzero maximal ideals are
// invertible, and the factorization theory reaches every nonzero ideal.
var ChartIdealInvertible = chartIdealInvertibleThm{family.Add(registry.ProofEntry{
	Name: "ChartIdealInvertible",
	Key:  "prop_198b6d8d3cc4d758",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀k A₀ A₁ A₀₁:set(A). ∀t:A. ∀H:set(A).",
		Hypotheses: []string{
			"«scCurve»",
			"ring_ideal(restrict_ring(field_ring(L), A₀), H)",
			"H ≠ {L.zero}",
		},
		Conclusion: "invertible_fractional(field_ring(L), A₀, H)",
	},
		func(
			a *Argument,
			L field.FieldFact[on.L],
			k, A0, A1, A01 *Expr[Set[A]],
			t *Expr[A],
			H *Expr[Set[A]],
			curve, ideal, nonzero Fact,
		) {
			subring := a.Have(
				"the chart is a subring of L",
				"subring(field_ring(L), A₀)",
				By(
					curve,
					SmoothCurveOverLine.Read(L).At(k, A0, A1, A01, t),
					algebraic_curve.CurveOverItsLine.Read(L).At(k, A0, A1, A01, t)))
			cosets := a.Have(
				"every nonzero ideal of the chart has finitely many cosets",
				"∀J:set(A). ring_ideal(«chart», J) ∧ J ≠ {L.zero} ⇒ finite(left_cosets(L.add, A₀, J))",
				a.ForEach(func(J *Expr[Set[A]]) Action {
					return By(curve, ChartIdealFiniteQuotient.Read(L).At(k, A0, A1, A01, t, J))
				}))
			chartRing := a.Have(
				"the chart is a ring under L's operations",
				"comm_ring_on(«chart»)",
				By(
					curve,
					SmoothCurveOverLine.Read(L).At(k, A0, A1, A01, t),
					ChartCommRing.Read(L).At(k, A0, A1, A01, t)))
			heights := a.Have(
				"and finitely many cosets give finite height",
				"∀J:set(A). ring_ideal(«chart», J) ∧ J ≠ {L.zero} ⇒ finite_ideal_height(«chart», J)",
				a.ForEach(func(J *Expr[Set[A]]) Action {
					return By(cosets.At(J), ideal_factorization.FiniteQuotientIdealHeight.Read(chartRing).At(J))
				}))
			maximalInvertible := a.Have(
				"and, the chart being normal, its nonzero maximal ideals are invertible",
				"∀m:set(A). maximal_ideal(«chart», m) ∧ m ≠ {L.zero} ⇒ invertible_fractional(field_ring(L), A₀, m)",
				By(
					cosets,
					subring,
					SmoothCurveChartZeroNormal.Read(curve),
					ideal_factorization.NonzeroMaximalInvertible.Read(L)))
			a.Show(
				"so a nonzero ideal factors into invertible maximal ideals",
				By(
					subring,
					heights,
					maximalInvertible,
					ideal,
					nonzero,
					ideal_factorization.NonzeroIdealInvertible.Read(L).At(A0, H)))
		}),
})}

// SmoothChartSpanInvertible — the span I over the chart A₀ of finitely many
// members of the function field, constant_chart(L, A₀, E), when it is not
// zero, is an invertible fractional ideal of A₀. A common denominator d ≠ zero
// in A₀ carries I into A₀, so I is a bounded fractional ideal; and the chart is
// a Dedekind domain, each of its nonzero ideals invertible, where a bounded
// fractional ideal is invertible.
var SmoothChartSpanInvertible = smoothChartSpanInvertibleThm{family.Add(registry.ProofEntry{
	Name: "SmoothChartSpanInvertible",
	Key:  "prop_6da93b2f85b246fb",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀k A₀ A₁ A₀₁:set(A). ∀t:A. ∀E I:set(A).",
		Hypotheses: []string{
			"«scCurve»",
			"finite(E)",
			"E ⊆ L.carrier",
			"I = constant_chart(field_ring(L), A₀, E)",
			"I ≠ {L.zero}",
		},
		Conclusion: "invertible_fractional(field_ring(L), A₀, I)",
	},
		func(
			a *Argument,
			L field.FieldFact[on.L],
			k, A0, A1, A01 *Expr[Set[A]],
			t *Expr[A],
			E, I *Expr[Set[A]],
			curve, finiteE, inField, span, nonzero Fact,
		) {
			ring := a.TermAs[RingOps[A]]("field_ring(L)")
			chartDomain := a.Have(
				"the chart is a subring of L with fraction field L",
				"subring(field_ring(L), A₀) ∧ fraction_field_carrier(field_ring(L), A₀)",
				By(
					curve,
					ChartSubring.Read(L).At(k, A0, A1, A01, t),
					SmoothCurveOverLine.Read(L).At(k, A0, A1, A01, t),
					algebraic_curve.FractionFieldBothCharts.Read(L).At(k, A0, A1, A01, t)))
			spanned := a.Have(
				"I is the span of E, a submodule of L over the chart",
				"I = module_span(«chart», regular_module(field_ring(L)), E) ∧ "+
					"submodule(«chart», regular_module(field_ring(L)), I)",
				By(
					inField,
					span,
					chartDomain,
					constant_field_extension.ConstantChartDef.At(ring, A0, E),
					fractional_ideal.FieldModuleOn.Read(L).At(A0),
					submodule.SpanSubmodule.At(
						a.TermAs[RingOps[A]]("«chart»"),
						a.TermAs[module_record.ModuleOps[A, A]]("regular_module(field_ring(L))"),
						E)))
			denominator := a.Have(
				"a common denominator carries all of I into the chart",
				"∃d:A. d ∈ A₀ ∧ d ≠ L.zero ∧ image(L.mul(d), I) ⊆ A₀",
				By(
					finiteE,
					inField,
					chartDomain,
					spanned,
					fractional_ideal.SubringSubmodule.Read(L).At(A0, A0),
					set_order.SubsetRefl.At(A0),
					set_order.SubsetRefl.At(I),
					integral_element.FiniteSpanCommonDenominator.Read(L).At(A0, A0, E, I)))
			nonzeroIdeals := a.Have(
				"every nonzero ideal of the chart is invertible",
				"∀J:set(A). ring_ideal(«chart», J) ∧ J ≠ {L.zero} ⇒ invertible_fractional(field_ring(L), A₀, J)",
				Derive(func(b *Argument) {
					J := b.FixAs[Set[A]]("J")
					ideal := b.Assume()
					b.Show(
						"a nonzero ideal of a chart of a smooth curve is invertible",
						By(curve, ideal, ChartIdealInvertible.Read(L).At(k, A0, A1, A01, t, J)))
				}))
			bounded := a.Have(
				"the common denominator makes I a bounded fractional ideal",
				"bounded_fractional(field_ring(L), A₀, I)",
				By(nonzero, spanned, denominator, integral_element.BoundedFractionalDef.At(ring, A0, I)))
			a.Show(
				"a nonzero bounded fractional ideal of a Dedekind chart is invertible",
				By(
					chartDomain,
					nonzeroIdeals,
					bounded,
					ideal_factorization.FractionalIdealInvertibleIffBounded.Read(L).At(A0, I)))
		}),
})}
