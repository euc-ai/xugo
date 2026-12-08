// point_on_chart.go — a closed point of an object of the étale site is
// determined by its ideal on a chart it lies on.

package curve_etale_objects

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_ideal"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/scheme/smooth_curve"
	"github.com/euc-ai/xugo/library/registry"
)

// PointDeterminedOnChart — two closed points of an object with one ideal on a chart where it is proper are one point: there the ideal is maximal, and the other ideal of a closed point is the whole other chart ring when the span of this one in the overlap ring holds one, and the trace of that span on it otherwise; on the second chart the same, the charts exchanged.
var PointDeterminedOnChart = pointDeterminedOnChartThm{family.Add(registry.ProofEntry{
	Name: "PointDeterminedOnChart",
	Key:  "prop_92ef31ca7e32cc11",
	Build: family.Sections(Statement{
		Binders: "∀X:geometric_curve_on(A). " +
			"∀U:prod(set(A), prod(set(A), set(A))). " +
			"∀P Q:prod(set(A), set(A)).",
		Hypotheses: []string{
			"U ∈ «etaleSite».objects",
			"P ∈ etale_chart_points(«separableField», U)",
			"Q ∈ etale_chart_points(«separableField», U)",
			"fst(P) = fst(Q) ∧ fst(P) ≠ fst(U) ∨ snd(P) = snd(Q) ∧ snd(P) ≠ fst(snd(U))",
		},
		Conclusion: "P = Q",
	}, func(ctx *Script, headline string) *GoalStackNode {
		otherIdeal := ctx.Lemma(Statement{
			Binders: "∀F:field_on(A). ∀A₀ A₁ A₀₁:set(A). ∀P Q:prod(set(A), set(A)).",
			Hypotheses: []string{
				"subring(field_ring(F), A₁)",
				"subring(field_ring(F), A₀₁)",
				"A₀ ⊆ A₀₁ ∧ A₁ ⊆ A₀₁",
				"curve_closed_point(field_ring(F), A₀, A₁, A₀₁, P)",
				"curve_closed_point(field_ring(F), A₀, A₁, A₀₁, Q)",
				"fst(P) = fst(Q)",
				"fst(P) ≠ A₀",
			},
			Conclusion: "snd(P) = snd(Q)",
			Abbrev: Abbrev{
				// The span of the first ideal of P in the overlap ring.
				{Name: "span", Text: "ideal_span(restrict_ring(field_ring(F), A₀₁), fst(P))"},
			},
		}, func(
			a *Argument,
			F field.FieldFact[on.F],
			A0, A1, A01 *Expr[Set[A]],
			P, Q *Expr[etalePoint],
			subA1, subA01, inOverlap, closedP, closedQ, same, proper Fact,
		) {
			fieldRing := a.TermAs[RingOps[A]]("field_ring(F)")
			ringA0 := a.TermAs[RingOps[A]]("restrict_ring(field_ring(F), A₀)")
			ringA1 := a.TermAs[RingOps[A]]("restrict_ring(field_ring(F), A₁)")
			ringA01 := a.TermAs[RingOps[A]]("restrict_ring(field_ring(F), A₀₁)")
			span := a.TermAs[Set[A]]("«span»")
			firstIdeal := a.TermAs[Set[A]]("fst(P)")
			inside := a.Conjuncts(
				inOverlap,
				"A₀ lies in A₀₁",
				"A₁ lies in A₀₁")
			overlapRing := a.Have(
				"the overlap ring is a commutative ring",
				"comm_ring_on(restrict_ring(field_ring(F), A₀₁))",
				By(subA01, comm_ring.SubringRingOn.Read(field.RingOn.Read(F))))
			pParts := a.Conjuncts(
				a.Unfolded(closedP, smooth_curve.CurveClosedPointDef),
				"the first ideal of P is A₀ or maximal",
				"the second ideal of P is A₁ or maximal",
				"they are not both whole",
				"they span one ideal of the overlap ring",
				"which is proper when both are")
			maximal := a.Have(
				"the first ideal of P is maximal",
				"maximal_ideal(restrict_ring(field_ring(F), A₀), fst(P))",
				By(Normalized, pParts[0], proper))
			spanIdeal := a.Have(
				"its span is an ideal of the overlap ring",
				"ring_ideal(restrict_ring(field_ring(F), A₀₁), «span»)",
				By(
					overlapRing,
					a.Have(
						"the first ideal of P lies in A₀, so in the overlap ring",
						"fst(P) ⊆ A₀₁",
						BySets(
							inside[0],
							maximal,
							ring_ideal.MaximalIdealIdeal.At(ringA0, firstIdeal),
							ring_ideal.IdealSubset.At(ringA0, firstIdeal))),
					ring_ideal.SpanIdeal.Read(overlapRing).At(firstIdeal)))
			trace := a.TermAs[Set[A]]("A₁ ∩ «span»")
			traceIdeal := a.Have(
				"the trace of the span on A₁ is an ideal of A₁",
				"ring_ideal(restrict_ring(field_ring(F), A₁), A₁ ∩ «span»)",
				By(subA1, inside[1], spanIdeal, ring_ideal.IdealContraction.At(fieldRing, A1, A01, span)))
			second := a.Have(
				"a closed point with the first ideal of P has as second "+
					"ideal A₁ when the span holds one, else its trace on A₁",
				Statement{
					Binders: "∀R:prod(set(A), set(A)).",
					Hypotheses: []string{
						"curve_closed_point(field_ring(F), A₀, A₁, A₀₁, R)",
						"fst(R) = fst(P)",
					},
					Conclusion: "(F.one ∈ «span» ⇒ snd(R) = A₁) ∧ (F.one ∉ «span» ⇒ snd(R) = A₁ ∩ «span»)",
				},
				Derive(func(b *Argument) {
					b.FixAs[etalePoint]("R")
					given := b.Conjuncts(
						b.Assume(),
						"R is a closed point",
						"whose first ideal is that of P")
					rParts := b.Conjuncts(
						b.Unfolded(given[0], smooth_curve.CurveClosedPointDef),
						"the first ideal of R is A₀ or maximal",
						"the second ideal of R is A₁ or maximal",
						"they are not both whole",
						"they span one ideal of the overlap ring",
						"which is proper when both are")
					whole := b.Have(
						"when the span holds one, R is not on the second chart, its first ideal being proper",
						"F.one ∈ «span» ⇒ snd(R) = A₁",
						By(rParts[4], given[1], proper))
					secondIdeal := b.TermAs[Set[A]]("snd(R)")
					spans := b.Have(
						"the span of the first ideal of P is that of the second ideal of R",
						"«span» = ideal_span(restrict_ring(field_ring(F), A₀₁), snd(R))",
						By(Normalized, rParts[3], given[1]))
					traced := b.Have(
						"when the span leaves out one, the second ideal of R is a maximal "+
							"ideal inside the trace of the span on A₁, so it is that trace",
						"F.one ∉ «span» ⇒ snd(R) = A₁ ∩ «span»",
						Derive(func(c *Argument) {
							outside := c.Assume()
							maximalR := c.Have(
								"the second ideal of R is not A₁, whose span holds one, so it is maximal",
								"maximal_ideal(restrict_ring(field_ring(F), A₁), snd(R))",
								BySets(
									outside,
									rParts[1],
									spans,
									subA1,
									comm_ring.SubringOne.At(fieldRing, A1),
									ring_ideal.SpanContains.At(ringA01, A1)))
							inside := c.Have(
								"it lies in A₁ and in its span, which is the span",
								"snd(R) ⊆ A₁ ∩ «span»",
								BySets(
									maximalR,
									spans,
									ring_ideal.MaximalIdealIdeal.At(ringA1, secondIdeal),
									ring_ideal.IdealSubset.At(ringA1, secondIdeal),
									ring_ideal.SpanContains.At(ringA01, secondIdeal)))
							c.Show(
								"a maximal ideal inside a proper ideal is that ideal",
								BySets(
									outside,
									maximalR,
									inside,
									traceIdeal,
									ring_ideal.MaximalIdealMaximal.At(ringA1, secondIdeal, trace)))
						}))
					b.Show(
						"the span decides the second ideal of R",
						By(whole, traced))
				}))
			a.Show(
				"P and Q have one first ideal, so one second ideal",
				By(closedP, closedQ, same, second.At(P), second.At(Q)))
		})

		return ctx.Theorem(headline, func(
			a *Argument,
			curveFact Fact,
			U *Expr[etaleChart],
			P, Q *Expr[etalePoint],
			isObject, isP, isQ, agree Fact,
		) {
			fieldRing := a.TermAs[RingOps[A]]("field_ring(«separableField»)")
			first := a.TermAs[Set[A]]("fst(U)")
			second := a.TermAs[Set[A]]("fst(snd(U))")
			overlap := a.TermAs[Set[A]]("snd(snd(U))")
			rings := a.Conjuncts(
				GroupPremises(isObject, PlaceChartRings.Read(curveFact).At(U)),
				"the ambient field is a field",
				"the first chart ring is a subring",
				"the second chart ring is a subring",
				"the overlap ring is a subring",
				"the first chart ring holds the base's first chart",
				"the second chart ring holds the base's second chart",
				"the first chart ring lies in the overlap ring",
				"the second chart ring lies in the overlap ring",
				"t lies in the first chart ring",
				"its inverse lies in the second",
				"the two are inverse to one another",
				"the overlap ring is the first chart ring with t inverted",
				"and the second with the inverse of t inverted",
				"the function field is a subfield of the ambient field",
				"the function field holds the overlap ring")
			closedP := a.Unfolded(isP, EtaleChartPointsDef)
			closedQ := a.Unfolded(isQ, EtaleChartPointsDef)
			a.Show(
				"P and Q are one point",
				agree.SplitDisj(
					LeftHolds(
						"P and Q have one ideal on the first chart, where P lies",
						Given(func(b *Argument, onFirst Fact) {
							b.Show(
								"their second ideals are then one ideal",
								By(
									onFirst,
									rings[2],
									rings[3],
									rings[6],
									rings[7],
									closedP,
									closedQ,
									Read(otherIdeal, rings[0]).At(first, second, overlap, P, Q),
									pairs.PairEta.At(P),
									pairs.PairEta.At(Q)))
						})),
					RightHolds(
						"P and Q have one ideal on the second chart, where P lies",
						Given(func(b *Argument, onSecond Fact) {
							b.Show(
								"exchanging the charts, their first ideals are one ideal",
								By(
									onSecond,
									rings[1],
									rings[3],
									rings[6],
									rings[7],
									smooth_curve.ClosedPointSwap.At(fieldRing, first, second, overlap, P),
									smooth_curve.ClosedPointSwap.At(fieldRing, first, second, overlap, Q),
									closedP,
									closedQ,
									Read(otherIdeal, rings[0]).At(
										second,
										first,
										overlap,
										b.TermAs[etalePoint]("(snd(P), fst(P))"),
										b.TermAs[etalePoint]("(snd(Q), fst(Q))")),
									pairs.Fst,
									pairs.Snd,
									pairs.PairEta.At(P),
									pairs.PairEta.At(Q)))
						}))))
		})
	}),
})}
