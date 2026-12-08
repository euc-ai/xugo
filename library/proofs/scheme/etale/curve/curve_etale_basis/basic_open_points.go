// basic_open_points.go — the closed points of an object over one chart, over
// any field: those of (B, B[1/t], B[1/t]) are the maximal ideals of B, and
// those of a basic open (S[1/a], O[1/a], O[1/a]) of a chart S with overlap
// O = S[1/t] are named by the maximal ideals of S that do not hold a.

package curve_etale_basis

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_away"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_ideal"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/scheme/smooth_curve"
	"github.com/euc-ai/xugo/library/registry"
)

// ObjectOverFirstChartPoints — The closed points of a triple (B, B[1/t],
// B[1/t]) lying over its first chart are the maximal ideals of B, each paired
// with the ideal it generates in B[1/t]. The second component of a closed
// point is an ideal of B[1/t], so it is the ideal the first generates, and the
// first is not all of B, whose span would hold one. Conversely the ideal a
// maximal m generates is all of B[1/t] when t ∈ m, t being a unit there, and
// otherwise m with t inverted, which is maximal (MaximalIdealAway): a member x
// with tⁿ·x ∈ m lies in the span, tⁿ being a unit of B[1/t].
var ObjectOverFirstChartPoints = objectOverFirstChartPointsThm{family.Add(registry.ProofEntry{
	Name: "ObjectOverFirstChartPoints",
	Key:  "prop_29be1f716b4c05da",
	Build: family.Theorem(Statement{
		Binders:    "∀L:field_on(A). ∀B:set(A). ∀t:A. ∀Q:prod(set(A), set(A)).",
		Hypotheses: []string{"subring(field_ring(L), B)", "t ∈ B", "t ≠ L.zero"},
		Conclusion: "curve_closed_point(field_ring(L), B, «away», «away», Q) ⇔ " +
			"maximal_ideal(restrict_ring(field_ring(L), B), fst(Q)) ∧ snd(Q) = ideal_span(«awayRing», fst(Q))",
		Abbrev: Abbrev{
			{Name: "away", Text: "ring_away(field_ring(L), B, t)"},
			{Name: "awayRing", Text: "restrict_ring(field_ring(L), «away»)"},
		},
	}, func(
		a *Argument,
		L field.FieldFact[on.L],
		B *Expr[Set[A]],
		t *Expr[A],
		Q *Expr[etalePoint],
		subring, tIn, nonzero Fact,
	) {
		ring := field.RingOn.Read(L)
		fieldRing := a.TermAs[RingOps[A]]("field_ring(L)")
		chart := a.TermAs[RingOps[A]]("restrict_ring(field_ring(L), B)")
		awayRing := a.TermAs[RingOps[A]]("«awayRing»")
		away := a.TermAs[Set[A]]("«away»")
		first, second := a.TermAs[Set[A]]("fst(Q)"), a.TermAs[Set[A]]("snd(Q)")
		tm := a.MemberOf[on.L](t, a.Have(
			"t lies in L",
			"t ∈ L.carrier",
			BySets(subring, tIn, comm_ring.SubringSubset.At(fieldRing, B))))
		unit := a.Have(
			"t is a unit of L",
			"t ∈ L.carrier ∧ L.inv(t) ∈ L.carrier ∧ t * L.inv(t) = L.one",
			By(tm, nonzero, field.InvIn.Read(L).At(tm), field.MulRightInverseOn.Read(L).At(tm)))
		inverted := a.Have(
			"B lies in B[1/t], a subring holding t and its inverse",
			"B ⊆ «away» ∧ subring(field_ring(L), «away») ∧ t ∈ «away» ∧ L.inv(t) ∈ «away»",
			BySets(ring, unit, subring, tIn, ring_away.RingAwaySubring.At(fieldRing, B, t)))
		overlapRing := a.Have(
			"and so is B[1/t]",
			"comm_ring_on(«awayRing»)",
			By(inverted, comm_ring.SubringRingOn.Read(ring).At(away)))
		a.Iff()
		a.Forward(
			"a closed point is a maximal ideal of B with the ideal it generates",
			func(b *Argument, point Fact) {
				clauses := b.Conjuncts(
					b.Unfolded(point, smooth_curve.CurveClosedPointDef),
					"the first component is B or maximal",
					"the second is B[1/t] or maximal",
					"not both are whole",
					"the two generate one ideal of B[1/t]",
					"and that ideal is proper when both are")
				ideal := b.Have(
					"the second component is an ideal of B[1/t]",
					"ring_ideal(«awayRing», snd(Q))",
					By(
						clauses[1],
						overlapRing,
						ring_ideal.MaximalIdealIdeal.At(awayRing, second),
						ring_ideal.CarrierIdeal,
						module_record.RestrictRingCarrier))
				generated := b.Have(
					"so it is its own span, the ideal the first generates",
					"snd(Q) = ideal_span(«awayRing», fst(Q))",
					By(clauses[3], ideal, ring_ideal.SpanOfIdeal.At(awayRing, second)))
				whole := b.Have(
					"an ideal of B[1/t] holding one is all of it",
					"L.one ∈ snd(Q) ⇒ snd(Q) = «away»",
					By(ideal, ring_ideal.IdealOneIff.Read(overlapRing).At(second)))
				proper := b.Have(
					"the first component is not B, whose span would hold one and make both whole",
					"fst(Q) ≠ B",
					Derive(func(c *Argument) {
						everything := c.SupposeNot()
						c.Show(
							"B generates all of B[1/t]",
							BySets(
								everything,
								clauses[2],
								generated,
								whole,
								subring,
								ring_ideal.SpanContains.At(awayRing, first),
								comm_ring.SubringOne.At(fieldRing, B)))
					}))
				b.Show(
					"so the first is maximal, and the second the ideal it generates",
					By(Normalized, proper, generated, clauses[0]))
			})
		a.Backward(
			"a maximal ideal of B with the ideal it generates is a closed point",
			func(b *Argument, given Fact) {
				parts := b.Conjuncts(
					given,
					"the first component is a maximal ideal of B",
					"the second is the ideal it generates")
				maximal, generated := parts[0], parts[1]
				spans := b.Have(
					"the second is an ideal of B[1/t] holding the first, which is not all of B",
					"ring_ideal(«awayRing», snd(Q)) ∧ fst(Q) ⊆ snd(Q) ∧ fst(Q) ≠ B",
					BySets(
						generated,
						maximal,
						subring,
						inverted,
						ring_ideal.SpanIdeal.Read(overlapRing).At(first),
						ring_ideal.SpanContains.At(awayRing, first),
						ring_ideal.MaximalIdealIdeal.At(chart, first),
						ring_ideal.IdealSubset.At(chart, first),
						ring_ideal.MaximalIdealNotWhole.At(fieldRing, B, first)))
				shape := b.Have(
					"the second is all of B[1/t] or maximal there",
					"snd(Q) = «away» ∨ maximal_ideal(«awayRing», snd(Q))",
					Derive(func(c *Argument) {
						c.Cases(c.TermAs[Bool]("t ∈ fst(Q)"))
						c.When(
							"where t lies in m its span holds the unit t, so it is all of B[1/t]",
							func(d *Argument, tInFirst Fact) {
								one := d.Have(
									"the span holds L.inv(t) · t = 1",
									"L.one ∈ snd(Q)",
									BySets(
										tInFirst,
										spans,
										unit,
										nonzero,
										inverted,
										ring_ideal.IdealMul.At(awayRing, second, d.TermAs[A]("L.inv(t)"), t),
										field.MulLeftInverseOn.Read(L)))
								d.Show(
									"an ideal holding one is the whole ring",
									By(one, spans, ring_ideal.IdealOneIff.Read(overlapRing).At(second)))
							})
						c.Otherwise(
							"where t avoids m the span is m with t inverted, maximal in B[1/t]",
							func(d *Argument, tOutside Fact) {
								saturated := d.TermAs[Set[A]]("ring_away(field_ring(L), fst(Q), t)")
								above := d.Have(
									"m with t inverted is a maximal ideal of B[1/t] holding the span",
									"maximal_ideal(«awayRing», ring_away(field_ring(L), fst(Q), t)) ∧ "+
										"snd(Q) ⊆ ring_away(field_ring(L), fst(Q), t)",
									By(
										tOutside,
										generated,
										maximal,
										subring,
										tIn,
										ring_away.MaximalIdealAway.Read(L).At(B, first, t),
										ring_away.RingAwayIdeal.Read(L).At(B, first, t),
										ring_ideal.MaximalIdealIdeal.At(chart, first),
										ring_ideal.SpanLeast.At(awayRing, first, saturated)))
								below := d.Have(
									"a member x with tⁿ·x in m lies in the span, tⁿ being a unit of B[1/t]",
									"∀x:A. x ∈ ring_away(field_ring(L), fst(Q), t) ⇒ x ∈ snd(Q)",
									Derive(func(e *Argument) {
										x := e.FixAs[A]("x")
										member := e.Conjuncts(
											e.Simplified(e.Assume(), Fwd(ring_away.RingAwayMember)),
											"x lies in L",
											"a power of t brings x into m")
										n, power := e.UnpackAs[Nat](member[1], "n")
										tPower := e.TermAs[A]("monoid_pow(L.mul, L.one, t, n)")
										invertible := e.Have(
											"tⁿ is a unit of B[1/t]",
											"ring_unit(«awayRing», monoid_pow(L.mul, L.one, t, n))",
											By(
												unit,
												inverted,
												ring_ideal.RingUnitPow.Read(overlapRing).At(t, n),
												ring_ideal.RingUnitDef.At(awayRing, t)))
										commute := e.Have(
											"x commutes with tⁿ",
											"x * monoid_pow(L.mul, L.one, t, n) = monoid_pow(L.mul, L.one, t, n) * x",
											ByArith(L, member[0], comm_monoid.PowIn.Read(comm_ring.MulMonoidOn.Read(ring)).At(tm, n)))
										inAway := e.Have(
											"x lies in B[1/t], as tⁿ·x lies in m inside B",
											"x ∈ «away»",
											BySets(
												power,
												member[0],
												maximal,
												ring_away.RingAwayMember.At(fieldRing, B, t, x),
												ring_ideal.MaximalIdealIdeal.At(chart, first),
												ring_ideal.IdealSubset.At(chart, first)))
										e.Show(
											"x·tⁿ lies in the span, and the unit tⁿ cancels",
											BySets(
												commute,
												power,
												invertible,
												spans,
												ring_ideal.IdealCancelUnit.Read(overlapRing).At(
													second,
													e.MemberOf[on.Any](x, inAway),
													tPower)))
									}))
								saturation := d.Have(
									"so the span is m with t inverted",
									"snd(Q) = ring_away(field_ring(L), fst(Q), t)",
									BySets(below, above))
								d.Show(
									"which is maximal",
									By(saturation, above))
							})
					}))
				b.Show(
					"the two components are proper, generate one ideal, and the second misses one",
					Simp(Fwd(smooth_curve.CurveClosedPointDef)),
					By(
						spans,
						generated,
						maximal,
						shape,
						ring_ideal.SpanOfIdeal.At(awayRing, second),
						ring_ideal.MaximalIdealProper.At(awayRing, second)))
			})
	}),
})}

// BasicOpenPoints — Let S be a subring of L, t a nonzero member of S with
// overlap O = S[1/t], and a a nonzero member of S. The closed points of the
// basic open (S[1/a], O[1/a], O[1/a]) are named by the maximal ideals of S
// that do not hold a: each meets S in a proper ideal avoiding a, two with the
// same trace on S are equal, and every maximal ideal of S avoiding a is such a
// trace. The basic open lies over its first chart, O[1/a] being S[1/a] with t
// inverted, so its points are the maximal ideals of S[1/a] with the ideals they
// generate (ObjectOverFirstChartPoints). A maximal ideal of S[1/a] misses one
// and the unit a, and is the ideal its trace on S generates
// (RingAwaySpanOfContraction); a maximal ideal m of S avoiding a is the trace
// of m with a inverted, maximal in S[1/a] (MaximalIdealAway).
var BasicOpenPoints = basicOpenPointsThm{family.Add(registry.ProofEntry{
	Name: "BasicOpenPoints",
	Key:  "prop_872cc2046c4fa57c",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀S O:set(A). ∀t a:A.",
		Hypotheses: []string{
			"subring(field_ring(L), S)",
			"t ∈ S",
			"t ≠ L.zero",
			"O = ring_away(field_ring(L), S, t)",
			"a ∈ S",
			"a ≠ L.zero",
		},
		Conclusion: "(∀Q:prod(set(A), set(A)). «basicPoint»(Q) ⇒ S ∩ fst(Q) ≠ S ∧ a ∉ fst(Q)) ∧ " +
			"(∀Q P:prod(set(A), set(A)). " +
			"    «basicPoint»(Q) ∧ «basicPoint»(P) ∧ S ∩ fst(Q) = S ∩ fst(P) ⇒ Q = P) ∧ " +
			"(∀m:set(A). " +
			"    maximal_ideal(restrict_ring(field_ring(L), S), m) ∧ a ∉ m ⇒ " +
			"    ∃Q:prod(set(A), set(A)). «basicPoint»(Q) ∧ S ∩ fst(Q) = m)",
		Abbrev: Abbrev{
			{Name: "basicChart", Text: "ring_away(field_ring(L), S, a)"},
			{Name: "basicOverlap", Text: "ring_away(field_ring(L), O, a)"},
			{Name: "basicPoint", Text: "curve_closed_point(field_ring(L), " +
				"    «basicChart», " +
				"    «basicOverlap», " +
				"    «basicOverlap»)"},
		},
	}, func(
		arg *Argument,
		L field.FieldFact[on.L],
		S, O *Expr[Set[A]],
		t, a *Expr[A],
		subring, tIn, tNonzero, overlap, aIn, aNonzero Fact,
	) {
		ring := field.RingOn.Read(L)
		fieldRing := arg.TermAs[RingOps[A]]("field_ring(L)")
		chart := arg.TermAs[Set[A]]("«basicChart»")
		chartRing := arg.TermAs[RingOps[A]]("restrict_ring(field_ring(L), «basicChart»)")
		inverse := arg.TermAs[A]("L.inv(a)")
		am := arg.MemberOf[on.L](a, arg.Have(
			"a lies in L",
			"a ∈ L.carrier",
			BySets(subring, aIn, comm_ring.SubringSubset.At(fieldRing, S))))
		tm := arg.MemberOf[on.L](t, arg.Have(
			"so does t",
			"t ∈ L.carrier",
			BySets(subring, tIn, comm_ring.SubringSubset.At(fieldRing, S))))
		unit := arg.Have(
			"a is a unit of L",
			"L.inv(a) ∈ L.carrier ∧ a * L.inv(a) = L.one",
			By(am, aNonzero, field.InvIn.Read(L).At(am), field.MulRightInverseOn.Read(L).At(am)))
		inverted := arg.Have(
			"S lies in S[1/a], a subring holding a, its inverse and t",
			"S ⊆ «basicChart» ∧ "+
				"subring(field_ring(L), «basicChart») ∧ "+
				"a ∈ «basicChart» ∧ "+
				"L.inv(a) ∈ «basicChart» ∧ "+
				"t ∈ «basicChart»",
			BySets(ring, unit, subring, aIn, tIn, ring_away.RingAwaySubring.At(fieldRing, S, a)))
		basicRing := arg.Have(
			"S[1/a] is a ring",
			"comm_ring_on(restrict_ring(field_ring(L), «basicChart»))",
			By(inverted, comm_ring.SubringRingOn.Read(ring).At(chart)))
		commute := arg.Have(
			"t and a commute",
			"t * a = a * t",
			ByArith(L, tm, am))
		overChart := arg.Have(
			"O[1/a] is S[1/a] with t inverted, both being S with t·a inverted",
			"«basicOverlap» = ring_away(field_ring(L), «basicChart», t)",
			By(
				overlap,
				commute,
				subring,
				tIn,
				aIn,
				ring_away.RingAwayTwice.Read(L).At(S, t, a),
				ring_away.RingAwayTwice.Read(L).At(S, a, t)))
		points := Read(ObjectOverFirstChartPoints, L)
		restricted := arg.Have(
			"S[1/a] is S with a inverted inside itself, where a has its inverse",
			"subring(restrict_ring(field_ring(L), «basicChart»), S) ∧ "+
				"ring_away(restrict_ring(field_ring(L), «basicChart»), S, a) = «basicChart»",
			By(
				ring,
				subring,
				inverted,
				unit,
				comm_ring.SubringRestrict.At(fieldRing, S, chart),
				ring_away.RingAwayInSubring.At(fieldRing, chart, S, a, inverse)))
		maximalOf := arg.Have(
			"the first component of a closed point of the basic open is "+
				"a maximal ideal of S[1/a], the second the ideal it generates",
			Statement{
				Binders:    "∀Q:prod(set(A), set(A)).",
				Hypotheses: []string{"«basicPoint»(Q)"},
				Conclusion: "maximal_ideal(restrict_ring(field_ring(L), «basicChart»), fst(Q)) ∧ " +
					"snd(Q) = ideal_span(restrict_ring(field_ring(L), «basicOverlap»), fst(Q))",
			},
			Derive(func(b *Argument) {
				Q := b.FixAs[etalePoint]("Q")
				point := b.Assume()
				b.Show(
					"the basic open lies over its first chart",
					By(point, overChart, inverted, tNonzero, At(points, chart, t, Q)))
			}))
		trace := arg.Have(
			"a maximal ideal J of S[1/a] is the ideal its trace on S generates",
			Statement{
				Binders:    "∀J:set(A).",
				Hypotheses: []string{"maximal_ideal(restrict_ring(field_ring(L), «basicChart»), J)"},
				Conclusion: "ideal_span(restrict_ring(field_ring(L), «basicChart»), S ∩ J) = J",
			},
			Derive(func(b *Argument) {
				J := b.FixAs[Set[A]]("J")
				maximal := b.Assume()
				b.Show(
					"S[1/a] is S with a inverted, a a unit there",
					By(
						maximal,
						basicRing,
						restricted,
						inverted,
						unit,
						aIn,
						ring_ideal.MaximalIdealIdeal.At(chartRing, J),
						ring_away.RingAwaySpanOfContraction.At(chartRing, S, a, inverse, J)))
			}))
		proper := arg.Have(
			"a closed point of the basic open meets S in a proper ideal avoiding a",
			"∀Q:prod(set(A), set(A)). «basicPoint»(Q) ⇒ S ∩ fst(Q) ≠ S ∧ a ∉ fst(Q)",
			Derive(func(b *Argument) {
				Q := b.FixAs[etalePoint]("Q")
				point := b.Assume()
				first := b.TermAs[Set[A]]("fst(Q)")
				maximal := b.Have(
					"its first component is a maximal ideal of S[1/a]",
					"maximal_ideal(restrict_ring(field_ring(L), «basicChart»), fst(Q))",
					By(point, maximalOf.At(Q)))
				invertible := b.Have(
					"a is a unit of S[1/a]",
					"ring_unit(restrict_ring(field_ring(L), «basicChart»), a)",
					By(inverted, unit, ring_ideal.RingUnitDef.At(chartRing, a)))
				b.Show(
					"it misses one, which lies in S, and the unit a",
					BySets(
						maximal,
						invertible,
						subring,
						ring_ideal.MaximalIdealIdeal.At(chartRing, first),
						ring_ideal.MaximalIdealProper.At(chartRing, first),
						ring_ideal.UnitNotInProperIdeal.Read(basicRing).At(first, a),
						comm_ring.SubringOne.At(fieldRing, S)))
			}))
		determined := arg.Have(
			"two closed points of the basic open with one trace on S are equal",
			"∀Q P:prod(set(A), set(A)). «basicPoint»(Q) ∧ «basicPoint»(P) ∧ S ∩ fst(Q) = S ∩ fst(P) ⇒ Q = P",
			Derive(func(b *Argument) {
				Q := b.FixAs[etalePoint]("Q")
				P := b.FixAs[etalePoint]("P")
				given := b.Conjuncts(
					b.Assume(),
					"Q is a closed point of the basic open",
					"so is P",
					"they have one trace on S")
				ofQ := b.Conjuncts(
					GroupPremises(given[0], maximalOf.At(Q)),
					"fst(Q) is maximal",
					"snd(Q) is its span")
				ofP := b.Conjuncts(
					GroupPremises(given[1], maximalOf.At(P)),
					"fst(P) is maximal",
					"snd(P) is its span")
				firsts := b.Have(
					"each first component is the ideal its trace generates, so they agree",
					"fst(Q) = fst(P)",
					By(
						given[2],
						ofQ[0],
						ofP[0],
						trace.At(b.TermAs[Set[A]]("fst(Q)")),
						trace.At(b.TermAs[Set[A]]("fst(P)"))))
				b.Show(
					"and so do the ideals they generate",
					By(firsts, ofQ[1], ofP[1], pairs.PairEta.At(Q), pairs.PairEta.At(P)))
			}))
		reached := arg.Have(
			"a maximal ideal of S avoiding a is the trace of a closed point of the basic open",
			Statement{
				Binders:    "∀m:set(A).",
				Hypotheses: []string{"maximal_ideal(restrict_ring(field_ring(L), S), m)", "a ∉ m"},
				Conclusion: "∃Q:prod(set(A), set(A)). «basicPoint»(Q) ∧ S ∩ fst(Q) = m",
			},
			Derive(func(b *Argument) {
				m := b.FixAs[Set[A]]("m")
				given := b.Conjuncts(
					b.Assume(),
					"m is a maximal ideal of S",
					"a lies outside m")
				extended := b.TermAs[Set[A]]("ring_away(field_ring(L), m, a)")
				generated := b.TermAs[Set[A]](
					"ideal_span(restrict_ring(field_ring(L), «basicOverlap»), ring_away(field_ring(L), m, a))")
				away := b.Conjuncts(
					GroupPremises(subring, aIn, given[0], given[1], ring_away.MaximalIdealAway.Read(L).At(S, m, a)),
					"m with a inverted is a maximal ideal of S[1/a]",
					"whose trace on S is m")
				point := b.TermAs[etalePoint](
					"(ring_away(field_ring(L), m, a), " +
						"    ideal_span(restrict_ring(field_ring(L), «basicOverlap»), ring_away(field_ring(L), m, a)))")
				b.Take(point)
				b.Show(
					"the maximal ideal with the ideal it generates is a closed point",
					By(
						away[0],
						away[1],
						overChart,
						inverted,
						tNonzero,
						At(points, chart, t, point),
						pairs.Fst.At(extended, generated),
						pairs.Snd.At(extended, generated)))
			}))
		arg.Show(
			"the three parts",
			By(proper, determined, reached))
	}),
})}
