package smooth_curve

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/chart_ideal"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/residue_points"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/fractional_ideal"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/quotient_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_ideal"
	"github.com/euc-ai/xugo/library/proofs/scheme/biaffine_rational_point"
	"github.com/euc-ai/xugo/library/proofs/scheme/invertible_lattice_pair"
	"github.com/euc-ai/xugo/library/proofs/scheme/lattice_pair"
	"github.com/euc-ai/xugo/library/proofs/scheme/lattice_pair_twist"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/registry"
)

// DedekindClosedPointsRegular — for a biaffine triple inside L whose two
// charts are Dedekind over an algebraically closed field k inside them, chart
// 0 not a field, the closed points are the regular points of any subfield K
// holding the overlap. A proper component of a closed point is a nonzero
// maximal ideal of its chart, so of finite colength over k, hence rational,
// and invertible in L, hence in K; a whole component is its chart, invertible
// in K too; the two components span one ideal of the overlap, so they make an
// invertible lattice pair. Conversely the proper components of a rational
// point are maximal ideals.
var DedekindClosedPointsRegular = dedekindClosedPointsRegularThm{family.Add(registry.ProofEntry{
	Name: "DedekindClosedPointsRegular",
	Key:  "prop_bd31e58a7d96b082",
	Build: family.Sections(Statement{
		Binders: "∀L:field_on(A). ∀k K A₀ A₁ A₀₁:set(A). ∀t:A. ∀P:prod(set(A), set(A)).",
		Hypotheses: []string{
			"subfield(L, k)",
			"algebraically_closed_field(restrict_field(L, k))",
			"subfield(L, K)",
			"A₀₁ ⊆ K",
			"biaffine(«overlap», A₀, A₁, t, L.inv(t))",
			"k ⊆ A₀",
			"k ⊆ A₁",
			"¬maximal_ideal(«chart», {L.zero})",
			"dedekind_chart(L, k, A₀)",
			"dedekind_chart(L, k, A₁)",
		},
		Conclusion: "«scPoint»(P) ⇔ biaffine_regular_point(«functionRing», k, A₀, A₁, A₀₁, P)",
		Abbrev: Abbrev{
			{Name: "functionRing", Text: "restrict_ring(field_ring(L), K)"},
			{Name: "otherChart", Text: "restrict_ring(field_ring(L), A₁)"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		chartPoint := ctx.Lemma(Statement{
			Binders: "∀L:field_on(A). ∀k K S T m:set(A).",
			Hypotheses: []string{
				"subfield(L, k)",
				"algebraically_closed_field(restrict_field(L, k))",
				"subfield(L, K)",
				"subring(field_ring(L), S)",
				"k ⊆ S",
				"S ⊆ K",
				"dedekind_chart(L, k, S)",
				"maximal_ideal(restrict_ring(field_ring(L), S), m)",
				"m ≠ {L.zero}",
			},
			Conclusion: "rational_ideal(restrict_ring(field_ring(L), T), k, S, m) ∧ " +
				"invertible_fractional(restrict_ring(field_ring(L), K), S, m)",
		}, func(
			a *Argument,
			L field.FieldFact[on.L],
			k, K, S, T, m *Expr[Set[A]],
			constants, closed, subK, subring, kIn, inK, dedekind, maximal, nonzero Fact,
		) {
			ring := a.TermAs[RingOps[A]]("field_ring(L)")
			chart := a.TermAs[RingOps[A]]("restrict_ring(field_ring(L), S)")
			ideal := a.Have(
				"m is an ideal of S",
				"ring_ideal(restrict_ring(field_ring(L), S), m)",
				By(maximal, ring_ideal.MaximalIdealIdeal.At(chart, m)))
			read := a.Conjuncts(
				GroupPremises(ideal, nonzero, a.Unfolded(dedekind, chart_ideal.DedekindChartDef).At(m)),
				"a nonzero ideal of the Dedekind chart is invertible in L",
				"and of finite colength over k")
			inside := a.Have(
				"m lies in K, inside S",
				"m ⊆ K",
				BySets(inK, ideal, ring_ideal.IdealSubset.At(chart, m)))
			rational := a.Have(
				"a maximal ideal of finite colength over the algebraically closed k is rational",
				"rational_ideal(field_ring(L), k, S, m)",
				By(
					closed,
					constants,
					subring,
					kIn,
					maximal,
					read[1],
					residue_points.ClosedConstantsResidues.Read(L).At(k, S, m)))
			a.Show(
				"rationality reads the same in any subring of L, and invertibility in L restricts to K",
				By(
					rational,
					subK,
					subring,
					inK,
					inside,
					nonzero,
					read[0],
					quotient_ring.RationalIdealDef.At(ring, k, S, m),
					quotient_ring.RationalIdealDef.At(a.TermAs[RingOps[A]]("restrict_ring(field_ring(L), T)"), k, S, m),
					module_record.RestrictRingTwice.At(ring, T, S),
					fractional_ideal.InvertibleFieldRestriction.Read(L).At(K, S, m),
					field.RestrictFieldRing.At(a.TermAs[FieldOps[A]]("L"), K)))
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			L field.FieldFact[on.L],
			k, K, A0, A1, A01 *Expr[Set[A]],
			t *Expr[A],
			P *Expr[Prod[Set[A], Set[A]]],
			constants, closed, subK, inK, biaffine, kIn0, kIn1, notField, dedekind0, dedekind1 Fact,
		) {
			ops := a.TermAs[FieldOps[A]]("L")
			ring := a.TermAs[RingOps[A]]("field_ring(L)")
			functionRing := a.TermAs[RingOps[A]]("«functionRing»")
			overlap := a.TermAs[RingOps[A]]("«overlap»")
			chart, otherChart := a.TermAs[RingOps[A]]("«chart»"), a.TermAs[RingOps[A]]("«otherChart»")
			inverse := a.TermAs[A]("L.inv(t)")
			first, second := a.TermAs[Set[A]]("fst(P)"), a.TermAs[Set[A]]("snd(P)")
			functionField := a.Have(
				"K is a field under L's operations",
				"field_on(restrict_field(L, K))",
				By(subK, field.SubfieldFieldOn.Read(L).At(K)))
			inField := a.Have(
				"the overlap lies in L, as K does",
				"A₀₁ ⊆ L.carrier",
				BySets(inK, field.SubfieldSubset.At(ops, K), subK))
			rings := a.Conjuncts(
				GroupPremises(
					inField, biaffine, invertible_lattice_pair.ChartRingsInField.Read(L).At(A0, A1, A01, t)),
				"chart 0 lies in the overlap",
				"and so does chart 1",
				"the overlap is a subring of L",
				"and so is chart 0",
				"and so is chart 1")
			inK0 := a.Have(
				"so the charts lie in K",
				"A₀ ⊆ K ∧ A₁ ⊆ K",
				BySets(rings[0], rings[1], inK))
			fieldRings := a.Have(
				"the overlap is a subring of K, under K's own operations",
				"subring(field_ring(restrict_field(L, K)), A₀₁)",
				Simp(Rev(field.RestrictFieldRing)),
				By(rings[2], inK, comm_ring.SubringRestrict.At(ring, A01, K)))
			nonzeroCharts := a.Have(
				"the charts are not zero, holding one",
				"A₀ ≠ {L.zero} ∧ A₁ ≠ {L.zero}",
				BySets(
					rings[3],
					rings[4],
					comm_ring.SubringOne.At(ring, A0),
					comm_ring.SubringOne.At(ring, A1),
					field.OneNotZeroOn.Read(L)))
			whole := a.Have(
				"each chart is invertible in K, being invertible in L and not zero",
				"invertible_fractional(«functionRing», A₀, A₀) ∧ invertible_fractional(«functionRing», A₁, A₁)",
				By(
					Normalized,
					subK,
					rings[3],
					rings[4],
					inK0,
					nonzeroCharts,
					fractional_ideal.SubringInvertible.Read(L).At(A0),
					fractional_ideal.SubringInvertible.Read(L).At(A1),
					fractional_ideal.InvertibleFieldRestriction.Read(L).At(K, A0, A0),
					fractional_ideal.InvertibleFieldRestriction.Read(L).At(K, A1, A1),
					field.RestrictFieldRing.At(ops, K)))
			overlapField := a.Have(
				"k is a field under the overlap's operations",
				"ring_subfield(«overlap», L.inv, k)",
				By(constants, field.SubfieldRingSubfield.Read(L).At(k, A01)))
			overlapRing := a.Have(
				"the overlap is a ring",
				"comm_ring_on(«overlap»)",
				By(biaffine, lattice_pair.BiaffineDef))
			a.Iff()
			a.Backward(
				"a regular point is a closed point",
				func(b *Argument, regular Fact) {
					rational := b.Have(
						"P is a rational point of the overlap",
						"biaffine_rational_point(«overlap», k, A₀, A₁, P)",
						By(
							regular,
							lattice_pair_twist.BiaffineRegularPointDef.At(functionRing, k, A0, A1, A01, P),
							module_record.RestrictRingTwice.At(ring, K, A01)))
					maximal := b.Have(
						"its proper components are maximal ideals of their charts",
						"(fst(P) ≠ A₀ ⇒ maximal_ideal(«chart», fst(P))) ∧ "+
							"(snd(P) ≠ A₁ ⇒ maximal_ideal(«otherChart», snd(P)))",
						By(
							Normalized,
							biaffine,
							overlapField,
							kIn0,
							kIn1,
							rational,
							module_record.RestrictRingTwice.At(ring, A01, A0),
							module_record.RestrictRingTwice.At(ring, A01, A1),
							biaffine_rational_point.RationalPointMaximal.At(
								overlap, A0, A1, t, inverse, k, a.TermAs[Fun[A, A]]("L.inv"), P)))
					b.Show(
						"and its other clauses are a rational point's",
						Simp(Fwd(CurveClosedPointDef)),
						By(maximal, b.Unfolded(rational, biaffine_rational_point.BiaffineRationalPointDef)))
				})
			a.Forward(
				"a closed point is a regular point",
				func(b *Argument, point Fact) {
					clauses := b.Conjuncts(
						b.Unfolded(point, CurveClosedPointDef),
						"the first component is chart 0 or maximal in it",
						"the second component is chart 1 or maximal in it",
						"the two are not both whole",
						"the two components span one ideal of the overlap",
						"a point on both charts spans a proper ideal")
					inOverlap := b.Have(
						"both components lie in the overlap: each is its chart or an ideal of it",
						"fst(P) ⊆ A₀₁ ∧ snd(P) ⊆ A₀₁",
						BySets(
							clauses[0],
							clauses[1],
							rings[0],
							rings[1],
							ring_ideal.MaximalIdealIdeal.At(chart, first),
							ring_ideal.MaximalIdealIdeal.At(otherChart, second),
							ring_ideal.IdealSubset.At(chart, first),
							ring_ideal.IdealSubset.At(otherChart, second)))
					firstIdeal := b.Have(
						"the first component is chart 0 or rational in it, and invertible in K",
						"(fst(P) = A₀ ∨ rational_ideal(«overlap», k, A₀, fst(P))) ∧ "+
							"invertible_fractional(«functionRing», A₀, fst(P))",
						Derive(func(c *Argument) {
							c.Cases(c.Term("fst(P) = A₀"))
							c.When(
								"it is chart 0",
								func(d *Argument, isChart Fact) {
									d.Show(
										"which is invertible in K",
										By(Normalized, isChart, whole))
								})
							c.Otherwise(
								"it is a maximal ideal of chart 0",
								func(d *Argument, proper Fact) {
									maximal := d.Have(
										"maximal in chart 0",
										"maximal_ideal(«chart», fst(P))",
										By(Normalized, proper, clauses[0]))
									nonzero := d.Have(
										"and not zero, chart 0 not being a field",
										"fst(P) ≠ {L.zero}",
										By(Normalized, maximal, notField))
									d.Show(
										"so it is rational and invertible in K",
										By(
											maximal,
											nonzero,
											constants,
											closed,
											subK,
											rings[3],
											kIn0,
											inK0,
											dedekind0,
											Read(chartPoint, L).At(k, K, A0, A01, first)))
								})
						}))
					zeroSpan := b.Have(
						"the zero ideal of the overlap spans only zero",
						"ideal_span(«overlap», {L.zero}) ⊆ {L.zero}",
						By(
							ring_ideal.ZeroIdeal.Read(overlapRing),
							set_order.SubsetRefl.At(b.TermAs[Set[A]]("{L.zero}")),
							ring_ideal.SpanLeast.At(
								overlap,
								b.TermAs[Set[A]]("{L.zero}"),
								b.TermAs[Set[A]]("{L.zero}"))))
					secondIdeal := b.Have(
						"the second component is chart 1 or rational in it, and invertible in K",
						"(snd(P) = A₁ ∨ rational_ideal(«overlap», k, A₁, snd(P))) ∧ "+
							"invertible_fractional(«functionRing», A₁, snd(P))",
						Derive(func(c *Argument) {
							c.Cases(c.Term("snd(P) = A₁"))
							c.When(
								"it is chart 1",
								func(d *Argument, isChart Fact) {
									d.Show(
										"which is invertible in K",
										By(Normalized, isChart, whole))
								})
							c.Otherwise(
								"it is a maximal ideal of chart 1",
								func(d *Argument, proper Fact) {
									maximal := d.Have(
										"maximal in chart 1",
										"maximal_ideal(«otherChart», snd(P))",
										By(Normalized, proper, clauses[1]))
									nonzero := d.Have(
										"and not zero, as the first component would then span zero",
										"snd(P) ≠ {L.zero}",
										Derive(func(e *Argument) {
											zero := e.SupposeNot()
											spanZero := e.Have(
												"then the second component spans only zero",
												"ideal_span(«overlap», snd(P)) ⊆ {L.zero}",
												By(Normalized, zero, zeroSpan))
											inZero := e.Have(
												"so does the first, which lies in its span",
												"fst(P) ⊆ {L.zero}",
												BySets(clauses[3], spanZero, inOverlap, ring_ideal.SpanContains.At(overlap, first)))
											notWhole := e.Have(
												"so the first component is not chart 0, which holds one",
												"fst(P) ≠ A₀",
												BySets(inZero, rings[3], comm_ring.SubringOne.At(ring, A0), field.OneNotZeroOn.Read(L)))
											maximalFirst := e.Have(
												"it is a maximal ideal of chart 0",
												"maximal_ideal(«chart», fst(P))",
												By(Normalized, notWhole, clauses[0]))
											zeroFirst := e.Have(
												"holding zero and nothing else",
												"fst(P) = {L.zero}",
												BySets(
													inZero,
													maximalFirst,
													ring_ideal.MaximalIdealIdeal.At(chart, first),
													ring_ideal.IdealZero.At(chart, first)))
											e.Show(
												"so the zero ideal of chart 0 would be maximal, and chart 0 a field",
												By(Normalized, zeroFirst, maximalFirst, notField))
										}))
									d.Show(
										"so it is rational and invertible in K",
										By(
											maximal,
											nonzero,
											constants,
											closed,
											subK,
											rings[4],
											kIn1,
											inK0,
											dedekind1,
											Read(chartPoint, L).At(k, K, A1, A01, second)))
								})
						}))
					rationalPoint := b.Have(
						"so P is a rational point of the overlap",
						"biaffine_rational_point(«overlap», k, A₀, A₁, P)",
						By(
							clauses[2],
							clauses[3],
							clauses[4],
							firstIdeal,
							secondIdeal,
							biaffine_rational_point.BiaffineRationalPointDef.At(overlap, k, A0, A1, P)))
					moduleOn := b.Simplified(
						GroupPremises(
							fieldRings,
							module.RegularModuleOverSubring.Read(field.RingOn.Read(functionField)).At(A01)),
						Rev(field.RestrictFieldRing))
					spans := b.Have(
						"in K the components span over the overlap the ideals they generate there, which agree",
						"module_span(restrict_ring(«functionRing», A₀₁), regular_module(«functionRing»), fst(P)) = "+
							"module_span(restrict_ring(«functionRing», A₀₁), regular_module(«functionRing»), snd(P))",
						By(
							clauses[3],
							module_record.RestrictRingTwice.At(ring, K, A01),
							b.Simplified(
								GroupPremises(
									fieldRings,
									inOverlap,
									fractional_ideal.SpanInSubringIsIdealSpan.Read(functionField).At(A01, first)),
								Rev(field.RestrictFieldRing)),
							b.Simplified(
								GroupPremises(
									fieldRings,
									inOverlap,
									fractional_ideal.SpanInSubringIsIdealSpan.Read(functionField).At(A01, second)),
								Rev(field.RestrictFieldRing))))
					lattice := b.Have(
						"so the components make a lattice pair over the overlap",
						"lattice_pair(restrict_ring(«functionRing», A₀₁), A₀, A₁, regular_module(«functionRing»), P)",
						By(
							moduleOn,
							spans,
							firstIdeal,
							secondIdeal,
							fractional_ideal.InvertibleFractionalDef.At(functionRing, A0, first),
							fractional_ideal.InvertibleFractionalDef.At(functionRing, A1, second),
							module_record.RestrictRingTwice.At(functionRing, A01, A0),
							module_record.RestrictRingTwice.At(functionRing, A01, A1),
							lattice_pair.LatticePairDef.At(
								b.TermAs[RingOps[A]]("restrict_ring(«functionRing», A₀₁)"),
								A0,
								A1,
								b.TermAs[module_record.ModuleOps[A, A]]("regular_module(«functionRing»)"),
								P)))
					b.Show(
						"a rational point whose components are invertible in K and glue is a regular point",
						By(
							rationalPoint,
							firstIdeal,
							secondIdeal,
							lattice,
							module_record.RestrictRingTwice.At(ring, K, A01),
							invertible_lattice_pair.InvertibleLatticePairDef.At(functionRing, A0, A1, A01, P),
							lattice_pair_twist.BiaffineRegularPointDef.At(functionRing, k, A0, A1, A01, P)))
				})
		})
	}),
})}
