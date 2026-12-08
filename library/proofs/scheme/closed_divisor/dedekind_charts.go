// dedekind_charts.go — the curves of the chapter. A curve over the line
// whose two charts are Dedekind in the sense the chapter's table names,
// «dedekindCharts»(A₀, A₁): nonzero ideals of the charts invertible, the
// maximal ideals of the charts nonzero and the components of closed points,
// a closed point on both charts cut from the ideal either component
// generates on the overlap. The conditions read the same from either chart,
// and a smooth curve over a finite field meets them.

package closed_divisor

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/scheme/algebraic_curve"
	"github.com/euc-ai/xugo/library/proofs/scheme/smooth_curve"
	"github.com/euc-ai/xugo/library/registry"
)

// DedekindChartsSwap — the conditions on the two charts read the same from
// the other chart: the ideals are the same, and a closed point read from the
// other chart is the point with its two components exchanged
// (smooth_curve.ClosedPointSwap).
var DedekindChartsSwap = dedekindChartsSwapThm{family.Add(registry.ProofEntry{
	Name: "DedekindChartsSwap",
	Key:  "prop_9296a5cc24d997f1",
	Build: family.Theorem(Statement{
		Binders:    "∀L:field_ops(A). ∀A₀ A₁ A₀₁:set(A).",
		Hypotheses: []string{"«dedekindCharts»(A₀, A₁)"},
		Conclusion: "«dedekindCharts»(A₁, A₀)",
	},
		func(a *Argument, L *Expr[FieldOps[A]], A0, A1, A01 *Expr[Set[A]], charts Fact) {
			parts := a.Conjuncts(
				charts,
				"a nonzero ideal of A₀ is invertible",
				"a nonzero ideal of A₁ is invertible",
				"a maximal ideal of A₀ is nonzero and the first component of a closed point",
				"a maximal ideal of A₁ is nonzero and the second component of a closed point",
				"a closed point on both charts is cut from the ideal either component generates")
			ring := a.TermAs[RingOps[A]]("field_ring(L)")
			first := a.Have(
				"a maximal ideal of A₁ is nonzero and the first component of a point read from A₁",
				Statement{
					Binders:    "∀m:set(A).",
					Hypotheses: []string{"maximal_ideal(restrict_ring(field_ring(L), A₁), m)"},
					Conclusion: "m ≠ {L.zero} ∧ " +
						"(∃P:prod(set(A), set(A)). curve_closed_point(field_ring(L), A₁, A₀, A₀₁, P) ∧ fst(P) = m)",
				},
				Derive(func(b *Argument) {
					m := b.FixAs[Set[A]]("m")
					maximal := b.Assume()
					read := b.Conjuncts(
						GroupPremises(maximal, parts[3].At(m)),
						"m is nonzero",
						"and the second component of a closed point")
					Q, point := b.UnpackAs[Prod[Set[A], Set[A]]](read[1], "Q")
					exists := b.Have(
						"which read from A₁ has first component m",
						"∃P:prod(set(A), set(A)). curve_closed_point(field_ring(L), A₁, A₀, A₀₁, P) ∧ fst(P) = m",
						Derive(func(c *Argument) {
							c.Take(c.TermAs[Prod[Set[A], Set[A]]]("(snd(Q), fst(Q))"))
							c.Show(
								"the point with its components exchanged",
								By(point, smooth_curve.ClosedPointSwap.At(ring, A0, A1, A01, Q), pairs.Fst))
						}))
					b.Show(
						"m is nonzero and has its point",
						By(read[0], exists))
				}))
			second := a.Have(
				"a maximal ideal of A₀ is nonzero and the second component of a point read from A₁",
				Statement{
					Binders:    "∀m:set(A).",
					Hypotheses: []string{"maximal_ideal(restrict_ring(field_ring(L), A₀), m)"},
					Conclusion: "m ≠ {L.zero} ∧ " +
						"(∃P:prod(set(A), set(A)). curve_closed_point(field_ring(L), A₁, A₀, A₀₁, P) ∧ snd(P) = m)",
				},
				Derive(func(b *Argument) {
					m := b.FixAs[Set[A]]("m")
					maximal := b.Assume()
					read := b.Conjuncts(
						GroupPremises(maximal, parts[2].At(m)),
						"m is nonzero",
						"and the first component of a closed point")
					Q, point := b.UnpackAs[Prod[Set[A], Set[A]]](read[1], "Q")
					exists := b.Have(
						"which read from A₁ has second component m",
						"∃P:prod(set(A), set(A)). curve_closed_point(field_ring(L), A₁, A₀, A₀₁, P) ∧ snd(P) = m",
						Derive(func(c *Argument) {
							c.Take(c.TermAs[Prod[Set[A], Set[A]]]("(snd(Q), fst(Q))"))
							c.Show(
								"the point with its components exchanged",
								By(point, smooth_curve.ClosedPointSwap.At(ring, A0, A1, A01, Q), pairs.Snd))
						}))
					b.Show(
						"m is nonzero and has its point",
						By(read[0], exists))
				}))
			contraction := a.Have(
				"a point read from A₁ on both charts is cut from the ideal either component generates",
				Statement{
					Binders: "∀P:prod(set(A), set(A)).",
					Hypotheses: []string{
						"curve_closed_point(field_ring(L), A₁, A₀, A₀₁, P)",
						"fst(P) ≠ A₁",
						"snd(P) ≠ A₀",
					},
					Conclusion: "fst(P) = A₁ ∩ ideal_span(«overlap», snd(P)) ∧ " +
						"snd(P) = A₀ ∩ ideal_span(«overlap», fst(P))",
				},
				Derive(func(b *Argument) {
					P := b.FixAs[Prod[Set[A], Set[A]]]("P")
					point := b.Assume()
					exchanged := b.TermAs[Prod[Set[A], Set[A]]]("(snd(P), fst(P))")
					b.Show(
						"read the point with its components exchanged",
						By(
							point,
							smooth_curve.ClosedPointSwap.At(ring, A1, A0, A01, P),
							parts[4].At(exchanged),
							pairs.Fst,
							pairs.Snd))
				}))
			a.Show(
				"the conditions from the other chart",
				By(parts[0], parts[1], first, second, contraction))
		}),
})}

// SmoothCurveDedekind — a smooth curve over a finite field lies over its line,
// and its charts meet the chapter's conditions: a nonzero ideal of a chart is
// invertible (smooth_curve.ChartIdealInvertible), a maximal ideal of a chart
// is nonzero and the first component of a closed point
// (smooth_curve.ChartMaximalNonzero, smooth_curve.CurveMaximalClosedPoint),
// and a closed point on both charts is cut from the ideal either component
// generates (smooth_curve.ClosedPointContraction). Chart 1 is chart 0 of the
// curve read from its other chart.
var SmoothCurveDedekind = smoothCurveDedekindThm{family.Add(registry.ProofEntry{
	Name: "SmoothCurveDedekind",
	Key:  "prop_86092eb93c2f2175",
	Build: family.Theorem(Statement{
		Binders:    "∀L:field_on(A). ∀k A₀ A₁ A₀₁:set(A). ∀t:A.",
		Hypotheses: []string{"«scCurve»"},
		Conclusion: "curve_over_line(L, k, t, A₀, A₁, A₀₁) ∧ «dedekindCharts»(A₀, A₁)",
	},
		func(a *Argument, L field.FieldFact[on.L], k, A0, A1, A01 *Expr[Set[A]], t *Expr[A], curve Fact) {
			inverse := a.TermAs[A]("L.inv(t)")
			ring := a.TermAs[RingOps[A]]("field_ring(L)")
			swapped := a.Have(
				"the curve read from its other chart",
				"smooth_finite_curve(L, k, L.inv(t), A₁, A₀, A₀₁)",
				By(curve, smooth_curve.SmoothCurveSwap.Read(L).At(k, A0, A1, A01, t)))
			ideals0 := a.Have(
				"a nonzero ideal of chart 0 is invertible",
				"∀H:set(A). ring_ideal(«chart», H) ∧ H ≠ {L.zero} ⇒ invertible_fractional(field_ring(L), A₀, H)",
				Derive(func(b *Argument) {
					H := b.FixAs[Set[A]]("H")
					nonzero := b.Assume()
					b.Show(
						"a smooth chart is Dedekind",
						By(curve, nonzero, smooth_curve.ChartIdealInvertible.Read(L).At(k, A0, A1, A01, t, H)))
				}))
			ideals1 := a.Have(
				"and so is a nonzero ideal of chart 1",
				Statement{
					Binders:    "∀H:set(A).",
					Hypotheses: []string{"ring_ideal(restrict_ring(field_ring(L), A₁), H) ∧ H ≠ {L.zero}"},
					Conclusion: "invertible_fractional(field_ring(L), A₁, H)",
				},
				Derive(func(b *Argument) {
					H := b.FixAs[Set[A]]("H")
					nonzero := b.Assume()
					b.Show(
						"chart 1 is chart 0 of the curve read from its other chart",
						By(swapped, nonzero, smooth_curve.ChartIdealInvertible.Read(L).At(k, A1, A0, A01, inverse, H)))
				}))
			maximal0 := a.Have(
				"a maximal ideal of chart 0 is nonzero and the first component of a closed point",
				Statement{
					Binders:    "∀m:set(A).",
					Hypotheses: []string{"maximal_ideal(«chart», m)"},
					Conclusion: "m ≠ {L.zero} ∧ (∃P:prod(set(A), set(A)). «scPoint»(P) ∧ fst(P) = m)",
				},
				Derive(func(b *Argument) {
					m := b.FixAs[Set[A]]("m")
					maximal := b.Assume()
					b.Show(
						"the zero ideal of a chart is not maximal, and a maximal ideal has its closed point",
						By(
							curve,
							maximal,
							smooth_curve.SmoothCurveOverLine.Read(L).At(k, A0, A1, A01, t),
							smooth_curve.ChartMaximalNonzero.Read(L).At(k, A0, A1, A01, t, m),
							smooth_curve.CurveMaximalClosedPoint.Read(L).At(k, A0, A1, A01, t, m)))
				}))
			maximal1 := a.Have(
				"a maximal ideal of chart 1 is nonzero and the second component of a closed point",
				Statement{
					Binders:    "∀m:set(A).",
					Hypotheses: []string{"maximal_ideal(restrict_ring(field_ring(L), A₁), m)"},
					Conclusion: "m ≠ {L.zero} ∧ (∃P:prod(set(A), set(A)). «scPoint»(P) ∧ snd(P) = m)",
				},
				Derive(func(b *Argument) {
					m := b.FixAs[Set[A]]("m")
					maximal := b.Assume()
					nonzero := b.Have(
						"the zero ideal of chart 1 is not maximal",
						"m ≠ {L.zero}",
						By(
							swapped,
							maximal,
							smooth_curve.SmoothCurveOverLine.Read(L).At(k, A1, A0, A01, inverse),
							smooth_curve.ChartMaximalNonzero.Read(L).At(k, A1, A0, A01, inverse, m)))
					Q, point := b.ObtainAs[Prod[Set[A], Set[A]]](
						"m is the first component of a point read from chart 1",
						"∃Q:prod(set(A), set(A)). curve_closed_point(field_ring(L), A₁, A₀, A₀₁, Q) ∧ fst(Q) = m",
						By(
							swapped,
							maximal,
							smooth_curve.SmoothCurveOverLine.Read(L).At(k, A1, A0, A01, inverse),
							smooth_curve.CurveMaximalClosedPoint.Read(L).At(k, A1, A0, A01, inverse, m)),
						Named("Q"))
					exists := b.Have(
						"which is a closed point with second component m",
						"∃P:prod(set(A), set(A)). «scPoint»(P) ∧ snd(P) = m",
						Derive(func(c *Argument) {
							c.Take(c.TermAs[Prod[Set[A], Set[A]]]("(snd(Q), fst(Q))"))
							c.Show(
								"read with its components exchanged",
								By(point, smooth_curve.ClosedPointSwap.At(ring, A1, A0, A01, Q), pairs.Fst, pairs.Snd))
						}))
					b.Show(
						"m is nonzero and has its closed point",
						By(nonzero, exists))
				}))
			contraction := a.Have(
				"a closed point on both charts is cut from the ideal either component generates",
				Statement{
					Binders:    "∀P:prod(set(A), set(A)).",
					Hypotheses: []string{"«scPoint»(P)", "fst(P) ≠ A₀", "snd(P) ≠ A₁"},
					Conclusion: "fst(P) = A₀ ∩ ideal_span(«overlap», snd(P)) ∧ " +
						"snd(P) = A₁ ∩ ideal_span(«overlap», fst(P))",
				},
				Derive(func(b *Argument) {
					P := b.FixAs[Prod[Set[A], Set[A]]]("P")
					point := b.Assume()
					b.Show(
						"the contraction at a closed point of a smooth curve",
						By(
							curve,
							point,
							smooth_curve.SmoothCurveOverLine.Read(L).At(k, A0, A1, A01, t),
							algebraic_curve.CurveLatticeData.Read(L).At(k, A0, A1, A01, t),
							smooth_curve.ClosedPointContraction.Read(L).At(A0, A1, A01, t, P)))
				}))
			a.Show(
				"the curve over its line, and the conditions on its charts",
				By(
					curve,
					smooth_curve.SmoothCurveOverLine.Read(L).At(k, A0, A1, A01, t),
					ideals0,
					ideals1,
					maximal0,
					maximal1,
					contraction))
		}),
})}

// dedekindParts reads the conditions on the two charts apart, in the order
// the chapter's table states them.
func dedekindParts(a *Argument, charts Fact) []Fact {
	return a.Conjuncts(
		charts,
		"a nonzero ideal of chart 0 is invertible",
		"a nonzero ideal of chart 1 is invertible",
		"a maximal ideal of chart 0 is nonzero and the first component of a closed point",
		"a maximal ideal of chart 1 is nonzero and the second component of a closed point",
		"a closed point on both charts is cut from the ideal either component generates")
}

// otherChart reads the curve from its other chart: it lies over the line of
// L.inv(t), chart 1 first, and its charts in that order meet the same
// conditions.
func otherChart(
	a *Argument,
	L field.FieldFact[on.L],
	k, A0, A1, A01 *Expr[Set[A]],
	t *Expr[A],
	line, charts Fact,
) (Fact, Fact) {
	swappedLine := a.Have(
		"the curve read from its other chart lies over the line of L.inv(t)",
		"curve_over_line(L, k, L.inv(t), A₁, A₀, A₀₁)",
		By(line, algebraic_curve.CurveSwap.Read(L).At(k, A0, A1, A01, t)))
	swappedCharts := a.Have(
		"and its charts, read in that order, meet the same conditions",
		"«dedekindCharts»(A₁, A₀)",
		By(charts, DedekindChartsSwap.At(a.TermAs[FieldOps[A]]("L"), A0, A1, A01)))
	return swappedLine, swappedCharts
}
