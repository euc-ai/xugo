package regular_point

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ideal_factorization"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/quotient_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_ideal"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/scheme/algebraic_curve"
	br "github.com/euc-ai/xugo/library/proofs/scheme/biaffine_rational_point"
	"github.com/euc-ai/xugo/library/proofs/scheme/lattice_pair_twist"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/registry"
)

// ClosedPointChartConstants — both ideals of a regular point P are finitely
// generated in their charts, and each holds its chart's coordinate, t on the
// first chart and 1/t on the second, minus a constant. Each ideal is its whole
// chart or a rational ideal of it; the chart's nonzero ideals have finite
// colength over k, so a nonzero ideal is finitely generated, and the zero
// ideal generates itself; a rational ideal holds every member of the chart
// minus its residue, and the whole chart holds the coordinate minus zero.
var ClosedPointChartConstants = closedPointChartConstantsThm{family.Add(registry.ProofEntry{
	Name: "ClosedPointChartConstants",
	Key:  "prop_3acba94c57401d01",
	Build: family.Sections(Statement{
		Binders: "∀L:field_on(A). ∀k A₀ A₁ A₀₁:set(A). ∀t:A. ∀P:prod(set(A), set(A)).",
		Hypotheses: []string{
			"«rpCurve»",
			"«rpPoint»(P)",
		},
		Conclusion: "∃J T:set(A). ∃c d:A. " +
			"    finite(J) ∧ " +
			"    J ⊆ A₀ ∧ " +
			"    fst(P) = ideal_span(restrict_ring(field_ring(L), A₀), J) ∧ " +
			"    finite(T) ∧ " +
			"    T ⊆ A₁ ∧ " +
			"    snd(P) = ideal_span(restrict_ring(field_ring(L), A₁), T) ∧ " +
			"    c ∈ k ∧ " +
			"    d ∈ k ∧ " +
			"    L.sub(t, c) ∈ fst(P) ∧ " +
			"    L.sub(L.inv(t), d) ∈ snd(P)",
	}, func(ctx *Script, headline string) *GoalStackNode {
		// The first ideal of a rational point is its whole first chart or a
		// rational ideal of that chart.
		component := ctx.Lemma(Statement{
			Binders: "∀L:field_on(A). ∀k A₀ A₁ A₀₁:set(A). ∀P:prod(set(A), set(A)).",
			Hypotheses: []string{
				"subfield(L, k)",
				"subring(field_ring(L), A₀)",
				"subring(field_ring(L), A₁)",
				"k ⊆ A₀",
				"k ⊆ A₁",
				"biaffine_rational_point(restrict_ring(field_ring(L), A₀₁), k, A₀, A₁, P)",
			},
			Conclusion: "fst(P) = A₀ ∨ rational_ideal(field_ring(L), k, A₀, fst(P))",
		}, func(
			a *Argument,
			L field.FieldFact[on.L],
			k, A0, A1, A01 *Expr[Set[A]],
			P *Expr[_LatticePair],
			data Fact,
		) {
			selected := a.Have(
				"the ideal P selects is rational in the chart it selects",
				"rational_ideal(field_ring(L), k, point_chart(A₀, A₁, P), point_ideal(A₀, P))",
				By(data, br.RationalPointChart.Read(L).At(k, A0, A1, A01, P)))
			a.Cases(a.TermAs[Bool]("fst(P) = A₀"))
			a.When(
				"the first ideal is the whole first chart",
				func(b *Argument, whole Fact) {
					b.Show(
						"it is the whole chart",
						By(Normalized, whole))
				})
			a.Otherwise(
				"a proper first ideal is the one P selects",
				func(b *Argument, proper Fact) {
					first := b.Have(
						"P selects the first chart and its first ideal",
						"point_chart(A₀, A₁, P) = A₀ ∧ point_ideal(A₀, P) = fst(P)",
						Simp(Fwd(br.PointChartDef), Fwd(br.PointIdealDef)),
						By(proper))
					b.Show(
						"so the first ideal is rational in the first chart",
						By(Normalized, selected, first))
				})
		})

		// An ideal H of a chart S that is the whole chart or a rational ideal
		// of it is finitely generated, and holds x minus a constant for a
		// given x of S.
		generators := ctx.Lemma(Statement{
			Binders: "∀L:field_on(A). ∀k S H:set(A). ∀x:A.",
			Hypotheses: []string{
				"subfield(L, k)",
				"subring(field_ring(L), S)",
				"k ⊆ S",
				"x ∈ S",
				"∀I:set(A). " +
					"    ring_ideal(restrict_ring(field_ring(L), S), I) ∧ I ≠ {L.zero} ⇒ " +
					"    finite_dimensional(restrict_ring(field_ring(L), k), " +
					"        quotient_module(restrict_module(regular_module(field_ring(L)), S), I))",
				"H = S ∨ rational_ideal(field_ring(L), k, S, H)",
			},
			Conclusion: "∃J:set(A). ∃c:A. " +
				"    finite(J) ∧ " +
				"    J ⊆ S ∧ " +
				"    H = ideal_span(restrict_ring(field_ring(L), S), J) ∧ " +
				"    c ∈ k ∧ " +
				"    L.sub(x, c) ∈ H",
		}, func(a *Argument, L field.FieldFact[on.L], k, S, H *Expr[Set[A]], x *Expr[A], h Fact) {
			ops := a.TermAs[FieldOps[A]]("L")
			ring := a.TermAs[RingOps[A]]("field_ring(L)")
			chart := a.TermAs[RingOps[A]]("restrict_ring(field_ring(L), S)")
			zero := a.TermAs[A]("L.zero")
			chartRing := a.Have(
				"the chart is a commutative ring with carrier S",
				"comm_ring_on(restrict_ring(field_ring(L), S)) ∧ restrict_ring(field_ring(L), S).carrier = S",
				By(
					L,
					h,
					field.RingOn.At(ops),
					comm_ring.SubringRingOn.At(ring, S),
					module_record.RestrictRingDef.At(ring, S),
					module_record.RingCarrierDef))
			ideal := a.Have(
				"H is an ideal of the chart, the whole chart or a rational ideal",
				"ring_ideal(restrict_ring(field_ring(L), S), H)",
				By(
					Normalized,
					h,
					chartRing,
					ring_ideal.CarrierIdeal.At(chart),
					quotient_ring.RationalIdealDef.At(ring, k, S, H)))
			inside := a.Have(
				"H lies in the chart",
				"H ⊆ S",
				By(ideal, chartRing, ring_ideal.IdealSubset.At(chart, H)))
			nonzero := a.Have(
				"a nonzero H is finitely generated, its chart's nonzero ideals having finite colength",
				"H ≠ {L.zero} ⇒ ∃G:set(A). finite(G) ∧ G ⊆ H ∧ H = ideal_span(restrict_ring(field_ring(L), S), G)",
				By(h, ideal, ideal_factorization.FiniteColengthFinitelyGenerated.Read(L).At(S, k, H)))
			zeroIdeal := a.Have(
				"the zero ideal generates itself",
				"H = {L.zero} ⇒ finite(H) ∧ H = ideal_span(restrict_ring(field_ring(L), S), H)",
				By(ideal, finite_set.FiniteSing, ring_ideal.SpanOfIdeal.At(chart, H)))
			generated := a.Have(
				"either way H has finitely many generators in the chart",
				"∃J:set(A). finite(J) ∧ J ⊆ S ∧ H = ideal_span(restrict_ring(field_ring(L), S), J)",
				By(inside, nonzero, zeroIdeal, set_order.SubsetTrans))
			zeroResidue := a.Have(
				"zero is a constant, and x minus zero lies in the chart",
				"L.zero ∈ k ∧ x + -L.zero ∈ S",
				BySets(
					L,
					h,
					field.SubfieldSubring.At(ops, k),
					comm_ring.SubringZero.At(ring, k),
					comm_ring.SubringNeg.At(ring, S, zero),
					comm_ring.SubringAdd.At(ring, S, x, a.TermAs[A]("-L.zero")),
					field.FieldRingDef.At(ops)))
			_, residue := a.ObtainAs[A](
				"H holds x plus the negative of a constant: its residue, or zero in the whole chart",
				"∃c:A. c ∈ k ∧ x + -c ∈ H",
				By(h, zeroResidue, quotient_ring.RationalIdealDef.At(ring, k, S, H), field.FieldRingDef.At(ops)),
				Named("c"))
			members := a.Have(
				"x and the constant lie in L",
				"x ∈ L.carrier ∧ c ∈ L.carrier",
				BySets(h, residue, comm_ring.SubringDef.At(ring, S), field.FieldRingDef.At(ops)))
			difference := a.Have(
				"which is x minus the constant",
				"L.sub(x, c) = x + -c",
				ByArith(L, members))
			a.Show(
				"finitely many generators and a constant residue",
				By(generated, residue, difference))
		})

		return ctx.Theorem(headline, func(
			a *Argument,
			L field.FieldFact[on.L],
			k, A0, A1, A01 *Expr[Set[A]],
			t *Expr[A],
			P *Expr[_LatticePair],
			curve, point Fact,
		) {
			ops := a.TermAs[FieldOps[A]]("L")
			fstP, sndP := a.TermAs[Set[A]]("fst(P)"), a.TermAs[Set[A]]("snd(P)")
			charts := a.Have(
				"the charts are subrings holding k, the first holding t and the second 1/t",
				"subfield(L, k) ∧ "+
					"subring(field_ring(L), A₀) ∧ "+
					"subring(field_ring(L), A₁) ∧ "+
					"k ⊆ A₀ ∧ "+
					"k ⊆ A₁ ∧ "+
					"t ∈ A₀ ∧ "+
					"L.inv(t) ∈ A₁",
				BySets(curve, algebraic_curve.CurveOverItsLine.Read(L).At(k, A0, A1, A01, t)))
			rational := a.Have(
				"P is a rational point of the two charts, taken in either order",
				"biaffine_rational_point(restrict_ring(field_ring(L), A₀₁), k, A₀, A₁, P) ∧ "+
					"biaffine_rational_point(restrict_ring(field_ring(L), A₀₁), k, A₁, A₀, (snd(P), fst(P)))",
				By(
					point,
					lattice_pair_twist.BiaffineRegularPointDef.At(
						a.TermAs[RingOps[A]]("field_ring(L)"), k, A0, A1, A01, P),
					br.RationalPointSwap.At(a.TermAs[RingOps[A]]("restrict_ring(field_ring(L), A₀₁)"), k, A0, A1, P)))
			exchange := a.Have(
				"exchanging the charts makes the second ideal first",
				"fst((snd(P), fst(P))) = snd(P)",
				By(pairs.Fst.At(sndP, fstP)))
			first := a.Have(
				"the first ideal is the whole first chart or a rational ideal of it",
				"fst(P) = A₀ ∨ rational_ideal(field_ring(L), k, A₀, fst(P))",
				By(L, charts, rational, At(component, ops, k, A0, A1, A01, P)))
			second := a.Have(
				"so is the second, P read with its charts exchanged",
				"snd(P) = A₁ ∨ rational_ideal(field_ring(L), k, A₁, snd(P))",
				By(
					Normalized,
					L,
					charts,
					rational,
					exchange,
					At(component, ops, k, A1, A0, A01, a.TermAs[_LatticePair]("(snd(P), fst(P))"))))
			colength := a.Have(
				"nonzero ideals of either chart have finite colength over k",
				"∀I:set(A). "+
					"    (ring_ideal(restrict_ring(field_ring(L), A₀), I) ∧ I ≠ {L.zero} ⇒ "+
					"        finite_dimensional(«rpScalars», "+
					"            quotient_module(restrict_module(regular_module(field_ring(L)), A₀), I))) ∧ "+
					"    (ring_ideal(restrict_ring(field_ring(L), A₁), I) ∧ I ≠ {L.zero} ⇒ "+
					"        finite_dimensional(«rpScalars», "+
					"            quotient_module(restrict_module(regular_module(field_ring(L)), A₁), I)))",
				Derive(func(b *Argument) {
					I := b.FixAs[Set[A]]("I")
					b.Show(
						"the charts of a curve over the line have finite colengths",
						By(curve, algebraic_curve.NonzeroIdealFiniteColength.Read(L).At(k, A0, A1, A01, t, I)))
				}))
			firstIdeal := a.Have(
				"the first ideal is finitely generated and holds t minus a constant",
				"∃J:set(A). ∃c:A. "+
					"    finite(J) ∧ "+
					"    J ⊆ A₀ ∧ "+
					"    fst(P) = ideal_span(restrict_ring(field_ring(L), A₀), J) ∧ "+
					"    c ∈ k ∧ "+
					"    L.sub(t, c) ∈ fst(P)",
				By(L, charts, first, colength, At(generators, ops, k, A0, fstP, t)))
			secondIdeal := a.Have(
				"the second ideal is finitely generated and holds 1/t minus a constant",
				"∃J:set(A). ∃c:A. "+
					"    finite(J) ∧ "+
					"    J ⊆ A₁ ∧ "+
					"    snd(P) = ideal_span(restrict_ring(field_ring(L), A₁), J) ∧ "+
					"    c ∈ k ∧ "+
					"    L.sub(L.inv(t), c) ∈ snd(P)",
				By(L, charts, second, colength, At(generators, ops, k, A1, sndP, a.TermAs[A]("L.inv(t)"))))
			a.Show(
				"the two generating sets and the two constants",
				By(firstIdeal, secondIdeal))
		})
	}),
})}
