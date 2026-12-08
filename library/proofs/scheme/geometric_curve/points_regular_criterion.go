package geometric_curve

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/fractional_ideal"
	"github.com/euc-ai/xugo/library/proofs/scheme/algebraic_curve"
	"github.com/euc-ai/xugo/library/proofs/scheme/biaffine_rational_point"
	"github.com/euc-ai/xugo/library/proofs/scheme/closed_divisor"
	"github.com/euc-ai/xugo/library/proofs/scheme/invertible_lattice_pair"
	"github.com/euc-ai/xugo/library/proofs/scheme/lattice_pair"
	"github.com/euc-ai/xugo/library/proofs/scheme/lattice_pair_twist"
	"github.com/euc-ai/xugo/library/proofs/scheme/smooth_curve"
)

// Once each maximal chart ideal is rational and invertible, closed points
// are precisely regular points. The ideal spans on the overlap are also
// their spans in the regular module of the function field.
func regularPointCriterion(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀L:field_on(A). ∀k A₀ A₁ A₀₁:set(A). ∀t:A. ∀P:prod(set(A),set(A)).",
		Hypotheses: []string{
			"curve_over_line(L,k,t,A₀,A₁,A₀₁)",
			"∀H:set(A). " +
				"    maximal_ideal(«chart0»,H) ⇒ " +
				"    rational_ideal(«overlap»,k,A₀,H) ∧ invertible_fractional(field_ring(L),A₀,H)",
			"∀H:set(A). " +
				"    maximal_ideal(«chart1»,H) ⇒ " +
				"    rational_ideal(«overlap»,k,A₁,H) ∧ invertible_fractional(field_ring(L),A₁,H)",
		},
		Conclusion: "«closed» ⇔ biaffine_regular_point(field_ring(L),k,A₀,A₁,A₀₁,P)",
		Abbrev: Abbrev{
			{Name: "overlap", Text: "restrict_ring(field_ring(L),A₀₁)"},
			{Name: "chart0", Text: "restrict_ring(field_ring(L),A₀)"},
			{Name: "chart1", Text: "restrict_ring(field_ring(L),A₁)"},
			{Name: "vectors", Text: "regular_module(field_ring(L))"},
			{Name: "closed", Text: "curve_closed_point(field_ring(L),A₀,A₁,A₀₁,P)"},
			{Name: "rational", Text: "biaffine_rational_point(«overlap»,k,A₀,A₁,P)"},
			{Name: "invPair", Text: "invertible_lattice_pair(field_ring(L),A₀,A₁,A₀₁,P)"},
			{Name: "max0", Text: "maximal_ideal(«chart0»,fst(P))"},
			{Name: "max1", Text: "maximal_ideal(«chart1»,snd(P))"},
			{Name: "rat0", Text: "rational_ideal(«overlap»,k,A₀,fst(P))"},
			{Name: "rat1", Text: "rational_ideal(«overlap»,k,A₁,snd(P))"},
			{Name: "inv0", Text: "invertible_fractional(field_ring(L),A₀,fst(P))"},
			{Name: "inv1", Text: "invertible_fractional(field_ring(L),A₁,snd(P))"},
		},
	}, func(
		a *Argument,
		L field.FieldFact[on.L],
		k, A0, A1, A01 *Expr[Set[A]],
		t *Expr[A],
		P *Expr[Prod[Set[A], Set[A]]],
		data Fact,
	) {
		R := a.TermAs[module_record.RingOps[A]]("field_ring(L)")
		O := a.TermAs[module_record.RingOps[A]]("«overlap»")
		V := a.TermAs[module_record.ModuleOps[A, A]]("«vectors»")
		fst := a.TermAs[Set[A]]("fst(P)")
		snd := a.TermAs[Set[A]]("snd(P)")
		closedDef := smooth_curve.CurveClosedPointDef.At(R, A0, A1, A01, P)
		rationalDef := biaffine_rational_point.BiaffineRationalPointDef.At(O, k, A0, A1, P)
		charts := a.Have(
			"the two subrings of the overlap give a biaffine datum",
			"subring(field_ring(L),A₀) ∧ "+
				"subring(field_ring(L),A₁) ∧ "+
				"subring(field_ring(L),A₀₁) ∧ "+
				"A₀⊆A₀₁ ∧ "+
				"A₁⊆A₀₁ ∧ "+
				"biaffine(«overlap»,A₀,A₁,t,L.inv(t))",
			By(data, algebraic_curve.CurveOverItsLine.Read(L).At(k, A0, A1, A01, t)))
		constants := a.Have(
			"the constants lie in both charts",
			"subfield(L,k) ∧ k⊆A₀ ∧ k⊆A₁",
			BySets(data, algebraic_curve.CurveLatticeData.Read(L).At(k, A0, A1, A01, t)))
		overlapField := a.Have(
			"the constants are a subfield of the overlap",
			"ring_subfield(«overlap»,L.inv,k)",
			By(constants, field.SubfieldRingSubfield.Read(L).At(k, A01)))
		rings := a.Have(
			"restricting through the overlap gives the same chart rings",
			"restrict_ring(«overlap»,A₀)=«chart0» ∧ restrict_ring(«overlap»,A₁)=«chart1»",
			By(module_record.RestrictRingTwice.At(R, A01, A0), module_record.RestrictRingTwice.At(R, A01, A1)))
		units := a.Have(
			"each whole chart is an invertible fractional ideal",
			"invertible_fractional(field_ring(L),A₀,A₀) ∧ invertible_fractional(field_ring(L),A₁,A₁)",
			By(
				charts,
				fractional_ideal.SubringInvertible.Read(L).At(A0),
				fractional_ideal.SubringInvertible.Read(L).At(A1)))
		closedOfRational := a.Have(
			"a rational point has maximal proper components",
			"«rational» ⇒ «closed»",
			Derive(func(b *Argument) {
				rp := b.Assume()
				maximal := b.Have(
					"every proper component is maximal over the overlap",
					"(fst(P)≠A₀ ⇒ maximal_ideal(restrict_ring(«overlap»,A₀),fst(P))) ∧ "+
						"(snd(P)≠A₁ ⇒ maximal_ideal(restrict_ring(«overlap»,A₁),snd(P)))",
					By(
						charts,
						constants,
						overlapField,
						rp,
						biaffine_rational_point.RationalPointMaximal.At(
							O, A0, A1, t, b.TermAs[A]("L.inv(t)"), k, b.TermAs[Fun[A, A]]("L.inv"), P)))
				actual := b.Have(
					"these are the maximal ideals in the chart rings",
					"(fst(P)≠A₀ ⇒ «max0») ∧ (snd(P)≠A₁ ⇒ «max1»)",
					By(Normalized, maximal, rings))
				b.Show(
					"the remaining gluing conditions already hold at a rational point",
					By(actual, rp, rationalDef, closedDef))
			}))
		rationalOfClosed := a.Have(
			"a closed point is rational and its chart ideals are invertible",
			"«closed» ⇒ «rational» ∧ «inv0» ∧ «inv1»",
			Derive(func(b *Argument) {
				cp := b.Assume()
				left := b.Have(
					"the first component is the chart or maximal",
					"fst(P)=A₀ ∨ «max0»",
					By(cp, closedDef))
				leftMax := b.Have(
					"a maximal first component is rational and invertible",
					"«max0» ⇒ «rat0» ∧ «inv0»",
					By(data))
				leftRat := b.Have(
					"the first component satisfies both conditions",
					"(fst(P)=A₀ ∨ «rat0») ∧ «inv0»",
					By(Normalized, left, leftMax, units))
				right := b.Have(
					"the second component is the chart or maximal",
					"snd(P)=A₁ ∨ «max1»",
					By(cp, closedDef))
				rightMax := b.Have(
					"a maximal second component is rational and invertible",
					"«max1» ⇒ «rat1» ∧ «inv1»",
					By(data))
				rightRat := b.Have(
					"the second component satisfies both conditions",
					"(snd(P)=A₁ ∨ «rat1») ∧ «inv1»",
					By(Normalized, right, rightMax, units))
				b.Show(
					"the closed point supplies the remaining overlap conditions",
					By(cp, leftRat, rightRat, closedDef, rationalDef))
			}))
		invertible := a.Have(
			"the invertible components glue as an invertible lattice pair",
			"«closed» ⇒ «invPair»",
			Derive(func(b *Argument) {
				cp := b.Assume()
				fractions := b.Have(
					"both components are invertible",
					"«inv0» ∧ «inv1»",
					By(cp, rationalOfClosed))
				inside := b.Have(
					"both chart ideals lie in the overlap",
					"fst(P)⊆A₀₁ ∧ snd(P)⊆A₀₁",
					BySets(cp, charts, closed_divisor.ClosedPointInCharts.At(R, A0, A1, A01, P)))
				ambient := b.Have(
					"the functions form a module over the overlap",
					"module_on(«overlap»,«vectors»)",
					By(charts, field.RingOn.Read(L), module.RegularModuleOverSubring.At(R, A01)))
				subs := b.Have(
					"the fractional ideals are chart submodules",
					"submodule(restrict_ring(«overlap»,A₀),«vectors»,fst(P)) ∧ "+
						"submodule(restrict_ring(«overlap»,A₁),«vectors»,snd(P))",
					By(
						Normalized,
						fractions,
						rings,
						fractional_ideal.InvertibleFractionalDef.At(R, A0, fst),
						fractional_ideal.InvertibleFractionalDef.At(R, A1, snd)))
				agree := b.Have(
					"their equal ideal spans are their module spans",
					"module_span(«overlap»,«vectors»,fst(P))=module_span(«overlap»,«vectors»,snd(P))",
					By(
						cp,
						inside,
						charts,
						closedDef,
						fractional_ideal.SpanInSubringIsIdealSpan.Read(L).At(A01, fst),
						fractional_ideal.SpanInSubringIsIdealSpan.Read(L).At(A01, snd)))
				pair := b.Have(
					"the chart modules glue on the overlap",
					"lattice_pair(«overlap»,A₀,A₁,«vectors»,P)",
					By(ambient, subs, agree, lattice_pair.LatticePairDef.At(O, A0, A1, V, P)))
				b.Show(
					"the lattice pair has invertible chart ideals",
					By(pair, fractions, invertible_lattice_pair.InvertibleLatticePairDef.At(R, A0, A1, A01, P)))
			}))
		a.Show(
			"regularity is rationality together with invertibility",
			By(
				closedOfRational,
				rationalOfClosed,
				invertible,
				lattice_pair_twist.BiaffineRegularPointDef.At(R, k, A0, A1, A01, P)))
	})
}
