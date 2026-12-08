package regular_point

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	rh "github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_ideal"
	br "github.com/euc-ai/xugo/library/proofs/scheme/biaffine_rational_point"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// AffineChartResidue — at a regular point of chart zero the residue map
// restricts to a k-character of the chart with kernel the first point ideal.
var AffineChartResidue = affineChartResidueThm{family.Add(registry.ProofEntry{
	Name: "AffineChartResidue",
	Key:  "prop_64a9380fa945c1dd",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀k A₀ A₁ A₀₁:set(A). ∀t:A. ∀P:prod(set(A),set(A)).",
		Hypotheses: []string{
			"curve_over_line(L,k,t,A₀,A₁,A₀₁)",
			"biaffine_regular_point(field_ring(L),k,A₀,A₁,A₀₁,P)",
			"fst(P)≠A₀",
		},
		Conclusion: "A₀ ⊆ «local» ∧ " +
			"ring_homomorphism( " +
			"    restrict_ring(field_ring(L),A₀),restrict_ring(field_ring(L),k),«rpEvaluation»(P)) ∧ " +
			"(∀c:A. c ∈ k ⇒ «rpEvaluation»(P,c)=c) ∧ " +
			"ring_kernel(L.zero,A₀,«rpEvaluation»(P))=fst(P)",
	}, func(
		a *Argument,
		L field.FieldFact[on.L],
		k, A0, A1, A01 *Expr[Set[A]],
		t *Expr[A],
		P *Expr[Prod[Set[A], Set[A]]],
		curve, regular, onChart Fact,
	) {
		R := a.TermAs[RingOps[A]]("field_ring(L)")
		local := a.TermAs[Set[A]]("«local»")
		T := a.TermAs[RingOps[A]]("restrict_ring(field_ring(L),k)")
		O := a.TermAs[RingOps[A]]("restrict_ring(field_ring(L),«local»)")
		ev := a.TermAs[Fun[A, A]]("«rpEvaluation»(P)")
		zero := a.TermAs[A]("L.zero")
		chartData := a.Simplified(GroupPremises(curve, Read(CurveChartData, L).At(k, A0, A1, A01, t)))
		component := a.Have(
			"the selected chart and ideal are the first components",
			"point_chart(A₀,A₁,P)=A₀ ∧ point_ideal(A₀,P)=fst(P)",
			Simp(Fwd(br.PointChartDef), Fwd(br.PointIdealDef)),
			By(onChart))
		localizes := a.Have(
			"the first chart is contained in the local ring",
			"A₀ ⊆ «local» ∧ subring(field_ring(L),A₀)",
			By(component, chartData, regular, RegularPointLocalRing.Read(L).AsFact().At(k, A0, A1, A01, P)))
		residue := a.Have(
			"local evaluation is a ring map fixing k with the expected kernel",
			"ring_homomorphism( "+
				"    restrict_ring(field_ring(L),«local»),restrict_ring(field_ring(L),k),«rpEvaluation»(P)) ∧ "+
				"(∀c:A. c ∈ k ⇒ «rpEvaluation»(P,c)=c) ∧ "+
				"{x:A | x ∈ «local» ∧ «rpEvaluation»(P,x)=L.zero}=«maximal»",
			By(curve, regular, RegularPointOrderAndFiltration.Read(L).At(k, A0, A1, A01, t, P)))
		hom := a.Have(
			"restrict local evaluation to the first chart",
			"ring_homomorphism( "+
				"    restrict_ring(field_ring(L),A₀),restrict_ring(field_ring(L),k),«rpEvaluation»(P))",
			By(
				residue,
				localizes,
				comm_ring.SubringRestrict.At(R, A0, local),
				module_record.RestrictRingTwice.At(R, local, A0),
				rh.RingHomRestrictSource.At(O, T, ev, A0)))
		inside := a.Have(
			"the first ideal lies in its chart",
			"fst(P) ⊆ A₀",
			By(
				component,
				chartData,
				regular,
				RegularPointLocalRing.Read(L).AsFact().At(k, A0, A1, A01, P),
				ring_ideal.MaximalIdealIdeal.At(
					a.TermAs[RingOps[A]]("restrict_ring(field_ring(L),A₀)"), a.TermAs[Set[A]]("fst(P)")),
				ring_ideal.IdealSubset.At(
					a.TermAs[RingOps[A]]("restrict_ring(field_ring(L),A₀)"), a.TermAs[Set[A]]("fst(P)")),
				module_record.RestrictRingDef.At(R, A0)))
		generated := a.Have(
			"the local kernel contains the chart ideal",
			"point_ideal(A₀,P) ⊆ «maximal»",
			Cite(ring_ideal.SpanContains))
		kernel := a.Have(
			"the kernel on chart zero is exactly the first point ideal",
			"ring_kernel(L.zero,A₀,«rpEvaluation»(P))=fst(P)",
			Simp(Fwd(set_basic.Extension), Fwd(rh.RingKernelDef)),
			Derive(func(b *Argument) {
				x := b.FixAs[A]("x")
				b.Show(
					"vanishing on the chart detects its point ideal",
					BySets(
						residue,
						curve,
						regular,
						component,
						inside,
						generated,
						EvaluationZeroInIdeal.Read(L).At(k, A0, A1, A01, t, P, x)))
			}))
		a.Show(
			"the restricted map gives the point character and kernel",
			By(localizes, hom, residue, kernel))
		_ = zero
	}),
})}
