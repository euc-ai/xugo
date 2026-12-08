package regular_point

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_ideal"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/scheme/algebraic_curve"
	br "github.com/euc-ai/xugo/library/proofs/scheme/biaffine_rational_point"
	"github.com/euc-ai/xugo/library/proofs/scheme/lattice_pair"
	"github.com/euc-ai/xugo/library/proofs/scheme/lattice_pair_twist"
	"github.com/euc-ai/xugo/library/registry"
)

// InverseCoordinateAtInfinity — at a regular point outside the first chart,
// the inverse coordinate belongs to the local ring and has zero residue.
var InverseCoordinateAtInfinity = inverseCoordinateAtInfinityThm{family.Add(registry.ProofEntry{
	Name: "InverseCoordinateAtInfinity",
	Key:  "prop_2e6fb846d66d6dfc",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀k A₀ A₁ A₀₁:set(A). ∀t:A. ∀P:prod(set(A),set(A)).",
		Hypotheses: []string{
			"curve_over_line(L,k,t,A₀,A₁,A₀₁)",
			"biaffine_regular_point(field_ring(L),k,A₀,A₁,A₀₁,P)",
			"fst(P)=A₀",
		},
		Conclusion: "L.inv(t) ∈ «local» ∧ «rpEvaluation»(P,L.inv(t))=L.zero",
	}, func(
		a *Argument,
		L field.FieldFact[on.L],
		k, A0, A1, A01 *Expr[Set[A]],
		t *Expr[A],
		P *Expr[Prod[Set[A], Set[A]]],
		curve, regular, outside Fact,
	) {
		R := a.TermAs[RingOps[A]]("field_ring(L)")
		O := a.TermAs[RingOps[A]]("«overlap»")
		s := a.TermAs[A]("L.inv(t)")
		inv := a.TermAs[Fun[A, A]]("L.inv")
		opp := a.TermAs[Prod[Set[A], Set[A]]]("(snd(P),fst(P))")
		datum := a.Have(
			"the two charts contain the constants and glue along the overlap",
			"biaffine(«overlap»,A₀,A₁,t,L.inv(t)) ∧ subfield(L,k) ∧ k ⊆ A₀ ∧ k ⊆ A₁",
			BySets(curve, algebraic_curve.CurveLatticeData.Read(L).At(k, A0, A1, A01, t)))
		swap := a.Have(
			"the inverse coordinate is the coordinate in the opposite presentation",
			"biaffine(«overlap»,A₁,A₀,L.inv(t),t) ∧ ring_subfield(«overlap»,L.inv,k)",
			By(
				datum,
				lattice_pair.BiaffineSwap.At(O, A0, A1, t, s),
				field.SubfieldRingSubfield.Read(L).At(k, A01)))
		rational := a.Have(
			"the point is rational in the opposite presentation",
			"biaffine_rational_point(«overlap»,k,A₁,A₀,(snd(P),fst(P)))",
			By(
				regular,
				lattice_pair_twist.BiaffineRegularPointDef.At(R, k, A0, A1, A01, P),
				br.RationalPointSwap.At(O, k, A0, A1, P)))
		reverseParts := a.Have(
			"the components of the exchanged pair are reversed",
			"fst((snd(P),fst(P)))=snd(P) ∧ snd((snd(P),fst(P)))=fst(P)",
			Simp(Fwd(pairs.Fst), Fwd(pairs.Snd)),
			Basic())
		inIdeal := a.Have(
			"a point off the first chart contains the inverse coordinate",
			"L.inv(t) ∈ point_ideal(A₀,P)",
			Simp(Fwd(br.PointIdealDef)),
			By(
				reverseParts,
				datum,
				swap,
				rational,
				outside,
				br.RationalPointOverlap.At(O, A1, A0, s, t, k, inv, opp)))
		kernel := a.Have(
			"the local maximal ideal is the kernel of the residue map",
			"{x:A | x ∈ «local» ∧ «rpEvaluation»(P,x)=L.zero}=«maximal»",
			By(curve, regular, RegularPointOrderAndFiltration.Read(L).At(k, A0, A1, A01, t, P)))
		contains := a.Have(
			"the local maximal ideal contains the chart ideal",
			"point_ideal(A₀,P) ⊆ «maximal»",
			Cite(ring_ideal.SpanContains))
		a.Show(
			"the inverse coordinate therefore has zero residue",
			BySets(inIdeal, kernel, contains))
	}),
})}
