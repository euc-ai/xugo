package marked_system

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_sqrt"
	"github.com/euc-ai/xugo/library/proofs/topology/ultrafilter"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_limit"
	"github.com/euc-ai/xugo/library/registry"
)

// RawFieldCostSum gives a common lower bound along U for the sum of the
// local costs. Bound each error rate at scale N, then use the total weight
// to sum the resulting inequalities.
var RawFieldCostSum = rawFieldCostSumThm{family.Add(registry.ProofEntry{
	Name: "RawFieldCostSum",
	Key:  "prop_a3e1d408add1936c",
	Build: family.Theorem(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀S:set(B). " +
			"∀m:(B → num). " +
			"∀L:(B → real). " +
			"∀N:num. " +
			"∀ω W h R c η:real. " +
			"∀A:(B → D → real).",
		Hypotheses: []string{
			"ultra_on(U)",
			"finite(S)",
			"0 < N",
			"&0 ≤ ω",
			"&0 ≤ h",
			"&1 ≤ R",
			"&0 ≤ c",
			"&0 ≤ η",
			"∀P:B. P ∈ S ⇒ 0 < m(P) ∧ &N ≤ R * &m(P) ∧ &0 ≤ L(P)",
			"sum(S, «weight») = &N * W",
			"∀P:B. P ∈ S ⇒ ultra_below(U, λi:D. «cost»(P), A(P))",
		},
		Conclusion: "ultra_below(U, λi:D. «bound», «observed»)",
		Abbrev: Abbrev{
			{Name: "weight", Text: "λP:B. &m(P) * L(P)"},
			{Name: "main", Text: "λP:B. h * ω * &m(P) * L(P)"},
			{Name: "rate", Text: "λP:B. &1 / real_sqrt(&m(P)) + η"},
			{Name: "cost", Text: "λP:B. «main»(P) - c * «main»(P) * «rate»(P)"},
			{Name: "global", Text: "&1 / real_sqrt(&N) + η"},
			{Name: "factor", Text: "h * ω * (&1 - c * R * «global»)"},
			{Name: "bound", Text: "(&N * ω) * (W * h - W * h * (c * R) * «global»)"},
			{Name: "total", Text: "sum(S, «cost»)"},
			{Name: "observed", Text: "λi:D. Σ_{P∈S} A(P, i)"},
		},
	}, func(
		a *Argument,
		U *Expr[Set[Set[D]]],
		S *Expr[Set[B]],
		m *Arrow[B, Nat],
		L *Arrow[B, Real],
		N *Expr[Nat],
		ω, W, h, R, c, η *Expr[Real],
		A *Arrow2[B, D, Real],
		filter, finite, posN, nonnegω, nonnegH, scale, nonnegC, nonnegη, sizes, mass, local Fact,
	) {
		pointwise := a.Have(
			"Each local cost covers the same multiple of its weight",
			"∀P:B. P ∈ S ⇒ «factor» * «weight»(P) ≤ «cost»(P)",
			Derive(func(a *Argument) {
				P := a.FixAs[B]("P")
				in := a.Assume()
				nReal := a.TermAs[Real]("&N")
				mReal := a.TermAs[Real]("&m(P)")
				roots := a.Have(
					"Compare squares using N ≤ Rm ≤ R²m",
					"real_sqrt(&N) ≤ R * real_sqrt(&m(P))",
					ByArith(
						sizes.At(P),
						in,
						scale,
						real_order_ring.LessEqMulRight.At(a.TermAs[Real]("&1"), R, a.TermAs[Real]("R * &m(P)")),
						real_sqrt.SqrtPowTwo.At(mReal),
						real_sqrt.SqrtNonneg.At(mReal),
						real_sqrt.SqrtUpperBound.At(nReal, a.TermAs[Real]("R * real_sqrt(&m(P))"))))
				reciprocal := a.Have(
					"Take reciprocals of the positive roots",
					"&1 / real_sqrt(&m(P)) ≤ R * (&1 / real_sqrt(&N))",
					ByArith(posN, sizes.At(P), in, roots, real_sqrt.SqrtPos.At(mReal), real_sqrt.SqrtPos.At(nReal)))
				rate := a.Have(
					"The size comparison bounds the local error rate",
					"«rate»(P) ≤ R * «global»",
					ByArith(nonnegη, scale, reciprocal))
				a.Show(
					"Multiply by the nonnegative error coefficient before subtracting",
					ByArith(
						sizes.At(P),
						in,
						nonnegC,
						nonnegH,
						nonnegω,
						rate,
						real_order_ring.LessEqMulLeft.At(
							a.TermAs[Real]("c * «main»(P)"),
							a.TermAs[Real]("«rate»(P)"),
							a.TermAs[Real]("R * «global»"))))
			}))
		lower := a.Have(
			"Sum the inequalities and substitute the total weight N W",
			"«bound» ≤ «total»",
			ByArith(
				finite,
				pointwise,
				mass,
				real_sum.Monotone.At(
					S, a.TermAs[Fun[B, Real]]("λP:B. «factor» * «weight»(P)"), a.TermAs[Fun[B, Real]]("«cost»")),
				real_sum.ScalarLeft.At(a.TermAs[Real]("«factor»"), a.TermAs[Fun[B, Real]]("«weight»"), S)))
		summed := a.Have(
			"The local comparisons along U add over the finite set",
			"ultra_below(U, λi:D. «total», «observed»)",
			By(
				filter,
				finite,
				local,
				probe_limit.UltraBelowFiniteSum.At(U, S, a.TermAs[Fun2[B, D, Real]]("λP:B. λi:D. «cost»(P)"), A)))
		a.Do(Simp(Fwd(probe_limit.UltraBelowDef)))
		a.FixAs[Real]("e")
		positive := a.Assume()
		inclusion := a.Have(
			"At any tolerance the lower bound enlarges the comparison set",
			"{i:D | «total» < «observed»(i) + e} ⊆ {i:D | «bound» < «observed»(i) + e}",
			BySets(real_order_ring.LessEqLessThanTrans.Read(lower)))
		a.Show(
			"The larger comparison set belongs to U by upward closure",
			By(
				filter,
				summed,
				positive,
				inclusion,
				probe_limit.UltraBelowDef.At(
					U, a.TermAs[Fun[D, Real]]("λi:D. «total»"), a.TermAs[Fun[D, Real]]("«observed»")),
				ultrafilter.UltraOnDef.At(U)))
	}),
})}
