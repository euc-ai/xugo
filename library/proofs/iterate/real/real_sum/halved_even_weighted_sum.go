// halved_even_weighted_sum.go — a sum weighted by even counts m(P) is twice
// the sum weighted by their halves div(m(P), 2).

package real_sum

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_div_mod"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_divides"
	"github.com/euc-ai/xugo/library/registry"
)

// HalvedEvenWeightedSum — when every count m(P) over S is even, the sum of
// m(P)·L(P) is twice the sum of div(m(P), 2)·L(P): each even count is twice
// its half, and the factor two comes out of the sum.
var HalvedEvenWeightedSum = halvedEvenWeightedSumThm{family.Add(registry.ProofEntry{
	Name: "HalvedEvenWeightedSum",
	Key:  "prop_c20e33c47f1c922",
	Build: family.Theorem(Statement{
		Binders:    "∀S:set(B). ∀m:(B → num). ∀L:(B → real).",
		Hypotheses: []string{"∀P:B. P ∈ S ⇒ 2 ∣ m(P)"},
		Conclusion: "Σ_{P∈S} &m(P) * L(P) = &2 * Σ_{P∈S} &div(m(P), 2) * L(P)",
	}, func(a *Argument, S *Expr[Set[B]], m *Arrow[B, Nat], L *Arrow[B, Real], even Fact) {
		pointwise := a.Have(
			"Each weighted count is twice the weight of its half",
			"∀P:B. P ∈ S ⇒ &m(P) * L(P) = &2 * (&div(m(P), 2) * L(P))",
			Derive(func(a *Argument) {
				P := a.FixAs[B]("P")
				in := a.Assume()
				two := a.TermAs[Nat]("2")
				exact := a.Have(
					"Evenness makes the remainder vanish",
					"m(P) = 2 * div(m(P), 2)",
					ByArith(
						in,
						even.At(P),
						nat_divides.DividesMod.At(two, m.Apply(P)),
						nat_div_mod.Division.At(m.Apply(P), two)))
				a.Show(
					"Multiply the exact count by its weight",
					ByArith(exact))
			}))
		a.Show(
			"Bring the factor of two inside the sum and compare summands",
			Simp(Fwd(ScalarLeft)),
			By(pointwise, Congruence))
	}),
})}
