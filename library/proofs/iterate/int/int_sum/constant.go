// The sum of a constant over a finite set: the constant once per point.

package int_sum

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_ring"
	"github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_sum"
	"github.com/euc-ai/xugo/library/registry"
)

// Const — a constant summand contributes its value once per point: over a finite set s the
// constant c sums to card(s) times c. The ones over s sum to the number of its points in ℕ, and so
// through the cast in ℤ, and c comes out of the sum of the c·1.
var Const = constThm{family.Add(registry.ProofEntry{
	Name: "Const",
	Key:  "prop_ccacf4c7313455eb",
	Build: family.Theorem(Statement{
		Binders:    "∀s:set(A). ∀c:int.",
		Hypotheses: []string{"finite(s)"},
		Conclusion: "Σ_{x∈s} c = &card(s) * c",
	}, func(a *Argument, s *Expr[Set[A]], c *Expr[Int], finite Fact) {
		a.Show(
			"the ones over s count its points, in ℕ and so in ℤ, and c comes out of the sum of the c·1",
			By(
				finite,
				nat_sum.SumOfOnes.At(s),
				IntOfNatSum.At(s, a.TermAs[Fun[A, Nat]]("λx:A. 1")),
				ScalarLeft.At(c, s, a.TermAs[Fun[A, Int]]("λx:A. int_of_num(1)")),
				int_ring.MulSym.At(c, a.TermAs[Int]("int_of_num(card(s))")),
				int_ring.MulRightIdentity))
	}),
})}
