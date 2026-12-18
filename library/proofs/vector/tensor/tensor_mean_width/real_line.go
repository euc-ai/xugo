package tensor_mean_width

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/real/real_archimedean"
	"github.com/euc-ai/xugo/library/registry"
)

// ShiftedMultiplesBound — a real a with n·a ≤ (n + 1)·b for every n ≥ 1 is at most b: the multiples
// n·(a − b) of the gap stay below the fixed bound b, so by the Archimedean property the gap is not
// positive.
var ShiftedMultiplesBound = shiftedMultiplesBoundThm{family.Add(registry.ProofEntry{
	Name: "ShiftedMultiplesBound",
	Key:  "prop_924977fff713de8",
	Build: family.Theorem(Statement{
		Binders:    "∀a b:real.",
		Hypotheses: []string{"∀n:num. 1 ≤ n ⇒ &n * a ≤ (&n + &1) * b"},
		Conclusion: "a ≤ b",
	}, func(arg *Argument, a, b *Expr[Real], shifted Fact) {
		gapMultiples := arg.Have(
			"the multiples of the gap a − b stay below b",
			"∀n:num. 1 ≤ n ⇒ &n * (a - b) ≤ b",
			Derive(func(c *Argument) {
				n := c.FixAs[Nat]("n")
				positive := c.Assume()
				c.Show(
					"n·(a − b) ≤ b is n·a ≤ (n + 1)·b",
					ByArith(shifted.At(n), positive))
			}))
		arg.Show(
			"so the gap is not positive",
			ByArith(gapMultiples, real_archimedean.NonposOfBoundedMultiples.At(arg.TermAs[Real]("a - b"), b)))
	}),
})}
