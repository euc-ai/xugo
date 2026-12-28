// sum_window.go — the windows of a sum below a bound: a number below the sum of the
// terms with index below k lies at or above the sum of the terms before one of them,
// and below that sum with its term added.

package nat_sum

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/registry"
)

// SumBelowWindow — a number below the sum of the terms with index below k
// lies in the window of one of them: some i < k has the sum of the terms
// before it at most x, and that sum with f(i) added above x. By induction on
// k: a number below the sum of one more term lies below the shorter sum or in
// the window of the last term.
var SumBelowWindow = sumBelowWindowThm{family.Add(registry.ProofEntry{
	Name: "SumBelowWindow",
	Key:  "prop_f8e2f7ad74f92ee4",
	Build: family.Theorem(Statement{
		Binders:    "∀f:(num → num). ∀k x:num.",
		Hypotheses: []string{"x < Σ_{i<k} f(i)"},
		Conclusion: "∃i:num. i < k ∧ Σ_{j<i} f(j) ≤ x ∧ x < Σ_{j<i} f(j) + f(i)",
	}, func(a *Argument, f *Arrow[Nat, Nat]) {
		clauses := a.Conjuncts(
			BelowClauses.At(f),
			"the sum below 0 is 0",
			"one more index adds its term")
		k := a.Binder("k")
		a.Induct(k)
		a.Base(
			"no number lies below the empty sum",
			func(b *Argument) {
				b.FixAs[Nat]("x")
				b.Show(
					"the empty sum is 0",
					ByArith(b.Assume(), clauses[0]))
			})
		a.Step(
			"x lies below the sum before the last term, or in the window of the last term",
			func(b *Argument, ih Fact) {
				x := b.FixAs[Nat]("x")
				below := b.Assume()
				b.Cases(b.TermAs[Bool]("x < Σ_{j<k} f(j)"))
				b.When(
					"x lies below the sum before the last term",
					func(c *Argument, shorter Fact) {
						i, window := c.UnpackAs[Nat](GroupPremises(shorter, ih.At(x)), "i")
						c.Take(i)
						c.Show(
							"an index below k is below k + 1",
							ByArith(window))
					})
				b.Otherwise(
					"x lies in the window of the last term",
					func(c *Argument, past Fact) {
						c.Take(k)
						c.Show(
							"the sum before k is at most x, and the sum through k exceeds it",
							ByArith(past, below, clauses[1].At(k)))
					})
			})
	}),
})}
