// The order of integer sums: a finite sum is monotone in its summand.

package int_sum

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_ring"
	"github.com/euc-ai/xugo/library/proofs/iterate/monoidal"
	"github.com/euc-ai/xugo/library/registry"
)

// Monotone — a summand nowhere above another on a finite set sums to at most the other's sum. As
// a fold the sum carries the order from the two summands to the two folds, once integer addition
// respects the order and the fold starts from an element the order relates to itself.
var Monotone = monotoneThm{family.Add(registry.ProofEntry{
	Name: "Monotone",
	Key:  "prop_dac371d0a4fbfea4",
	Build: family.Theorem(Statement{
		Binders:    "∀s:set(A). ∀f g:(A → int).",
		Hypotheses: []string{"finite(s)", "∀x:A. x ∈ s ⇒ f(x) ≤ g(x)"},
		Conclusion: "Σ_{x∈s} f(x) ≤ Σ_{x∈s} g(x)",
	}, func(a *Argument, s *Expr[Set[A]], f, g *Arrow[A, Int], finite, pointwise Fact) {
		a.Do(Unfold(IntSumDef))
		respects := a.Have(
			"the order survives addition",
			"∀x₁ y₁ x₂ y₂:int. x₁ ≤ x₂ ∧ y₁ ≤ y₂ ⇒ x₁ + y₁ ≤ x₂ + y₂",
			By(int_ring.LessEqAdd2))
		fixesNeutral := a.Have(
			"and holds of the element the fold starts from",
			"neutral_elem(int_add) ≤ neutral_elem(int_add)",
			By(int_ring.LessEqRefl))
		a.Show(
			"so it reaches the two folds",
			By(finite, pointwise, respects, fixesNeutral, int_ring.MonoidalAdd, monoidal.Related))
	}),
})}
