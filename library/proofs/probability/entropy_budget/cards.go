package entropy_budget

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/real/real_convex"
	"github.com/euc-ai/xugo/library/registry"
)

var EntropyBudget = entropyBudgetThm{family.Add(registry.ProofEntry{
	Name: "EntropyBudget",
	Key:  "prop_c8c9d297a8e02f06",
	Reading: "For D > 0 the cost kh + k log(eD/k) extends continuously by zero " +
		"at k = 0, is concave on k ≥ 0 and is at most (h+u)k + D exp(−u) for every u.",
	Deps: []registry.EntryLike{
		real_convex.Jensen,
	},
	Build: family.Card(Statement{
		Binders: "∀D h k u:real.",
		Hypotheses: []string{
			"&0 < D",
			"&0 ≤ k",
		},
		Conclusion: "entropy_cost(D, h, k) ≤ (h + u) * k + D * exp(-u) ∧ " +
			"real_convex_on({t:real | &0 ≤ t}, λt:real. -entropy_cost(D, h, t)) ∧ " +
			"(∀e:real. &0 < e ⇒ ∃r:real. &0 < r ∧ (∀t:real. &0 ≤ t ∧ t < r ⇒ |entropy_cost(D, h, t)| < e))",
	},
		"P11 · §11 · Activation/Gain/Global. Take the tangent at k = D exp(−u). Use "+
			"Jensen for finite weighted means and infima of tangent bounds for integrals. "+
			"A linear bound avoids having to select a measurable optimizing partition."),
})}
