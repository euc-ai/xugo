package diagonal_scale

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/registry"
)

// DiagBudgetDoublyExponential — the budget 2^(i·T) of a scale is doubly exponential of degree 2
// once its index i is at most T: then i·T ≤ T².
var DiagBudgetDoublyExponential = diagBudgetDoublyExponentialThm{family.Add(registry.ProofEntry{
	Name: "DiagBudgetDoublyExponential",
	Key:  "prop_a7a19d8e3fb4870b",
	Build: family.Theorem(Statement{
		Binders: "∀T i:num.",
		Hypotheses: []string{
			"i ≤ T",
		},
		Conclusion: "diag_budget(T, i) ≤ 2 ^ T ^ 2",
	}, func(a *Argument, T, i *Expr[Nat], small Fact) {
		a.Show(
			"the exponent i·T is at most T·T",
			ByArith(
				small,
				DiagBudgetDef.At(T, i),
				nat_order.PowTwoMonotone.At(a.TermAs[Nat]("i * T"), a.TermAs[Nat]("T ^ 2"))))
	}),
})}
