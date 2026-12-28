package diagonal_scale

import (
	"github.com/euc-ai/xugo/library/registry"
)

var DiagBudgetDef = diagBudgetDefThm{family.Define(registry.DefEntry{
	Name:  "DiagBudgetDef",
	Key:   "prop_50929b7a6d4e2d44",
	Deps:  []registry.EntryLike{},
	Const: "diag_budget",
	Type:  "num → num → num",
	Equations: []string{
		"∀T:num. ∀i:num. diag_budget(T, i) = 2 ^ (i * T)",
	},
})}

var DiagonalScaleAtDef = diagonalScaleAtDefThm{family.Define(registry.DefEntry{
	Name: "DiagonalScaleAtDef",
	Key:  "prop_cdc5de505b1fa7e0",
	Deps: []registry.EntryLike{
		DiagBudgetDef,
	},
	Const: "diagonal_scale_at",
	Type:  "num → num → num → num → num → num → bool",
	Equations: []string{
		"∀a:num. ∀T:num. ∀n:num. ∀L:num. ∀N:num. ∀D:num. " +
			"    diagonal_scale_at(a, T, n, L, N, D) ⇔ " +
			"    10 ^ 5000 ≤ a ∧ " +
			"    a < T ∧ " +
			"    T ^ a < diag_budget(T, 1) ∧ " +
			"    n = diag_budget(T, 10 ^ 1000) ∧ " +
			"    L = diag_budget(T, 10 ^ 6) ∧ " +
			"    N = 2 ^ L ∧ " +
			"    D = N ^ 2",
	},
})}
