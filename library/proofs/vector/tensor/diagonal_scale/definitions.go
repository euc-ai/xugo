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

var DiagGatesDef = diagGatesDefThm{family.Define(registry.DefEntry{
	Name:  "DiagGatesDef",
	Key:   "prop_cf5e6421659b7a28",
	Deps:  []registry.EntryLike{},
	Const: "diag_gates",
	Type: "num → " +
		"num → " +
		"(num → num) → " +
		"(num → num) → " +
		"(num → bool → bool → bool) → " +
		"(num → bool) → " +
		"(num → bool) → " +
		"bool",
	Equations: []string{
		"∀m:num. " +
			"∀n:num. " +
			"∀l:(num → num). " +
			"∀r:(num → num). " +
			"∀g:(num → bool → bool → bool). " +
			"∀x:(num → bool). " +
			"∀y:(num → bool). " +
			"    diag_gates(m, n, l, r, g, x, y) ⇔ " +
			"    (∀i:num. i < m ⇒ (y(i) ⇔ x(i))) ∧ " +
			"    (∀i:num. m ≤ i ∧ i < m + n ⇒ (y(i) ⇔ g(i, y(l(i)), y(r(i))))) ∧ " +
			"    (∀i:num. m + n ≤ i ⇒ ¬y(i))",
	},
})}

var DiagProgramDef = diagProgramDefThm{family.Define(registry.DefEntry{
	Name: "DiagProgramDef",
	Key:  "prop_4c6d166c50d8ab63",
	Deps: []registry.EntryLike{
		DiagGatesDef,
	},
	Const: "diag_program",
	Type:  "num → num → num → (num → num) → bool",
	Equations: []string{
		"∀m:num. ∀w:num. ∀n:num. ∀f:(num → num). " +
			"    diag_program(m, w, n, f) ⇔ " +
			"    ∃l r o:(num → num). ∃g:(num → bool → bool → bool). " +
			"        (∀i:num. m ≤ i ∧ i < m + n ⇒ l(i) < i ∧ r(i) < i) ∧ " +
			"        (∀i:num. i < w ⇒ o(i) < m + n) ∧ " +
			"        (∀x:num. " +
			"            x < 2 ^ m ⇒ " +
			"            ∀y:(num → bool). " +
			"                diag_gates(m, n, l, r, g, λi:num. word_bit(i, x), y) ⇒ " +
			"                word_of_bits(w, λi:num. y(o(i))) = f(x))",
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
