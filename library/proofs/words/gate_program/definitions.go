package gate_program

import (
	"github.com/euc-ai/xugo/library/registry"
)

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
