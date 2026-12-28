package fast_separator

import (
	"github.com/euc-ai/xugo/library/registry"
)

var PortTestInputDef = portTestInputDefThm{family.Define(registry.DefEntry{
	Name:  "PortTestInputDef",
	Key:   "prop_d4c4224e94a71228",
	Deps:  []registry.EntryLike{},
	Const: "port_test_input",
	Type:  "num → num → num → (num → num) → (num → num) → (num → num) → num",
	Equations: []string{
		"∀d:num. ∀p:num. ∀z:num. ∀u:(num → num). ∀v:(num → num). ∀w:(num → num). " +
			"    port_test_input(d, p, z, u, v, w) = " +
			"    p + " +
			"    2 ^ d * z + " +
			"    nat_sum({i:num | i < 4}, " +
			"        λi:num. 2 ^ (2 * d + (2 * d + 2) * i) * (u(i) + 4 * (v(i) + 2 ^ d * w(i))))",
	},
})}

// port_round_inputs(m, D, E, Tw, tn, w, a, κ, x, P, N, K, X): the readers a
// round's test is compiled over. On an input of m bits, the own name a, the key
// κ, the 7177 fields of the own record x and, at each of the four ports, the
// port P, the name N and key K behind it and the fields of the record X behind
// it, are each read by one narrow program — width D for a name or key, E for a
// port or a field — and the two units Tw, tn cover a wide and a narrow gate.
var PortRoundInputsDef = portRoundInputsDefThm{family.Define(registry.DefEntry{
	Name:  "PortRoundInputsDef",
	Key:   "prop_37942625d11c61c3",
	Deps:  []registry.EntryLike{},
	Const: "port_round_inputs",
	Type: "num → " +
		"num → " +
		"num → " +
		"num → " +
		"num → " +
		"num → " +
		"(num → num) → " +
		"(num → num) → " +
		"(num → num) → " +
		"(num → num → num) → " +
		"(num → num → num) → " +
		"(num → num → num) → " +
		"(num → num → num) → " +
		"bool",
	Equations: []string{
		"∀m D E Tw tn w:num. ∀a κ x:(num → num). ∀P N K X:(num → num → num). " +
			"    port_round_inputs(m, D, E, Tw, tn, w, a, κ, x, P, N, K, X) ⇔ " +
			"    0 < m ∧ " +
			"    0 < D ∧ " +
			"    2 * w + 12 ≤ E ∧ " +
			"    256 * (D + 1) + 514 ≤ Tw ∧ " +
			"    256 * (E + 1) + 514 ≤ tn ∧ " +
			"    diag_program(m, D, 0 * Tw + 1 * tn, a) ∧ " +
			"    diag_program(m, D, 0 * Tw + 1 * tn, κ) ∧ " +
			"    (∀j:num. " +
			"        j < 7177 ⇒ " +
			"        diag_program(m, E, 0 * Tw + 1 * tn, λy:num. «entry»(x(y), j)) ∧ " +
			"        diag_program(m, D, 0 * Tw + 1 * tn, λy:num. «entry»(x(y), j))) ∧ " +
			"    (∀i:num. " +
			"        i < 4 ⇒ " +
			"        diag_program(m, E, 0 * Tw + 1 * tn, λy:num. P(y, i)) ∧ " +
			"        diag_program(m, D, 0 * Tw + 1 * tn, λy:num. N(y, i)) ∧ " +
			"        diag_program(m, D, 0 * Tw + 1 * tn, λy:num. K(y, i)) ∧ " +
			"        (∀j:num. j < 7177 ⇒ diag_program(m, E, 0 * Tw + 1 * tn, λy:num. «entry»(X(y, i), j))))",
	},
})}
