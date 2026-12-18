package rational_double_window

import (
	"github.com/euc-ai/xugo/library/registry"
)

var RationalRowDenominatorDef = rationalRowDenominatorDefThm{family.Define(registry.DefEntry{
	Name:  "RationalRowDenominatorDef",
	Key:   "prop_c330e14b8d1864dd",
	Deps:  []registry.EntryLike{},
	Const: "rational_row_denominator",
	Type:  "real → real → real → num → num",
	Equations: []string{
		"∀b x δ:real. ∀n:num. " +
			"    rational_row_denominator(b, x, δ, n) = " +
			"    (Π_{p∈{p:num | nat_prime(p) ∧ 2 < p ∧ exp(&(n + 1) * δ - b) < &p ∧ &p ≤ exp(&n * δ)}} p) * " +
			"    (Π_{p∈{p:num | nat_prime(p) ∧ 2 < p ∧ exp(&(n + 1) * δ - x - b) < &p ∧ &p ≤ exp(&n * δ - x)}} p) ^ " +
			"    window_far_leaves(x)",
	},
	Reading: "The denominator of the explicit short row of the rational field on the band of " +
		"index n at the ratio exp δ: the product of the odd primes between the upper end of the band " +
		"over exp(b) and its lower end, times the product of the odd primes between those ends over " +
		"exp(x), raised to the number of far leaves. A prime in the first range resonates with the " +
		"near band and one in the second with the far band, and each enters to the order of its band.",
})}
