package valued_series

import (
	"github.com/euc-ai/xugo/library/registry"
)

// AdicSeriesDef — the series of terms a in a field L sums to y under the
// order v: its partial sums converge to y.
var AdicSeriesDef = adicSeriesDefThm{family.Define(registry.DefEntry{
	Name:  "AdicSeriesDef",
	Key:   "prop_2b0e9afc33b2f415",
	Const: "adic_series",
	Type:  "field_ops(complex) → (complex → int) → (num → complex) → complex → bool",
	Equations: []string{
		"∀L:field_ops(complex). ∀v:(complex → int). ∀a:(num → complex). ∀y:complex. " +
			"    adic_series(L, v, a, y) ⇔ adic_converges(L, v, field_partial_sum(L, a), y)",
	},
})}

// AdicExponentialDef — the n-th term xⁿ/n! of the exponential series in L.
var AdicExponentialDef = adicExponentialDefThm{family.Define(registry.DefEntry{
	Name:  "AdicExponentialDef",
	Key:   "prop_da22b6be08ad1577",
	Const: "adic_exponential",
	Type:  "field_ops(complex) → complex → num → complex",
	Equations: []string{
		"∀L:field_ops(complex). ∀x:complex. ∀n:num. " +
			"    adic_exponential(L, x, n) = " +
			"    L.div(monoid_pow(L.mul, L.one, x, n), integer_map(field_ring(L), int_of_num(factorial(n))))",
	},
})}

// AdicLogarithmDef — the n-th term (−1)ⁿ⁺¹(x − 1)ⁿ/n of the logarithm series
// at x in L, and 0 at n = 0.
var AdicLogarithmDef = adicLogarithmDefThm{family.Define(registry.DefEntry{
	Name:  "AdicLogarithmDef",
	Key:   "prop_afea64ead420cd5",
	Const: "adic_logarithm",
	Type:  "field_ops(complex) → complex → num → complex",
	Equations: []string{
		"∀L:field_ops(complex). ∀x:complex. ∀n:num. " +
			"    adic_logarithm(L, x, n) = " +
			"    COND(n = 0, " +
			"        L.zero, " +
			"        L.div(monoid_pow(L.mul, L.one, L.sub(x, L.one), n), " +
			"            integer_map(field_ring(L), (-int_of_num(1)) ^ suc(n) * int_of_num(n))))",
	},
})}
