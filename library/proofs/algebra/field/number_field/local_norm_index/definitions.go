package local_norm_index

import (
	"github.com/euc-ai/xugo/library/registry"
)

var AdicSeriesDef = adicSeriesDefThm{family.Define(registry.DefEntry{
	Name:  "AdicSeriesDef",
	Key:   "prop_c9a00246efab4f51",
	Deps:  []registry.EntryLike{},
	Const: "adic_series",
	Type:  "field_ops(complex) → (complex → int) → (num → complex) → complex → bool",
	Equations: []string{
		"∀L:field_ops(complex). ∀v:(complex → int). ∀a:(num → complex). ∀y:complex. " +
			"    adic_series(L, v, a, y) ⇔ " +
			"    y ∈ L.carrier ∧ " +
			"    (∀r:num. ∃N:num. ∀n:num. " +
			"        N ≤ n ⇒ L.sub(y, module_sum(L.add, L.zero, {i:num | i ≤ n}, a)) ∈ adic_ball(L, v, r))",
	},
})}

var AdicExponentialDef = adicExponentialDefThm{family.Define(registry.DefEntry{
	Name:  "AdicExponentialDef",
	Key:   "prop_da22b6be08ad1577",
	Deps:  []registry.EntryLike{},
	Const: "adic_exponential",
	Type:  "field_ops(complex) → complex → num → complex",
	Equations: []string{
		"∀L:field_ops(complex). ∀x:complex. ∀n:num. " +
			"    adic_exponential(L, x, n) = " +
			"    L.div(monoid_pow(L.mul, L.one, x, n), integer_map(field_ring(L), int_of_num(factorial(n))))",
	},
})}

var AdicLogarithmDef = adicLogarithmDefThm{family.Define(registry.DefEntry{
	Name:  "AdicLogarithmDef",
	Key:   "prop_afea64ead420cd5",
	Deps:  []registry.EntryLike{},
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

var AdicDeepDef = adicDeepDefThm{family.Define(registry.DefEntry{
	Name:  "AdicDeepDef",
	Key:   "prop_3f0dec0a95156757",
	Deps:  []registry.EntryLike{},
	Const: "adic_deep",
	Type:  "field_ops(complex) → set(complex) → num → bool",
	Equations: []string{
		"∀K:field_ops(complex). ∀P:set(complex). ∀n:num. " +
			"    adic_deep(K, P, n) ⇔ nf_prime(K, P) ∧ nf_e(K, P) < n * (nf_below(K, P) - 1)",
	},
})}

var AdicPrincipalDef = adicPrincipalDefThm{family.Define(registry.DefEntry{
	Name:  "AdicPrincipalDef",
	Key:   "prop_2a07c63223230370",
	Deps:  []registry.EntryLike{},
	Const: "adic_principal",
	Type:  "field_ops(complex) → set(complex) → num → set(complex)",
	Equations: []string{
		"∀K:field_ops(complex). ∀P:set(complex). ∀n:num. " +
			"    adic_principal(K, P, n) = " +
			"    image(adic_field(K, P).add(adic_field(K, P).one), adic_ideal(K, P, n))",
	},
})}
