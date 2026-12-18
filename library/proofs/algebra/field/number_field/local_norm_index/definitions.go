package local_norm_index

import (
	"github.com/euc-ai/xugo/library/registry"
)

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
