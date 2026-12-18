package local_fields

import (
	"github.com/euc-ai/xugo/library/registry"
)

var AdicModelDef = adicModelDefThm{family.Define(registry.DefEntry{
	Name:  "AdicModelDef",
	Key:   "prop_434aba2c41569e25",
	Const: "adic_model",
	Type: "field_ops(complex) → " +
		"set(complex) → " +
		"field_ops(complex) → " +
		"(complex → int) → " +
		"(complex → complex) → " +
		"bool",
	Equations: []string{
		"∀K:field_ops(complex). " +
			"∀P:set(complex). " +
			"∀L:field_ops(complex). " +
			"∀v:(complex → int). " +
			"∀u:(complex → complex). " +
			"    adic_model(K, P, L, v, u) ⇔ " +
			"    field_on(L) ∧ " +
			"    valuation_order(field_ring(L), v) ∧ " +
			"    ring_homomorphism(field_ring(K), field_ring(L), u) ∧ " +
			"    (∀x:complex. x ∈ K.carrier ∧ x ≠ K.zero ⇒ v(u(x)) = nf_order(K, P, x)) ∧ " +
			"    (∀y:complex. ∀n:num. " +
			"        y ∈ L.carrier ⇒ ∃x:complex. x ∈ K.carrier ∧ L.sub(y, u(x)) ∈ adic_ball(L, v, n)) ∧ " +
			"    (∀a:(num → complex). " +
			"        (∀i:num. a(i) ∈ L.carrier) ∧ " +
			"        (∀n:num. ∃m:num. ∀i j:num. m ≤ i ∧ m ≤ j ⇒ L.sub(a(i), a(j)) ∈ adic_ball(L, v, n)) ⇒ " +
			"        ∃y:complex. adic_converges(L, v, a, y))",
	},
})}

var AdicFieldDef = adicFieldDefThm{family.Define(registry.DefEntry{
	Name:  "AdicFieldDef",
	Key:   "prop_9647a54ae590dfa0",
	Deps:  []registry.EntryLike{AdicModelDef},
	Const: "adic_field",
	Type:  "field_ops(complex) → set(complex) → field_ops(complex)",
	Equations: []string{
		"∀K:field_ops(complex). ∀P:set(complex). " +
			"    adic_field(K, P) = " +
			"    εL:field_ops(complex). ∃v:(complex → int). ∃u:(complex → complex). adic_model(K, P, L, v, u)",
	},
})}

var AdicOrderDef = adicOrderDefThm{family.Define(registry.DefEntry{
	Name:  "AdicOrderDef",
	Key:   "prop_38bf792b4ec37013",
	Deps:  []registry.EntryLike{AdicFieldDef, AdicModelDef},
	Const: "adic_order",
	Type:  "field_ops(complex) → set(complex) → (complex → int)",
	Equations: []string{
		"∀K:field_ops(complex). ∀P:set(complex). " +
			"    adic_order(K, P) = " +
			"    εv:(complex → int). ∃u:(complex → complex). adic_model(K, P, adic_field(K, P), v, u)",
	},
})}

var AdicMapDef = adicMapDefThm{family.Define(registry.DefEntry{
	Name:  "AdicMapDef",
	Key:   "prop_6e39bea67eb3bc86",
	Deps:  []registry.EntryLike{AdicFieldDef, AdicModelDef, AdicOrderDef},
	Const: "adic_map",
	Type:  "field_ops(complex) → set(complex) → (complex → complex)",
	Equations: []string{
		"∀K:field_ops(complex). ∀P:set(complex). " +
			"    adic_map(K, P) = " +
			"    εu:(complex → complex). adic_model(K, P, adic_field(K, P), adic_order(K, P), u)",
	},
})}

var AdicIdealDef = adicIdealDefThm{family.Define(registry.DefEntry{
	Name:  "AdicIdealDef",
	Key:   "prop_4c7e271f0e067469",
	Deps:  []registry.EntryLike{AdicFieldDef, AdicOrderDef},
	Const: "adic_ideal",
	Type:  "field_ops(complex) → set(complex) → num → set(complex)",
	Equations: []string{
		"∀K:field_ops(complex). ∀P:set(complex). ∀n:num. " +
			"    adic_ideal(K, P, n) = adic_ball(adic_field(K, P), adic_order(K, P), n)",
	},
})}

var AdicUnitsDef = adicUnitsDefThm{family.Define(registry.DefEntry{
	Name:  "AdicUnitsDef",
	Key:   "prop_eba7a0942bd7c4a2",
	Deps:  []registry.EntryLike{AdicFieldDef, AdicOrderDef},
	Const: "adic_units",
	Type:  "field_ops(complex) → set(complex) → set(complex)",
	Equations: []string{
		"∀K:field_ops(complex). ∀P:set(complex). " +
			"    adic_units(K, P) = " +
			"    {x:complex | x ∈ field_units(adic_field(K, P)).carrier ∧ adic_order(K, P, x) = int_of_num(0)}",
	},
})}
