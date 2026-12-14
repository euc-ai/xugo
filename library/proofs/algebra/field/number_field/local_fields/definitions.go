package local_fields

import (
	"github.com/euc-ai/xugo/library/registry"
)

var AdicBallDef = adicBallDefThm{family.Define(registry.DefEntry{
	Name:  "AdicBallDef",
	Key:   "prop_25e35c3d82b55fb5",
	Deps:  []registry.EntryLike{},
	Const: "adic_ball",
	Type:  "field_ops(complex) → (complex → int) → num → set(complex)",
	Equations: []string{
		"∀L:field_ops(complex). ∀v:(complex → int). ∀n:num. " +
			"    adic_ball(L, v, n) = {x:complex | x ∈ L.carrier ∧ (x = L.zero ∨ int_of_num(n) ≤ v(x))}",
	},
})}

var AdicModelDef = adicModelDefThm{family.Define(registry.DefEntry{
	Name: "AdicModelDef",
	Key:  "prop_fb41f1f05d23bf5f",
	Deps: []registry.EntryLike{
		AdicBallDef,
	},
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
			"        ∃y:complex. " +
			"            y ∈ L.carrier ∧ " +
			"            (∀n:num. ∃m:num. ∀i:num. m ≤ i ⇒ L.sub(a(i), y) ∈ adic_ball(L, v, n)))",
	},
})}

var AdicFieldDef = adicFieldDefThm{family.Define(registry.DefEntry{
	Name: "AdicFieldDef",
	Key:  "prop_9647a54ae590dfa0",
	Deps: []registry.EntryLike{
		AdicModelDef,
	},
	Const: "adic_field",
	Type:  "field_ops(complex) → set(complex) → field_ops(complex)",
	Equations: []string{
		"∀K:field_ops(complex). ∀P:set(complex). " +
			"    adic_field(K, P) = " +
			"    εL:field_ops(complex). ∃v:(complex → int). ∃u:(complex → complex). adic_model(K, P, L, v, u)",
	},
})}

var AdicOrderDef = adicOrderDefThm{family.Define(registry.DefEntry{
	Name: "AdicOrderDef",
	Key:  "prop_38bf792b4ec37013",
	Deps: []registry.EntryLike{
		AdicFieldDef,
		AdicModelDef,
	},
	Const: "adic_order",
	Type:  "field_ops(complex) → set(complex) → (complex → int)",
	Equations: []string{
		"∀K:field_ops(complex). ∀P:set(complex). " +
			"    adic_order(K, P) = " +
			"    εv:(complex → int). ∃u:(complex → complex). adic_model(K, P, adic_field(K, P), v, u)",
	},
})}

var AdicMapDef = adicMapDefThm{family.Define(registry.DefEntry{
	Name: "AdicMapDef",
	Key:  "prop_6e39bea67eb3bc86",
	Deps: []registry.EntryLike{
		AdicFieldDef,
		AdicModelDef,
		AdicOrderDef,
	},
	Const: "adic_map",
	Type:  "field_ops(complex) → set(complex) → (complex → complex)",
	Equations: []string{
		"∀K:field_ops(complex). ∀P:set(complex). " +
			"    adic_map(K, P) = " +
			"    εu:(complex → complex). adic_model(K, P, adic_field(K, P), adic_order(K, P), u)",
	},
})}

var AdicIdealDef = adicIdealDefThm{family.Define(registry.DefEntry{
	Name: "AdicIdealDef",
	Key:  "prop_4c7e271f0e067469",
	Deps: []registry.EntryLike{
		AdicBallDef,
		AdicFieldDef,
		AdicOrderDef,
	},
	Const: "adic_ideal",
	Type:  "field_ops(complex) → set(complex) → num → set(complex)",
	Equations: []string{
		"∀K:field_ops(complex). ∀P:set(complex). ∀n:num. " +
			"    adic_ideal(K, P, n) = adic_ball(adic_field(K, P), adic_order(K, P), n)",
	},
})}

var AdicUnitsDef = adicUnitsDefThm{family.Define(registry.DefEntry{
	Name: "AdicUnitsDef",
	Key:  "prop_eba7a0942bd7c4a2",
	Deps: []registry.EntryLike{
		AdicFieldDef,
		AdicOrderDef,
	},
	Const: "adic_units",
	Type:  "field_ops(complex) → set(complex) → set(complex)",
	Equations: []string{
		"∀K:field_ops(complex). ∀P:set(complex). " +
			"    adic_units(K, P) = " +
			"    {x:complex | x ∈ field_units(adic_field(K, P)).carrier ∧ adic_order(K, P, x) = int_of_num(0)}",
	},
})}

var AdicLiftDef = adicLiftDefThm{family.Define(registry.DefEntry{
	Name: "AdicLiftDef",
	Key:  "prop_cef62afb7defbc22",
	Deps: []registry.EntryLike{
		AdicFieldDef,
		AdicMapDef,
		AdicOrderDef,
	},
	Const: "adic_lift",
	Type: "field_ops(complex) → " +
		"field_ops(complex) → " +
		"set(complex) → " +
		"set(complex) → " +
		"(complex → complex)",
	Equations: []string{
		"∀F:field_ops(complex). ∀E:field_ops(complex). ∀P:set(complex). ∀W:set(complex). " +
			"    adic_lift(F, E, P, W) = " +
			"    εu:(complex → complex). " +
			"        ring_homomorphism(field_ring(adic_field(F, P)), field_ring(adic_field(E, W)), u) ∧ " +
			"        (∀x:complex. x ∈ F.carrier ⇒ u(adic_map(F, P, x)) = adic_map(E, W, x)) ∧ " +
			"        (∀x:complex. " +
			"            x ∈ field_units(adic_field(F, P)).carrier ⇒ " +
			"            adic_order(E, W, u(x)) = int_of_num(nf_rel_e(F, E, P, W)) * adic_order(F, P, x))",
	},
})}

var AdicTraceDef = adicTraceDefThm{family.Define(registry.DefEntry{
	Name: "AdicTraceDef",
	Key:  "prop_232c93337339226b",
	Deps: []registry.EntryLike{
		AdicFieldDef,
		AdicLiftDef,
	},
	Const: "adic_trace",
	Type: "field_ops(complex) → " +
		"field_ops(complex) → " +
		"set(complex) → " +
		"set(complex) → " +
		"complex → " +
		"complex",
	Equations: []string{
		"∀F:field_ops(complex). ∀E:field_ops(complex). ∀P:set(complex). ∀W:set(complex). ∀x:complex. " +
			"    adic_trace(F, E, P, W, x) = " +
			"    relative_trace(adic_field(F, P), adic_field(E, W), adic_lift(F, E, P, W), x)",
	},
})}

var AdicNormDef = adicNormDefThm{family.Define(registry.DefEntry{
	Name: "AdicNormDef",
	Key:  "prop_4536cf453b4beba7",
	Deps: []registry.EntryLike{
		AdicFieldDef,
		AdicLiftDef,
	},
	Const: "adic_norm",
	Type: "field_ops(complex) → " +
		"field_ops(complex) → " +
		"set(complex) → " +
		"set(complex) → " +
		"complex → " +
		"complex",
	Equations: []string{
		"∀F:field_ops(complex). ∀E:field_ops(complex). ∀P:set(complex). ∀W:set(complex). ∀x:complex. " +
			"    adic_norm(F, E, P, W, x) = " +
			"    relative_norm(adic_field(F, P), adic_field(E, W), adic_lift(F, E, P, W), x)",
	},
})}

var AdicBaseDef = adicBaseDefThm{family.Define(registry.DefEntry{
	Name: "AdicBaseDef",
	Key:  "prop_564ef6dd7cf7345b",
	Deps: []registry.EntryLike{
		AdicFieldDef,
		AdicLiftDef,
	},
	Const: "adic_base",
	Type:  "field_ops(complex) → field_ops(complex) → set(complex) → set(complex) → set(complex)",
	Equations: []string{
		"∀F:field_ops(complex). ∀E:field_ops(complex). ∀P:set(complex). ∀W:set(complex). " +
			"    adic_base(F, E, P, W) = image(adic_lift(F, E, P, W), adic_field(F, P).carrier)",
	},
})}

var AdicGroupDef = adicGroupDefThm{family.Define(registry.DefEntry{
	Name: "AdicGroupDef",
	Key:  "prop_11e228ef9b12e9f0",
	Deps: []registry.EntryLike{
		AdicBaseDef,
		AdicFieldDef,
	},
	Const: "adic_group",
	Type: "field_ops(complex) → " +
		"field_ops(complex) → " +
		"set(complex) → " +
		"set(complex) → " +
		"group_ops(permutation(complex))",
	Equations: []string{
		"∀F:field_ops(complex). ∀E:field_ops(complex). ∀P:set(complex). ∀W:set(complex). " +
			"    adic_group(F, E, P, W) = " +
			"    galois_group(adic_field(E, W), adic_base(F, E, P, W), adic_field(E, W).carrier)",
	},
})}
