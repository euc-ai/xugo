package bose_measure

import (
	"github.com/euc-ai/xugo/library/registry"
)

var BoseHingesDef = boseHingesDefThm{family.Define(registry.DefEntry{
	Name:  "BoseHingesDef",
	Key:   "prop_604da97f62b1c696",
	Deps:  []registry.EntryLike{},
	Const: "bose_hinges",
	Type:  "(set(num → real) → extended_nonneg_real) → bool",
	Equations: []string{
		"∀m:(set(num → real) → extended_nonneg_real). " +
			"    bose_hinges(m) ⇔ " +
			"    measure_on({x:num → real | vec⟨2⟩(real_of_num(0), x)} ∖ {λi:num. real_of_num(0)}, " +
			"        borel_sets(subtopology(euclidean_topology(2), " +
			"                {x:num → real | vec⟨2⟩(real_of_num(0), x)} ∖ {λi:num. real_of_num(0)})), " +
			"        m) ∧ " +
			"    (∀v:(num → real). ∀a:real. " +
			"        vec⟨2⟩(real_of_num(0), v) ∧ &0 < a ⇒ " +
			"        real_integrable({x:num → real | vec⟨2⟩(real_of_num(0), x)} ∖ {λi:num. real_of_num(0)}, " +
			"            borel_sets(subtopology(euclidean_topology(2), " +
			"                    {x:num → real | vec⟨2⟩(real_of_num(0), x)} ∖ {λi:num. real_of_num(0)})), " +
			"            m, " +
			"            λx:(num → real). max(dot⟨2⟩(real_add, real_mul, v, x) - a, &0)) ∧ " +
			"        measure_integral({x:num → real | vec⟨2⟩(real_of_num(0), x)} ∖ {λi:num. real_of_num(0)}, " +
			"            borel_sets(subtopology(euclidean_topology(2), " +
			"                    {x:num → real | vec⟨2⟩(real_of_num(0), x)} ∖ {λi:num. real_of_num(0)})), " +
			"            m, " +
			"            λx:(num → real). max(dot⟨2⟩(real_add, real_mul, v, x) - a, &0)) = " +
			"        COND(‖v‖_2 = &0, &0, -(‖v‖_2) * log(&1 - exp(-a / ‖v‖_2))))",
	},
})}

var BoseMassDef = boseMassDefThm{family.Define(registry.DefEntry{
	Name: "BoseMassDef",
	Key:  "prop_e3b41ef9767da18b",
	Deps: []registry.EntryLike{
		BoseHingesDef,
	},
	Const: "bose_mass",
	Type:  "(set(num → real) → extended_nonneg_real)",
	Equations: []string{
		"bose_mass = εm:(set(num → real) → extended_nonneg_real). bose_hinges(m)",
	},
})}
