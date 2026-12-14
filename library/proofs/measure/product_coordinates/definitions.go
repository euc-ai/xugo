package product_coordinates

import (
	"github.com/euc-ai/xugo/library/registry"
)

var ProductLebesgueDef = productLebesgueDefThm{family.Define(registry.DefEntry{
	Name:  "ProductLebesgueDef",
	Key:   "prop_cf122558a2260c15",
	Deps:  []registry.EntryLike{},
	Const: "product_lebesgue",
	Type:  "num → (set(num → real) → extended_nonneg_real)",
	Equations: []string{
		"∀n:num. " +
			"    product_lebesgue(n) = " +
			"    εm:(set(num → real) → extended_nonneg_real). " +
			"        measure_on({x:num → real | vec⟨n⟩(real_of_num(0), x)}, " +
			"            borel_sets(euclidean_topology(n)), " +
			"            m) ∧ " +
			"        (∀a b:(num → real). " +
			"            (∀i:num. i < n ⇒ a(i) ≤ b(i)) ⇒ " +
			"            m({x:num → real | " +
			"                    vec⟨n⟩(real_of_num(0), x) ∧ (∀i:num. i < n ⇒ a(i) ≤ x(i) ∧ x(i) < b(i))}) = " +
			"            extended_of_real(real_product({i:num | i < n}, λi:num. b(i) - a(i))))",
	},
})}

var PolarDirectionDef = polarDirectionDefThm{family.Define(registry.DefEntry{
	Name:  "PolarDirectionDef",
	Key:   "prop_c74b0144553eefa4",
	Deps:  []registry.EntryLike{},
	Const: "polar_direction",
	Type:  "real → (num → real)",
	Equations: []string{
		"∀a:real. polar_direction(a) = λi:num. COND(i = 0, cos(a), COND(i = 1, sin(a), &0))",
	},
})}
