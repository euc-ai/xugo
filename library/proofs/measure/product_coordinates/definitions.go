package product_coordinates

import (
	"github.com/euc-ai/xugo/library/registry"
)

// BoxVolumeMeasureDef — `box_volume_measure(n, m)`: m is a measure on the
// Borel sets of ℝⁿ that gives every half-open box the product of its sides.
var BoxVolumeMeasureDef = boxVolumeMeasureDefThm{family.Define(registry.DefEntry{
	Name: "BoxVolumeMeasureDef",
	Key:  "prop_9b495e44ae09a294",
	Reading: "m is a Borel measure on ℝⁿ giving each half-open box the product of " +
		"its sides b(i) − a(i), for corners with a ≤ b: a box with some a(i) > b(i) is " +
		"empty, while its product of sides need not vanish. On ℝ⁰ the one point has mass " +
		"1, the empty product. Product Lebesgue measure is the one the chapter constructs.",
	Const: "box_volume_measure",
	Type:  "num → (set(num → real) → extended_nonneg_real) → bool",
	Equations: []string{
		"∀n:num. ∀m:(set(num → real) → extended_nonneg_real). " +
			"    box_volume_measure(n, m) ⇔ " +
			"    measure_on({x:num → real | vec⟨n⟩(real_of_num(0), x)}, " +
			"        borel_sets(euclidean_topology(n)), " +
			"        m) ∧ " +
			"    (∀a b:(num → real). " +
			"        (∀i:num. i < n ⇒ a(i) ≤ b(i)) ⇒ " +
			"        m(euclidean_box⟨n⟩(a, b)) = " +
			"        extended_of_real(real_product({i:num | i < n}, λi:num. b(i) - a(i))))",
	},
})}

// ProductLebesgueDef — product Lebesgue measure on ℝⁿ: a box-volume measure,
// chosen; one exists in every dimension (ProductLebesgueBoxVolume).
var ProductLebesgueDef = productLebesgueDefThm{family.Define(registry.DefEntry{
	Name:  "ProductLebesgueDef",
	Key:   "prop_1f6c402c1a0558cb",
	Deps:  []registry.EntryLike{BoxVolumeMeasureDef},
	Const: "product_lebesgue",
	Type:  "num → (set(num → real) → extended_nonneg_real)",
	Equations: []string{
		"∀n:num. " +
			"    product_lebesgue(n) = εm:(set(num → real) → extended_nonneg_real). box_volume_measure(n, m)",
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
