package bose_pressure

import (
	"github.com/euc-ai/xugo/library/registry"
)

var RadialCostDef = radialCostDefThm{family.Define(registry.DefEntry{
	Name:  "RadialCostDef",
	Key:   "prop_50c2fea1ef19d258",
	Deps:  []registry.EntryLike{},
	Const: "radial_cost",
	Type:  "((num → real) → real) → real",
	Equations: []string{
		"∀f:((num → real) → real). " +
			"    radial_cost(f) = " +
			"    half_arc(λu:(num → real). " +
			"            lebesgue_integral(λr:real. COND(&0 < r, f(λi:num. r * u(i)) / r ^ 2, &0)))",
	},
})}

var ScaledBoseDef = scaledBoseDefThm{family.Define(registry.DefEntry{
	Name:  "ScaledBoseDef",
	Key:   "prop_ae023ba18d57e2c4",
	Deps:  []registry.EntryLike{},
	Const: "scaled_bose",
	Type:  "real → ((num → real) → real) → real",
	Equations: []string{
		"∀t:real. ∀f:((num → real) → real). " +
			"    scaled_bose(t, f) = " +
			"    measure_integral(vec_plane ∖ {λi:num. real_of_num(0)}, " +
			"        borel_sets(subtopology(euclidean_topology(2), vec_plane ∖ {λi:num. real_of_num(0)})), " +
			"        bose_mass, " +
			"        λx:(num → real). f(λi:num. t * x(i))) / " +
			"    t",
	},
})}
