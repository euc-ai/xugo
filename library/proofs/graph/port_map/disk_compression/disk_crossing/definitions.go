package disk_crossing

import (
	"github.com/euc-ai/xugo/library/registry"
)

var DiskCrossDef = diskCrossDefThm{family.Define(registry.DefEntry{
	Name:  "DiskCrossDef",
	Key:   "prop_bfc88f006da95c8",
	Deps:  []registry.EntryLike{},
	Const: "disk_cross",
	Type:  "(num → num) → real",
	Equations: []string{
		"∀x:(num → num). disk_cross(x) = COND(x(0) = x(2) ∧ x(1) = x(3), &1, &0)",
	},
})}

var DiskGridDef = diskGridDefThm{family.Define(registry.DefEntry{
	Name:  "DiskGridDef",
	Key:   "prop_4a97870c44bbd844",
	Deps:  []registry.EntryLike{},
	Const: "disk_grid",
	Type:  "num → num → (num → num → num → num → real) → (num → num) → real",
	Equations: []string{
		"∀a:num. ∀b:num. ∀f:(num → num → num → num → real). ∀x:(num → num). " +
			"    disk_grid(a, b, f, x) = " +
			"    real_sum(indexed_functions({i:num | i < 4}, " +
			"            λi:num. 0, " +
			"            λi:num. {j:num | j < 2 ^ COND(rem(i, 2) = 0, a, b)}), " +
			"        λy:(num → num). " +
			"            real_product({i:num | i < 4}, λi:num. f(i, x(i), y(rem(i + 3, 4)), y(i))))",
	},
})}

var DiskCrossingRuleDef = diskCrossingRuleDefThm{family.Define(registry.DefEntry{
	Name: "DiskCrossingRuleDef",
	Key:  "prop_e834e60358d36d21",
	Deps: []registry.EntryLike{
		DiskCrossDef,
		DiskGridDef,
	},
	Const: "disk_crossing_rule",
	Type:  "bool",
	Equations: []string{
		"disk_crossing_rule ⇔ " +
			"∀A D:num. " +
			"    0 < A ∧ 0 < D ⇒ " +
			"    ∃C N:num. ∀w:num. " +
			"        N ≤ w ⇒ " +
			"        ∃m:num. ∃a b:(num → num). ∃f:(num → num → num → num → num → real). " +
			"            m ^ D ≤ 2 ^ w ∧ " +
			"            (∀j:num. " +
			"                j < m ⇒ " +
			"                a(j) + b(j) ≤ w ∧ (∀i x u v:num. real_dyadic(C * w, f(j, i, x, u, v)))) ∧ " +
			"            (∀x:(num → num). " +
			"                (∀i:num. i < 4 ⇒ x(i) < 2 ^ w) ⇒ " +
			"                real_near(A * w, " +
			"                    real_of_num(1) / &2 ^ (A * w), " +
			"                    disk_cross(x), " +
			"                    real_sum({j:num | j < m}, λj:num. disk_grid(a(j), b(j), f(j), x))))",
	},
})}

var PolygonEnergyDef = polygonEnergyDefThm{family.Define(registry.DefEntry{
	Name:  "PolygonEnergyDef",
	Key:   "prop_4fd8f70ee914883d",
	Deps:  []registry.EntryLike{},
	Const: "polygon_energy",
	Type:  "num → (prod(num, num) → num) → num",
	Equations: []string{
		"∀N:num. ∀u:(prod(num, num) → num). " +
			"    polygon_energy(N, u) = " +
			"    nat_sum({i:num | i < N}, " +
			"        λi:num. nat_sum({j:num | i < j ∧ j < N}, λj:num. u((i, j)) * (j - i) * (N - (j - i))))",
	},
})}
