package polygon_web

import (
	"github.com/euc-ai/xugo/library/registry"
)

var PolygonLoadDef = polygonLoadDefThm{family.Define(registry.DefEntry{
	Name:  "PolygonLoadDef",
	Key:   "prop_544afdf5cb2d2b29",
	Deps:  []registry.EntryLike{},
	Const: "polygon_load",
	Type:  "num → (prod(num, num) → num) → num → num",
	Equations: []string{
		"∀N:num. ∀u:(prod(num, num) → num). ∀i:num. " +
			"    polygon_load(N, u, i) = nat_sum({j:num | j < N}, λj:num. u((i, j)))",
	},
})}

var PolygonValueDef = polygonValueDefThm{family.Define(registry.DefEntry{
	Name:  "PolygonValueDef",
	Key:   "prop_ec81abc553ceda00",
	Deps:  []registry.EntryLike{},
	Const: "polygon_value",
	Type: "num → " +
		"num → " +
		"num → " +
		"(prod(num, num) → num) → " +
		"(num → num → (num → num) → real) → " +
		"(num → num) → " +
		"real",
	Equations: []string{
		"∀N:num. " +
			"∀s:num. " +
			"∀w:num. " +
			"∀u:(prod(num, num) → num). " +
			"∀g:(num → num → (num → num) → real). " +
			"∀x:(num → num). " +
			"    polygon_value(N, s, w, u, g, x) = " +
			"    real_sum({a:prod(num, num) → num | " +
			"            a ∈ " +
			"            indexed_functions(set_cross({i:num | i < N}, {i:num | i < N}), " +
			"                λp:prod(num, num). 0, " +
			"                λp:prod(num, num). {z:num | z < 2 ^ u(p)}) ∧ " +
			"            (∀i j:num. i < N ∧ j < N ⇒ a((i, j)) = a((j, i)))}, " +
			"        λa:(prod(num, num) → num). " +
			"            real_product({i:num | i < N}, λi:num. g(i, COND(i < s, x(i), 0), λj:num. a((i, j)))))",
	},
})}

var PolygonStraightDef = polygonStraightDefThm{family.Define(registry.DefEntry{
	Name:  "PolygonStraightDef",
	Key:   "prop_80dc85231e58123d",
	Deps:  []registry.EntryLike{},
	Const: "polygon_straight",
	Type:  "num → num → (prod(num, num) → num) → bool",
	Equations: []string{
		"∀N:num. ∀k:num. ∀u:(prod(num, num) → num). " +
			"    polygon_straight(N, k, u) ⇔ " +
			"    ∀a b c d:num. a < b ∧ b < c ∧ c < d ∧ d < N ⇒ u((a, c)) < k ∨ u((b, d)) < k",
	},
})}

var PolygonWebDef = polygonWebDefThm{family.Define(registry.DefEntry{
	Name: "PolygonWebDef",
	Key:  "prop_fc40bb4d85459150",
	Deps: []registry.EntryLike{
		PolygonLoadDef,
	},
	Const: "polygon_web",
	Type: "num → " +
		"num → " +
		"num → " +
		"(prod(num, num) → num) → " +
		"(num → num → (num → num) → real) → " +
		"num → " +
		"bool",
	Equations: []string{
		"∀N:num. ∀s:num. ∀w:num. ∀u:(prod(num, num) → num). ∀g:(num → num → (num → num) → real). ∀C:num. " +
			"    polygon_web(N, s, w, u, g, C) ⇔ " +
			"    0 < s ∧ " +
			"    s ≤ N ∧ " +
			"    (∀i:num. " +
			"        i < N ⇒ " +
			"        polygon_load(N, u, i) ≤ 32 * w ∧ " +
			"        u((i, i)) = 0 ∧ " +
			"        (∀j:num. j < N ⇒ u((i, j)) = u((j, i))) ∧ " +
			"        (∀z:num. ∀v:(num → num). real_dyadic(C * w, g(i, z, v))))",
	},
})}
