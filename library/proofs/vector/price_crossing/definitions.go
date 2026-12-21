package price_crossing

import (
	"github.com/euc-ai/xugo/library/registry"
)

var OccupationCountDef = occupationCountDefThm{family.Define(registry.DefEntry{
	Name:  "OccupationCountDef",
	Key:   "prop_51ffb7bda8e77f8b",
	Deps:  []registry.EntryLike{},
	Const: "occupation_count",
	Type:  "real → num",
	Equations: []string{
		"∀h:real. occupation_count(h) = card(occupation_states(h))",
	},
})}

var CrossingMatricesDef = crossingMatricesDefThm{family.Define(registry.DefEntry{
	Name:  "CrossingMatricesDef",
	Key:   "prop_8c30bb9e9e16760d",
	Deps:  []registry.EntryLike{},
	Const: "crossing_matrices",
	Type:  "num → num → num → num → bool",
	Equations: []string{
		"∀a b p q:num. " +
			"    crossing_matrices(a, b, p, q) ⇔ " +
			"    ∃F G H K:(num → num → num → int). ∀i j k l:num. " +
			"        i < a ∧ k < a ∧ j < b ∧ l < b ⇒ " +
			"        COND(i = k ∧ j = l, int_of_num(1), int_of_num(0)) = " +
			"        (Σ_{s<p} F(i, j, s) * G(k, l, s)) + (Σ_{s<q} H(i, l, s) * K(k, j, s))",
	},
})}
