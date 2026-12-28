package disk_value

import (
	"github.com/euc-ai/xugo/library/registry"
)

var DiskBoundaryValueDef = diskBoundaryValueDefThm{family.Define(registry.DefEntry{
	Name:  "DiskBoundaryValueDef",
	Key:   "prop_6192d6f1988bf626",
	Deps:  []registry.EntryLike{},
	Const: "disk_boundary_value",
	Type: "(num → bool) → " +
		"(prod(num, num) → prod(num, num)) → " +
		"num → " +
		"(num → prod(num, num)) → " +
		"num → " +
		"(num → (num → num) → int) → " +
		"(num → num) → " +
		"int",
	Equations: []string{
		"∀V:(num → bool). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀n:num. " +
			"∀b:(num → prod(num, num)). " +
			"∀w:num. " +
			"∀f:(num → (num → num) → int). " +
			"∀x:(num → num). " +
			"    disk_boundary_value(V, σ, n, b, w, f, x) = " +
			"    port_contract(V, σ, 2 ^ w, f, λd:prod(num, num). nat_sum({i:num | i < n ∧ b(i) = d}, x))",
	},
})}

var DiskBoundedPieceDef = diskBoundedPieceDefThm{family.Define(registry.DefEntry{
	Name: "DiskBoundedPieceDef",
	Key:  "prop_8f1711545cb8c623",
	Deps: []registry.EntryLike{
		DiskBoundaryValueDef,
	},
	Const: "disk_bounded_piece",
	Type:  "num → num → num → ((num → num) → int) → bool",
	Equations: []string{
		"∀s:num. ∀w:num. ∀h:num. ∀F:((num → num) → int). " +
			"    disk_bounded_piece(s, w, h, F) ⇔ " +
			"    ∃V:set(num). " +
			"    ∃σ:(prod(num, num) → prod(num, num)). " +
			"    ∃b:(num → prod(num, num)). " +
			"    ∃f:(num → (num → num) → int). " +
			"        port_map_on(V, σ) ∧ " +
			"        card(V) ≤ 3 * s ∧ " +
			"        injective_on({i:num | i < s}, b) ∧ " +
			"        port_boundary(s, b) ⊆ port_open(V, σ) ∧ " +
			"        port_disk(V, σ, s, b) ∧ " +
			"        (∀v:num. ∀x:(num → num). v ∈ V ⇒ |f(v, x)| ≤ int_of_num(2 ^ h)) ∧ " +
			"        (∀x:(num → num). " +
			"            F(x) = " +
			"            COND(∀i:num. i < s ⇒ x(i) < 2 ^ w, " +
			"                disk_boundary_value(V, σ, s, b, h, f, x), " +
			"                int_of_num(0)))",
	},
})}

// DiskTablesWithinDef — the tables g on V lie within width h: each is at most 2^h in size, and
// each vanishes at a labelling one of whose four ports carries a label from 2^h on.
var DiskTablesWithinDef = diskTablesWithinDefThm{family.Define(registry.DefEntry{
	Name:  "DiskTablesWithinDef",
	Key:   "prop_4e074eccf1897768",
	Deps:  []registry.EntryLike{},
	Const: "disk_tables_within",
	Type:  "(num → bool) → num → (num → (num → num) → int) → bool",
	Equations: []string{
		"∀V:set(num). ∀h:num. ∀g:(num → (num → num) → int). " +
			"    disk_tables_within(V, h, g) ⇔ " +
			"    (∀v:num. ∀y:(num → num). v ∈ V ⇒ |g(v, y)| ≤ 2 ^ h) ∧ " +
			"    (∀v:num. ∀y:(num → num). ∀p:num. v ∈ V ∧ p < 4 ∧ 2 ^ h ≤ y(p) ⇒ g(v, y) = 0)",
	},
})}
