package integer_split

import (
	"github.com/euc-ai/xugo/library/registry"
)

var SplitBasisDef = splitBasisDefThm{family.Define(registry.DefEntry{
	Name:  "SplitBasisDef",
	Key:   "prop_d1c532dc39a41a90",
	Deps:  []registry.EntryLike{},
	Const: "split_basis",
	Type:  "field_ops(complex) → (num → complex) → real → real → bool",
	Equations: []string{
		"∀K:field_ops(complex). ∀b:(num → complex). ∀a:real. ∀c:real. " +
			"    split_basis(K, b, a, c) ⇔ " +
			"    nf_host(K) ∧ " +
			"    integral_basis(field_ring(K), nf_degree(K), b) ∧ " +
			"    &1 ≤ a ∧ " +
			"    &1 ≤ c ∧ " +
			"    (∀x:complex. ∀r:real. " +
			"        &0 ≤ r ⇒ " +
			"        ((x ∈ nf_box(K, r) ⇒ " +
			"                ∀i:num. i < nf_degree(K) ⇒ |real_of_int(nf_coordinates(K, b, x, i))| ≤ c * r) ∧ " +
			"            (x ∈ nf_integers(K).carrier ∧ " +
			"                (∀i:num. i < nf_degree(K) ⇒ |real_of_int(nf_coordinates(K, b, x, i))| ≤ r) ⇒ " +
			"                x ∈ nf_box(K, a * r))))",
	},
})}

var WallPolygonDef = wallPolygonDefThm{family.Define(registry.DefEntry{
	Name:  "WallPolygonDef",
	Key:   "prop_1377f8895d1467cc",
	Deps:  []registry.EntryLike{},
	Const: "wall_polygon",
	Type:  "set(num → real) → bool",
	Equations: []string{
		"∀U:set(num → real). " +
			"    wall_polygon(U) ⇔ finite(U) ∧ digit_axis(&0) ∈ U ∧ (∀u:(num → real). u ∈ U ⇒ digit_plane(u))",
	},
})}

var SplitProjectionDef = splitProjectionDefThm{family.Define(registry.DefEntry{
	Name:  "SplitProjectionDef",
	Key:   "prop_afac41363a6e2f86",
	Deps:  []registry.EntryLike{},
	Const: "split_projection",
	Type: "set(num) → " +
		"((num → real) → num → num → num) → " +
		"set(num) → " +
		"((num → real) → num → num → num) → " +
		"(num → num) → " +
		"bool",
	Equations: []string{
		"∀E:set(num). " +
			"∀V:((num → real) → num → num → num). " +
			"∀L:set(num). " +
			"∀W:((num → real) → num → num → num). " +
			"∀p:(num → num). " +
			"    split_projection(E, V, L, W, p) ⇔ " +
			"    centered_labels(E, V) ∧ " +
			"    centered_labels(L, W) ∧ " +
			"    image(p, L) = E ∧ " +
			"    (∀u:(num → real). ∀i j:num. i ∈ L ∧ j ∈ L ∧ W(u, i) = W(u, j) ⇒ V(u, p(i)) = V(u, p(j)))",
	},
})}

var SplitIncrementDef = splitIncrementDefThm{family.Define(registry.DefEntry{
	Name:  "SplitIncrementDef",
	Key:   "prop_de10030d6db5878a",
	Deps:  []registry.EntryLike{},
	Const: "split_increment",
	Type: "set(num) → " +
		"((num → real) → num → num → num) → " +
		"set(num) → " +
		"((num → real) → num → num → num) → " +
		"(num → num) → " +
		"real → " +
		"real → " +
		"ring_ops(A) → " +
		"(site_tensor(A, num → real) → real) → " +
		"bool",
	Equations: []string{
		"∀E:set(num). " +
			"∀V:((num → real) → num → num → num). " +
			"∀L:set(num). " +
			"∀W:((num → real) → num → num → num). " +
			"∀p:(num → num). " +
			"∀z:real. " +
			"∀ε:real. " +
			"∀R:ring_ops(A). " +
			"∀G:(site_tensor(A, num → real) → real). " +
			"    split_increment(E, V, L, W, p, z, ε, R, G) ⇔ " +
			"    ∀Y:((num → real) → num → num → num). ∀Z:((num → real) → num → num → num). " +
			"        centered_labels(E, Y) ∧ " +
			"        centered_labels(L, Z) ∧ " +
			"        (∀u:(num → real). ∀i j:num. i ∈ E ∧ j ∈ E ∧ Y(u, i) = Y(u, j) ⇒ V(u, i) = V(u, j)) ∧ " +
			"        (∀u:(num → real). ∀i j:num. " +
			"            i ∈ L ∧ j ∈ L ⇒ " +
			"            (Z(u, i) = Z(u, j) ⇔ W(u, i) = W(u, j) ∧ Y(u, p(i)) = Y(u, p(j)))) ⇒ " +
			"        signal_price(R, G, E, Y) + z ≤ signal_price(R, G, L, Z) ∧ " +
			"        signal_price(R, G, L, Z) ≤ signal_price(R, G, E, Y) + z + ε",
	},
})}

var AngularCutsDef = angularCutsDefThm{family.Define(registry.DefEntry{
	Name:  "AngularCutsDef",
	Key:   "prop_76b9ca0d9bc149eb",
	Deps:  []registry.EntryLike{},
	Const: "angular_cuts",
	Type:  "num → (num → real) → bool",
	Equations: []string{
		"∀k:num. ∀t:(num → real). " +
			"    angular_cuts(k, t) ⇔ " +
			"    2 ≤ k ∧ " +
			"    t(k) = t(0) + &2 * π ∧ " +
			"    (∀i:num. i < k ⇒ t(i) < t(i + 1)) ∧ " +
			"    (∃i j:num. i < j ∧ j < k ∧ t(j) = t(i) + π)",
	},
})}

var HeldPolygonDef = heldPolygonDefThm{family.Define(registry.DefEntry{
	Name: "HeldPolygonDef",
	Key:  "prop_489ce79079f28750",
	Deps: []registry.EntryLike{
		WallPolygonDef,
	},
	Const: "held_polygon",
	Type:  "set(num) → ((num → real) → num → num → num) → (num → A) → set(num → real) → bool",
	Equations: []string{
		"∀E:set(num). ∀V:((num → real) → num → num → num). ∀x:(num → A). ∀U:set(num → real). " +
			"    held_polygon(E, V, x, U) ⇔ " +
			"    wall_polygon(U) ∧ (∀u:(num → real). u ∈ U ⇒ label_holds(E, V, u, x))",
	},
})}

var SplitBirthDef = splitBirthDefThm{family.Define(registry.DefEntry{
	Name: "SplitBirthDef",
	Key:  "prop_24e7938249511e20",
	Deps: []registry.EntryLike{
		SplitIncrementDef,
		SplitProjectionDef,
	},
	Const: "split_birth",
	Type: "set(num) → " +
		"((num → real) → num → num → num) → " +
		"set(num) → " +
		"((num → real) → num → num → num) → " +
		"(num → num) → " +
		"real → " +
		"real → " +
		"bool",
	Equations: []string{
		"∀E:set(num). " +
			"∀V:((num → real) → num → num → num). " +
			"∀L:set(num). " +
			"∀W:((num → real) → num → num → num). " +
			"∀p:(num → num). " +
			"∀z:real. " +
			"∀ε:real. " +
			"    split_birth(E, V, L, W, p, z, ε) ⇔ " +
			"    split_projection(E, V, L, W, p) ∧ " +
			"    &0 ≤ z ∧ " +
			"    (∀R:ring_ops(complex). ∀G:(site_tensor(complex, num → real) → real). " +
			"        geom_price(R, G) ⇒ split_increment(E, V, L, W, p, z, ε, R, G)) ∧ " +
			"    (∀R:ring_ops(num). ∀G:(site_tensor(num, num → real) → real). " +
			"        geom_price(R, G) ⇒ split_increment(E, V, L, W, p, z, ε, R, G))",
	},
})}
