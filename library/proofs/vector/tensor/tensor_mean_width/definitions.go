package tensor_mean_width

import (
	"github.com/euc-ai/xugo/library/registry"
)

var HalfArcDef = halfArcDefThm{family.Define(registry.DefEntry{
	Name:  "HalfArcDef",
	Key:   "prop_9d7ad9e24575b49c",
	Deps:  []registry.EntryLike{},
	Const: "half_arc",
	Type:  "((num → real) → real) → real",
	Equations: []string{
		"∀h:((num → real) → real). " +
			"    half_arc(h) = real_integral(λt:real. h(polar_direction(t)), &0, &2 * π) / &2",
	},
})}

var PlaneWidthDef = planeWidthDefThm{family.Define(registry.DefEntry{
	Name: "PlaneWidthDef",
	Key:  "prop_4d9df33cc6b4abf",
	Deps: []registry.EntryLike{
		HalfArcDef,
	},
	Const: "plane_width",
	Type:  "set(num → real) → real",
	Equations: []string{
		"∀S:set(num → real). plane_width(S) = half_arc(plane_support(S))",
	},
})}

var GeomPriceDef = geomPriceDefThm{family.Define(registry.DefEntry{
	Name: "GeomPriceDef",
	Key:  "prop_f3283229d3c79a6c",
	Deps: []registry.EntryLike{
		PlaneWidthDef,
	},
	Const: "geom_price",
	Type:  "ring_ops(A) → (site_tensor(A, num → real) → real) → bool",
	Equations: []string{
		"∀R:ring_ops(A). ∀H:(site_tensor(A, num → real) → real). " +
			"    geom_price(R, H) ⇔ " +
			"    (∃F:field_ops(A). field_on(F) ∧ R = field_ring(F)) ∧ " +
			"    spectral_prices(R, " +
			"        {x:num → real | vec⟨2⟩(real_of_num(0), x)}, " +
			"        λT:site_tensor(A, num → real). H(T) / log(real_of_num(2))) ∧ " +
			"    (∀S:set(num → real). " +
			"        finite(S) ∧ S ≠ ∅ ∧ S ⊆ {x:num → real | vec⟨2⟩(real_of_num(0), x)} ⇒ " +
			"        H(site_diagonal(R, S, number_labels(2))) = plane_width(S) * log(real_of_num(2)))",
	},
})}

var PolygonFanDef = polygonFanDefThm{family.Define(registry.DefEntry{
	Name:  "PolygonFanDef",
	Key:   "prop_677facb267052b3c",
	Deps:  []registry.EntryLike{},
	Const: "polygon_fan",
	Type:  "set(num → real) → num → (num → real) → (num → num → real) → bool",
	Equations: []string{
		"∀S:set(num → real). ∀n:num. ∀a:(num → real). ∀v:(num → num → real). " +
			"    polygon_fan(S, n, a, v) ⇔ " +
			"    0 < n ∧ " +
			"    a(n) = a(0) + &2 * π ∧ " +
			"    v(n) = v(0) ∧ " +
			"    (∀i:num. " +
			"        i < n ⇒ " +
			"        v(i) ∈ S ∧ " +
			"        a(i) < a(i + 1) ∧ " +
			"        (∀t:real. " +
			"            a(i) ≤ t ∧ t ≤ a(i + 1) ⇒ " +
			"            plane_support(S, polar_direction(t)) = " +
			"            dot⟨2⟩(real_add, real_mul, v(i), polar_direction(t))))",
	},
})}
