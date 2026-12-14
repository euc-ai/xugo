package metric_ultralimit

import (
	"github.com/euc-ai/xugo/library/registry"
)

var BoundedSectionDef = boundedSectionDefThm{family.Define(registry.DefEntry{
	Name:  "BoundedSectionDef",
	Key:   "prop_848e7fb7bc815efd",
	Deps:  []registry.EntryLike{},
	Const: "bounded_section",
	Type: "(num → set(num → real)) → " +
		"(num → (num → real) → (num → real) → real) → " +
		"(num → num → real) → " +
		"(num → real) → " +
		"(num → num → real) → " +
		"bool",
	Equations: []string{
		"∀M:(num → set(num → real)). " +
			"∀d:(num → (num → real) → (num → real) → real). " +
			"∀o:(num → num → real). " +
			"∀a:(num → real). " +
			"∀x:(num → num → real). " +
			"    bounded_section(M, d, o, a, x) ⇔ ∃b:real. ∀i:num. x(i) ∈ M(i) ∧ a(i) * d(i, x(i), o(i)) ≤ b",
	},
})}

var PointedLimitDef = pointedLimitDefThm{family.Define(registry.DefEntry{
	Name: "PointedLimitDef",
	Key:  "prop_44ecfc06f1bf459b",
	Deps: []registry.EntryLike{
		BoundedSectionDef,
	},
	Const: "pointed_limit",
	Type: "set(set(num)) → " +
		"(num → set(num → real)) → " +
		"(num → (num → real) → (num → real) → real) → " +
		"(num → num → real) → " +
		"(num → real) → " +
		"set(num → real) → " +
		"((num → real) → (num → real) → real) → " +
		"((num → num → real) → num → real) → " +
		"bool",
	Equations: []string{
		"∀U:set(set(num)). " +
			"∀M:(num → set(num → real)). " +
			"∀d:(num → (num → real) → (num → real) → real). " +
			"∀o:(num → num → real). " +
			"∀a:(num → real). " +
			"∀X:set(num → real). " +
			"∀D:((num → real) → (num → real) → real). " +
			"∀r:((num → num → real) → num → real). " +
			"    pointed_limit(U, M, d, o, a, X, D, r) ⇔ " +
			"    cat_space(X, D) ∧ " +
			"    metric_complete(X, D) ∧ " +
			"    X = image(r, bounded_section(M, d, o, a)) ∧ " +
			"    (∀x y:(num → num → real). " +
			"        bounded_section(M, d, o, a, x) ∧ bounded_section(M, d, o, a, y) ⇒ " +
			"        ultra_limit(U, real_topology, λi:num. a(i) * d(i, x(i), y(i)), D(r(x), r(y))))",
	},
})}
