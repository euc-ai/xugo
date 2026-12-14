package cat_comparison

import (
	"github.com/euc-ai/xugo/library/registry"
)

var MetricInterpolantDef = metricInterpolantDefThm{family.Define(registry.DefEntry{
	Name:  "MetricInterpolantDef",
	Key:   "prop_83ea2eff459e00cd",
	Deps:  []registry.EntryLike{},
	Const: "metric_interpolant",
	Type:  "set(A) → (A → A → real) → A → A → real → A → bool",
	Equations: []string{
		"∀M:set(A). ∀d:(A → A → real). ∀x y:A. ∀t:real. ∀z:A. " +
			"    metric_interpolant(M, d, x, y, t, z) ⇔ " +
			"    z ∈ M ∧ d(x, z) = t * d(x, y) ∧ d(z, y) = (&1 - t) * d(x, y)",
	},
})}

var CatSpaceDef = catSpaceDefThm{family.Define(registry.DefEntry{
	Name: "CatSpaceDef",
	Key:  "prop_b09920b9e1f926ec",
	Deps: []registry.EntryLike{
		MetricInterpolantDef,
	},
	Const: "cat_space",
	Type:  "set(A) → (A → A → real) → bool",
	Equations: []string{
		"∀M:set(A). ∀d:(A → A → real). " +
			"    cat_space(M, d) ⇔ " +
			"    metric_space(M, d) ∧ " +
			"    (∀x y:A. ∀t:real. " +
			"        x ∈ M ∧ y ∈ M ∧ &0 ≤ t ∧ t ≤ &1 ⇒ ∃z:A. metric_interpolant(M, d, x, y, t, z)) ∧ " +
			"    (∀x y z w:A. ∀t:real. " +
			"        x ∈ M ∧ y ∈ M ∧ w ∈ M ∧ &0 ≤ t ∧ t ≤ &1 ∧ metric_interpolant(M, d, x, y, t, z) ⇒ " +
			"        d(w, z) ^ 2 ≤ (&1 - t) * d(w, x) ^ 2 + t * d(w, y) ^ 2 - t * (&1 - t) * d(x, y) ^ 2)",
	},
})}

var CatRayDef = catRayDefThm{family.Define(registry.DefEntry{
	Name:  "CatRayDef",
	Key:   "prop_9c51e781a41a8504",
	Deps:  []registry.EntryLike{},
	Const: "cat_ray",
	Type:  "set(A) → (A → A → real) → (real → A) → bool",
	Equations: []string{
		"∀M:set(A). ∀d:(A → A → real). ∀u:(real → A). " +
			"    cat_ray(M, d, u) ⇔ " +
			"    (∀s:real. &0 ≤ s ∧ s ≤ &1 ⇒ u(s) ∈ M) ∧ " +
			"    (∀s t:real. &0 ≤ s ∧ s ≤ &1 ∧ &0 ≤ t ∧ t ≤ &1 ⇒ d(u(s), u(t)) = |s - t|)",
	},
})}
