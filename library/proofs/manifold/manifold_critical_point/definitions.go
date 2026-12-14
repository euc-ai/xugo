// Chartwise nullity, critical points and regular values retain their manifold carriers.

package manifold_critical_point

import (
	_ "github.com/euc-ai/xugo/library/proofs/manifold/smooth_manifold"
	_ "github.com/euc-ai/xugo/library/proofs/vector/vec_critical_point"
	_ "github.com/euc-ai/xugo/library/proofs/vector/vec_null"
	"github.com/euc-ai/xugo/library/registry"
)

var NullSetDef = nullSetDefThm{family.Define(registry.DefEntry{
	Name:  "NullSetDef",
	Key:   "prop_ccb6b387d8a0ef8d",
	Const: "manifold_null_set",
	Type:  "manifold_ops(A) → set(A) → bool",
	Reading: "Nullity is measured in every smoothly compatible chart, and K must lie in " +
		"the manifold carrier. No measure or orientation is chosen. The laws supply the " +
		"manifold hypothesis; on a genuine zero-dimensional manifold only the empty set is null.",
	Deps: []registry.EntryLike{},
	Equations: []string{
		"∀M:manifold_ops(A). ∀K:set(A). " +
			"    manifold_null_set(M, K) ⇔ " +
			"    K ⊆ ⋃M.topology ∧ " +
			"    (∀c:prod(set(A), A → num → real). " +
			"        compatible_chart(M, c) ⇒ vec_null_set⟨M.dim⟩(image(snd(c), K ∩ fst(c))))",
	},
})}

var CriticalPointDef = criticalPointDefThm{family.Define(registry.DefEntry{
	Name:  "CriticalPointDef",
	Key:   "prop_461f9240671598cc",
	Const: "manifold_critical_point",
	Type:  "manifold_ops(A) → manifold_ops(B) → (A → B) → A → bool",
	Reading: "The existential chart test uses failure of surjectivity on " +
		"normalized finite-dimensional vectors. Smoothness is not part of this " +
		"predicate and is a premise of its coordinate-invariance laws. Only " +
		"active chart pairs are tested, on their open chart-preimage domains.",
	Deps: []registry.EntryLike{},
	Equations: []string{
		"∀M:manifold_ops(A). ∀N:manifold_ops(B). ∀f:(A → B). ∀x:A. " +
			"    manifold_critical_point(M, N, f, x) ⇔ " +
			"    x ∈ ⋃M.topology ∧ " +
			"    (∃c:prod(set(A), A → num → real). ∃d:prod(set(B), B → num → real). " +
			"        compatible_chart(M, c) ∧ " +
			"        compatible_chart(N, d) ∧ " +
			"        x ∈ fst(c) ∧ " +
			"        f(x) ∈ fst(d) ∧ " +
			"        vec_critical_point⟨M.dim, N.dim⟩(«coordinate map»(c, d, f), snd(c)(x)))",
	},
})}

var RegularValueDef = regularValueDefThm{family.Define(registry.DefEntry{
	Name:  "RegularValueDef",
	Key:   "prop_8580f263ea5953a6",
	Const: "manifold_regular_value",
	Type:  "manifold_ops(A) → manifold_ops(B) → (A → B) → B → bool",
	Reading: "A regular value lies in the target carrier and has no critical point " +
		"in its fiber. An empty fiber is allowed. Without the smooth-map hypothesis this " +
		"is only the displayed predicate, not a theorem about differentials.",
	Deps: []registry.EntryLike{CriticalPointDef},
	Equations: []string{
		"∀M:manifold_ops(A). ∀N:manifold_ops(B). ∀f:(A → B). ∀y:B. " +
			"    manifold_regular_value(M, N, f, y) ⇔ " +
			"    y ∈ ⋃N.topology ∧ (∀z:A. z ∈ ⋃M.topology ∧ f(z) = y ⇒ ¬manifold_critical_point(M, N, f, z))",
	},
})}
