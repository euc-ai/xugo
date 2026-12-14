package ultrafilter

import (
	"github.com/euc-ai/xugo/library/registry"
)

var UltraOnDef = ultraOnDefThm{family.Define(registry.DefEntry{
	Name:  "UltraOnDef",
	Key:   "prop_e9116c0901cff02a",
	Deps:  []registry.EntryLike{},
	Const: "ultra_on",
	Type:  "set(set(I)) → bool",
	Equations: []string{
		"∀U:set(set(I)). " +
			"    ultra_on(U) ⇔ " +
			"    ∅ ∉ U ∧ " +
			"    (∀A B:set(I). A ∈ U ∧ B ∈ U ⇒ A ∩ B ∈ U) ∧ " +
			"    (∀A B:set(I). A ∈ U ∧ A ⊆ B ⇒ B ∈ U) ∧ " +
			"    (∀A:set(I). A ∈ U ∨ 𝕌 ∖ A ∈ U)",
	},
})}

var UltraLimitDef = ultraLimitDefThm{family.Define(registry.DefEntry{
	Name:  "UltraLimitDef",
	Key:   "prop_156d36c11dd6150c",
	Deps:  []registry.EntryLike{},
	Const: "ultra_limit",
	Type:  "set(set(I)) → set(set(A)) → (I → A) → A → bool",
	Equations: []string{
		"∀U:set(set(I)). ∀T:set(set(A)). ∀f:(I → A). ∀x:A. " +
			"    ultra_limit(U, T, f, x) ⇔ x ∈ ⋃T ∧ (∀V:set(A). V ∈ T ∧ x ∈ V ⇒ {i:I | f(i) ∈ V} ∈ U)",
	},
})}
