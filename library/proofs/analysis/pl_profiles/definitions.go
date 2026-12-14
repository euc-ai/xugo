package pl_profiles

import (
	"github.com/euc-ai/xugo/library/registry"
)

var TapMaximumDef = tapMaximumDefThm{family.Define(registry.DefEntry{
	Name:  "TapMaximumDef",
	Key:   "prop_560da8a4e61cfe44",
	Deps:  []registry.EntryLike{},
	Const: "tap_maximum",
	Type:  "set(num → real) → (num → real) → real",
	Equations: []string{
		"∀S:set(num → real). ∀x:(num → real). " +
			"    tap_maximum(S, x) = " +
			"    sup({dot⟨2⟩(real_add, real_mul, a, x) + a(2):real | a:num → real | a ∈ S})",
	},
})}

var PlProfileDef = plProfileDefThm{family.Define(registry.DefEntry{
	Name: "PlProfileDef",
	Key:  "prop_40018095ddbe354f",
	Deps: []registry.EntryLike{
		TapMaximumDef,
	},
	Const: "pl_profile",
	Type:  "((num → real) → real) → bool",
	Equations: []string{
		"∀f:((num → real) → real). " +
			"    pl_profile(f) ⇔ " +
			"    ∃C:set(set(num → real)). " +
			"        finite(C) ∧ " +
			"        C ≠ ∅ ∧ " +
			"        (∀S:set(num → real). S ∈ C ⇒ finite(S) ∧ S ≠ ∅) ∧ " +
			"        (∀x:(num → real). " +
			"            vec⟨2⟩(real_of_num(0), x) ⇒ " +
			"            f(x) = inf({tap_maximum(S, x):real | S:set(num → real) | S ∈ C}))",
	},
})}
