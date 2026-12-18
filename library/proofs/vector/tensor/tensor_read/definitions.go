package tensor_read

import (
	"github.com/euc-ai/xugo/library/registry"
)

var DepthRulesDef = depthRulesDefThm{family.Define(registry.DefEntry{
	Name:  "DepthRulesDef",
	Key:   "prop_d0557770eb3e87af",
	Deps:  []registry.EntryLike{},
	Const: "depth_rules",
	Type:  "ring_ops(A) → num → (A → ((num → real) → real) → bool) → bool",
	Equations: []string{
		"∀R:ring_ops(A). ∀q:num. ∀D:(A → ((num → real) → real) → bool). " +
			"    depth_rules(R, q, D) ⇔ " +
			"    (∀x y:A. ∀f g:((num → real) → real). " +
			"        x ∈ R.carrier ∧ y ∈ R.carrier ∧ D(x, f) ∧ D(y, g) ⇒ " +
			"        D(R.add(x, y), λu:(num → real). min(f(u), g(u))) ∧ " +
			"        ((∃x:(num → real). ∃b:real. " +
			"                vec⟨2⟩(real_of_num(0), x) ∧ " +
			"                (∀y:(num → real). " +
			"                    vec⟨2⟩(real_of_num(0), y) ⇒ b ≤ f(y) + g(vec_add(real_sub, x, y)))) ⇒ " +
			"            D(R.mul(x, y), plane_convolution(f, g))) ∧ " +
			"        (x = y ⇒ D(x, λu:(num → real). max(f(u), g(u))))) ∧ " +
			"    (∀x:A. ∀f:((num → real) → real). ∀j:num. " +
			"        x ∈ R.carrier ∧ D(x, f) ⇒ " +
			"        D(monoid_pow(R.mul, R.one, x, q ^ j), " +
			"            λu:(num → real). &(q ^ j) * f(λi:num. u(i) / &(q ^ j))))",
	},
})}

var FormalDepthDef = formalDepthDefThm{family.Define(registry.DefEntry{
	Name: "FormalDepthDef",
	Key:  "prop_be28028591b01c1f",
	Deps: []registry.EntryLike{
		DepthRulesDef,
	},
	Const: "formal_depth",
	Type: "ring_ops(A) → " +
		"num → " +
		"(A → ((num → real) → real) → bool) → " +
		"A → " +
		"((num → real) → real) → " +
		"bool",
	Equations: []string{
		"∀R:ring_ops(A). ∀q:num. ∀P:(A → ((num → real) → real) → bool). ∀x:A. ∀f:((num → real) → real). " +
			"    formal_depth(R, q, P, x, f) ⇔ " +
			"    ∀D:(A → ((num → real) → real) → bool). " +
			"        depth_rules(R, q, D) ∧ (∀y:A. ∀g:((num → real) → real). P(y, g) ⇒ D(y, g)) ⇒ D(x, f)",
	},
})}
