package unordered_sum

import "github.com/euc-ai/xugo/library/registry"

// SumsDef — `unordered_complex_sums(J, a, z)`: the directed net of finite
// subsums of a over J converges to z.
var SumsDef = sumsDefThm{family.Define(registry.DefEntry{
	Name:  "SumsDef",
	Key:   "prop_296ea8d1a974d86e",
	Const: "unordered_complex_sums",
	Type:  "set(I) → (I → complex) → complex → bool",
	Equations: []string{
		"∀J:set(I). ∀a:(I → complex). ∀z:complex. " +
			"    unordered_complex_sums(J, a, z) ⇔ " +
			"    ∀ε:real. " +
			"        &0 < ε ⇒ " +
			"        ∃F:set(I). " +
			"            finite(F) ∧ " +
			"            F ⊆ J ∧ " +
			"            ∀G:set(I). " +
			"                finite(G) ∧ F ⊆ G ∧ G ⊆ J ⇒ " +
			"                |module_sum(complex_add, complex_of_real(&0), G, a) - z| < ε",
	},
})}

// SumDef — `unordered_complex_sum(J, a)`: the chosen limit of the directed
// net of finite subsums of a over J.
var SumDef = sumDefThm{family.Define(registry.DefEntry{
	Name:  "SumDef",
	Key:   "prop_e49c68fed30b3fe4",
	Const: "unordered_complex_sum",
	Type:  "set(I) → (I → complex) → complex",
	Deps:  []registry.EntryLike{SumsDef},
	Reading: "The chosen value has its summation meaning only when the finite-subset " +
		"net converges. The empty set has sum zero, once existence and uniqueness are applied.",
	Equations: []string{
		"∀J:set(I). ∀a:(I → complex). " +
			"    unordered_complex_sum(J, a) = εz:complex. unordered_complex_sums(J, a, z)",
	},
})}
