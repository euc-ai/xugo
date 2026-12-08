// definitions.go — the separable closure of a subfield inside a field.

package separable_closure

import (
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/galois_correspondence"
	"github.com/euc-ai/xugo/library/registry"
)

// SeparableClosureDef — The members of a field that are separable over a subfield.
var SeparableClosureDef = separableClosureDefThm{family.Define(registry.DefEntry{
	Name:  "SeparableClosureDef",
	Key:   "prop_d8ddeae9b0f7c918",
	Const: "separable_closure",
	Type:  "field_ops(A) → set(A) → set(A)",
	Equations: []string{
		"∀M:field_ops(A). ∀K:set(A). " +
			"    separable_closure(M, K) = {x:A | x ∈ M.carrier ∧ separable_over(M, K, x)}",
	},
	Reading: "The separable closure of K inside M; it is a separable closure " +
		"of K in the absolute sense when M is algebraically closed. Its Galois group " +
		"over K is galois_group(M, K, separable_closure(M, K)), the automorphisms as " +
		"permutations of the whole type that move nothing outside it.",
})}
