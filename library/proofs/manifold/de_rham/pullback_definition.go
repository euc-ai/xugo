// Pullback on cohomology is induced by the degreewise pullback of forms.

package de_rham

import (
	"github.com/euc-ai/xugo/library/registry"
)

var PullbackDef = pullbackDefThm{family.Define(registry.DefEntry{
	Name:  "PullbackDef",
	Key:   "prop_c6a0f9e498541724",
	Const: "de_rham_pullback",
	Type: "manifold_ops(A) → " +
		"manifold_ops(B) → " +
		"num → " +
		"(A → B) → " +
		"set(prod(set(B), B → num → real) → (num → real) → (num → num → real) → real) → " +
		"set(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real)",
	Deps: []registry.EntryLike{ComplexDef},
	Reading: "Pullback is contravariant: a map from M to N sends target cohomology on " +
		"N to source cohomology on M. Functor laws are asserted on actual cohomology classes.",
	Equations: []string{
		"∀M:manifold_ops(A). " +
			"∀N:manifold_ops(B). " +
			"∀k:num. " +
			"∀f:(A → B). " +
			"∀s:set(prod(set(B), B → num → real) → (num → real) → (num → num → real) → real). " +
			"    de_rham_pullback(M, N, k, f)(s) = " +
			"    cohomology_map(de_rham_complex(M), λq:num. manifold_form_pullback(M, N, q, f), k, s)",
	},
})}
