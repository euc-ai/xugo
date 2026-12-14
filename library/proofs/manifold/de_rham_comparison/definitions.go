package de_rham_comparison

import (
	"github.com/euc-ai/xugo/library/registry"
)

var ComparisonDef = comparisonDefThm{family.Define(registry.DefEntry{
	Name:  "ComparisonDef",
	Key:   "prop_3a3d14601508fb7",
	Const: "de_rham_comparison",
	Type: "manifold_ops(A) → " +
		"num → " +
		"set(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real) → " +
		"set(((num → real) → A) → real)",
	Reading: "The map goes from de Rham to continuous singular cohomology: the " +
		"integration class I into the smooth singular classes, then inverse_on of the " +
		"continuous-to-smooth restriction r. DeRhamComparisonIsomorphisms proves I and " +
		"r isomorphisms on every smooth manifold, and DeRhamTheorem that the comparison " +
		"is one. No simplex smoothing or arbitrary extension of a form is used.",
	Equations: []string{
		"∀M:manifold_ops(A). " +
			"∀k:num. " +
			"∀s:set(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real). " +
			"    de_rham_comparison(M, k)(s) = " +
			"    inverse_on(cohomology_module(singular_cochain_complex(M.topology), k).carrier, " +
			"        singular_cohomology_restriction(smooth_singular_set(M), k), " +
			"        de_rham_integration_class(M, k)(s))",
	},
})}
