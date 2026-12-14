// Pullback chooses a target chart separately at each source coordinate
// point, and normalizes at both the chart and coordinate-domain levels.

package differential_form

import "github.com/euc-ai/xugo/library/registry"

// PullbackDef — pointwise coordinate pullback through a chosen target chart.
var PullbackDef = pullbackDefThm{family.Define(registry.DefEntry{
	Name:  "PullbackDef",
	Key:   "prop_3d8ce77eeb1e9547",
	Const: "manifold_form_pullback",
	Type: "manifold_ops(A) → " +
		"manifold_ops(B) → " +
		"num → " +
		"(A → B) → " +
		"(prod(set(B), B → num → real) → (num → real) → (num → num → real) → real) → " +
		"prod(set(A), A → num → real) → " +
		"(num → real) → " +
		"(num → num → real) → " +
		"real",
	Reading: "The target chart depends on the coordinate point y, not just on the source " +
		"chart. Inside the Jacobian at y that chosen chart is held fixed as the coordinate-map " +
		"argument; it is not differentiated as a function of y. PullbackCoordinate replaces " +
		"the choice by any fixed target chart on an appropriate open source region.",
	Equations: []string{
		"∀M:manifold_ops(A). " +
			"∀N:manifold_ops(B). " +
			"∀k:num. " +
			"∀f:(A → B). " +
			"∀ω:(prod(set(B), B → num → real) → (num → real) → (num → num → real) → real). " +
			"∀c:prod(set(A), A → num → real). " +
			"∀y:(num → real). " +
			"∀P:(num → num → real). " +
			"    manifold_form_pullback(M, N, k, f, ω, c, y, P) = " +
			"    COND(compatible_chart(M, c) ∧ y ∈ «chart image»(c), " +
			"        vec_form_pullback⟨M.dim, N.dim⟩(«chart image»(c), " +
			"            k, " +
			"            «coordinate map»(c, «target chart», f), " +
			"            ω(«target chart»), " +
			"            y, " +
			"            P), " +
			"        &0)",
	},
})}
