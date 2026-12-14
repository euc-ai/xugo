// Horizontal insertion followed by top-form integration defines integration over the second factor.

package form_integral

import (
	"github.com/euc-ai/xugo/library/registry"
)

var fiberSliceDef = fiberSliceDefThm{family.Define(registry.DefEntry{
	Name:  "fiberSliceDef",
	Key:   "prop_29f79a94887e6791",
	Const: "manifold_fiber_slice",
	Type: "manifold_ops(A) → " +
		"manifold_ops(B) → " +
		"num → " +
		"(prod(set(prod(A, B)), prod(A, B) → num → real) → (num → real) → (num → num → real) → real) → " +
		"prod(set(A), A → num → real) → " +
		"(num → real) → " +
		"(num → num → real) → " +
		"prod(set(B), B → num → real) → " +
		"(num → real) → " +
		"(num → num → real) → " +
		"real",
	Reading: "Fix k horizontal vectors in a base chart and insert N.dim vertical " +
		"vectors after them. The result is a top-degree form on the fiber, with zero values " +
		"on incompatible fiber charts or outside their coordinate images. Invalid base chart " +
		"data also give the whole zero fiber form. The output degree k is an ordinary argument.",
	Equations: []string{
		"∀M:manifold_ops(A). " +
			"∀N:manifold_ops(B). " +
			"∀k:num. " +
			"∀ω:(prod(set(prod(A, B)), prod(A, B) → num → real) → (num → real) → (num → num → real) → real). " +
			"∀c:prod(set(A), A → num → real). " +
			"∀y:(num → real). " +
			"∀P:(num → num → real). " +
			"∀d:prod(set(B), B → num → real). " +
			"∀z:(num → real). " +
			"∀Q:(num → num → real). " +
			"    manifold_fiber_slice(M, N, k, ω, c, y, P)(d, z, Q) = " +
			"    COND(compatible_chart(M, c) ∧ " +
			"        y ∈ «chart image»(c) ∧ " +
			"        compatible_chart(N, d) ∧ " +
			"        z ∈ image(snd(d), fst(d)), " +
			"        ω(«product chart»(M, N, c, d), " +
			"            «product coordinates»(M, N, y, z), " +
			"            «fiber frame»(M, N, k, P, Q)), " +
			"        &0)",
	},
})}

var FiberIntegralDef = fiberIntegralDefThm{family.Define(registry.DefEntry{
	Name:  "FiberIntegralDef",
	Key:   "prop_ef63d4e7a719b551",
	Const: "manifold_fiber_integral",
	Type: "manifold_ops(A) → " +
		"manifold_ops(B) → " +
		"num → " +
		"(prod(set(prod(A, B)), prod(A, B) → num → real) → (num → real) → (num → num → real) → real) → " +
		"prod(set(A), A → num → real) → " +
		"(num → real) → " +
		"(num → num → real) → " +
		"real",
	Deps: []registry.EntryLike{fiberSliceDef, IntegralDef},
	Reading: "The operator integrates the vertical top form obtained after k horizontal " +
		"insertions. Its laws require a compact oriented fiber and a smooth product form; the base " +
		"need not be compact or oriented, and total product support need not be compact. Horizontal " +
		"slots precede vertical slots, fixing the sign convention for differentiation and projection.",
	Equations: []string{
		"∀M:manifold_ops(A). " +
			"∀N:manifold_ops(B). " +
			"∀k:num. " +
			"∀ω:(prod(set(prod(A, B)), prod(A, B) → num → real) → (num → real) → (num → num → real) → real). " +
			"∀c:prod(set(A), A → num → real). " +
			"∀y:(num → real). " +
			"∀P:(num → num → real). " +
			"    manifold_fiber_integral(M, N, k, ω)(c, y, P) = " +
			"    COND(compatible_chart(M, c) ∧ y ∈ «chart image»(c), " +
			"        manifold_form_integral(N, manifold_fiber_slice(M, N, k, ω, c, y, P)), " +
			"        &0)",
	},
})}
