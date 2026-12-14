// Time contraction in a paired cylinder chart defines the degree-lowering homotopy operator.

package de_rham

import (
	"github.com/euc-ai/xugo/library/registry"
)

var HomotopyDef = homotopyDefThm{family.Define(registry.DefEntry{
	Name:  "HomotopyDef",
	Key:   "prop_7f7c82401eea691c",
	Const: "manifold_form_homotopy",
	Type: "manifold_ops(A) → " +
		"set(num → real) → " +
		"num → " +
		"(prod(set(prod(A, num → real)), prod(A, num → real) → num → real) → " +
		"    (num → real) → " +
		"    (num → num → real) → " +
		"    real) → " +
		"prod(set(A), A → num → real) → " +
		"(num → real) → " +
		"(num → num → real) → " +
		"real",
	Reading: "The argument k is the output degree; input forms have degree k+1 on M " +
		"times the open time set J. Time is the last coordinate and the first inserted " +
		"column, inheriting dK+Kd = j1* - j0* from the Euclidean operator. Degree-zero " +
		"input has a separate formula and the operator is normalized at invalid base charts.",
	Equations: []string{
		"∀M:manifold_ops(A). " +
			"∀J:set(num → real). " +
			"∀k:num. " +
			"∀ω:(prod(set(prod(A, num → real)), prod(A, num → real) → num → real) → " +
			"        (num → real) → " +
			"        (num → num → real) → " +
			"        real). " +
			"∀c:prod(set(A), A → num → real). " +
			"    manifold_form_homotopy(M, J, k, ω)(c) = " +
			"    COND(compatible_chart(M, c), " +
			"        vec_form_homotopy⟨M.dim⟩(«chart image»(c), k, ω(«cylinder chart»(M, J, c))), " +
			"        «zero»)",
	},
})}
