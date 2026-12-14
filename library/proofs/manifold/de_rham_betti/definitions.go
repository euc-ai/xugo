// Betti numbers and their signed finite sum use the existing cohomology dimensions.

package de_rham_betti

import (
	_ "github.com/euc-ai/xugo/library/proofs/algebra/module/module_dimension"
	_ "github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	_ "github.com/euc-ai/xugo/library/proofs/real/real_pow"
	"github.com/euc-ai/xugo/library/registry"
)

var BettiDef = bettiDefThm{family.Define(registry.DefEntry{
	Name:  "BettiDef",
	Key:   "prop_480060eebe2894ec",
	Const: "de_rham_betti",
	Type:  "manifold_ops(A) → num → num",
	Deps:  []registry.EntryLike{},
	Reading: "This natural number is the dimension of degree-k cohomology when " +
		"that module has a finite basis. On a module with no finite basis, module_dim is " +
		"one fixed unknown number, the same for every such module; an equation of Betti " +
		"numbers says something about dimension only beside a finiteness hypothesis.",
	Equations: []string{
		"∀M:manifold_ops(A). ∀k:num. " +
			"    de_rham_betti(M, k) = module_dim(real_ring, de_rham_cohomology_module(M, k))",
	},
})}

var EulerDef = eulerDefThm{family.Define(registry.DefEntry{
	Name:  "EulerDef",
	Key:   "prop_4c3d509e88fa55fb",
	Const: "de_rham_euler",
	Type:  "manifold_ops(A) → real",
	Deps:  []registry.EntryLike{BettiDef},
	Reading: "The sum includes degree zero and degree M.dim. Its real value is integer-valued " +
		"and can be compared directly with form integrals. Its interpretation as the ordinary de " +
		"Rham Euler characteristic requires finite-dimensional cohomology in every degree, supplied " +
		"by compactness for compact manifolds. It is not a compact-support Euler characteristic.",
	Equations: []string{
		"∀M:manifold_ops(A). " +
			"    de_rham_euler(M) = real_sum({q:num | q ≤ M.dim}, λq:num. (-&1) ^ q * &de_rham_betti(M, q))",
	},
})}
