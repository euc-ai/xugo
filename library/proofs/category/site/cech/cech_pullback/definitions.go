// definitions.go — a Čech cochain on the image of a family under a functor,
// pulled back to a cochain on the family.

package cech_pullback

import (
	_ "github.com/euc-ai/xugo/library/proofs/algebra/module/chain_complex"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/module/function_module"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	_ "github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	_ "github.com/euc-ai/xugo/library/proofs/category/category"
	_ "github.com/euc-ai/xugo/library/proofs/category/site/site"
	_ "github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	_ "github.com/euc-ai/xugo/library/proofs/sets/functions"
	_ "github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	_ "github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	_ "github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// SiteCechPullbackDef — A Čech cochain of the image of a family under a functor pulled back to the family.
var SiteCechPullbackDef = siteCechPullbackDefThm{family.Define(registry.DefEntry{
	Name:  "SiteCechPullbackDef",
	Key:   "prop_f28c7fbaba45fcbd",
	Const: "site_cech_pullback",
	Type: "category_ops(A, M) → " +
		"functor_ops(A, M, B, N) → " +
		"(B → module_ops(R, D)) → " +
		"set(M) → " +
		"(prod(num, num → prod(N, N)) → D) → " +
		"prod(num, num → prod(M, M)) → " +
		"D",
	Equations: []string{
		"∀C:category_ops(A, M). " +
			"∀Θ:functor_ops(A, M, B, N). " +
			"∀G:(B → module_ops(R, D)). " +
			"∀S:set(M). " +
			"∀α:(prod(num, num → prod(N, N)) → D). " +
			"∀t:prod(num, num → prod(M, M)). " +
			"    site_cech_pullback(C, Θ, G, S, α, t) = " +
			"    COND(t ∈ overlap_tuples(C, S, fst(t)), " +
			"        α(overlap_image(Θ, t)), " +
			"        G(Θ.obj(overlap_source(C, t))).zero)",
	},
	Reading: "Read for Θ a functor from C to a second category, S a family of morphisms " +
		"of C, G a presheaf of modules on the second category and α a cochain of G on the " +
		"image family image(Θ.map, S), it is a cochain on S of the presheaf U ↦ G(Θ.obj(U)): " +
		"the image of a tuple of S lives over the image of the tuple's object, so the value " +
		"of α there is a section over it and no restriction enters. Off the tuples the value " +
		"is the zero over that image, as a cochain's is, so one map serves every degree.",
})}
