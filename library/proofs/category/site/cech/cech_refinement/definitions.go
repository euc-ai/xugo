// definitions.go — a tuple read through a refinement of one family of
// morphisms by another, and the map of Čech cochains the refinement
// induces.

package cech_refinement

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

// OverlapRefineDef — A tuple of the refining family read as a tuple of the refined one.
var OverlapRefineDef = overlapRefineDefThm{family.Define(registry.DefEntry{
	Name:  "OverlapRefineDef",
	Key:   "prop_f7babe353ffa5fe4",
	Const: "overlap_refine",
	Type: "category_ops(A, M) → " +
		"(M → prod(M, M)) → " +
		"prod(num, num → prod(M, M)) → " +
		"prod(num, num → prod(M, M))",
	Equations: []string{
		"∀C:category_ops(A, M). ∀ρ:(M → prod(M, M)). ∀t:prod(num, num → prod(M, M)). " +
			"    overlap_refine(C, ρ, t) = " +
			"    (fst(t), " +
			"        λj:num. " +
			"            COND(j ≤ fst(t), " +
			"                (fst(ρ(fst(snd(t, j)))), C.compose(snd(ρ(fst(snd(t, j)))), snd(snd(t, j)))), " +
			"                junk))",
	},
	Reading: "The entry (h, g) becomes (f, k ∘ g) for ρ(h) " +
		"= (f, k); the object the tuple lives over does not change.",
})}

// SiteCechRefinementDef — The map of Čech cochains a refinement induces.
var SiteCechRefinementDef = siteCechRefinementDefThm{family.Define(registry.DefEntry{
	Name:  "SiteCechRefinementDef",
	Key:   "prop_21d225e718610b90",
	Const: "site_cech_refinement",
	Type: "category_ops(A, M) → " +
		"(A → module_ops(B, D)) → " +
		"set(M) → " +
		"(M → prod(M, M)) → " +
		"(prod(num, num → prod(M, M)) → D) → " +
		"prod(num, num → prod(M, M)) → " +
		"D",
	Equations: []string{
		"∀C:category_ops(A, M). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀S':set(M). " +
			"∀ρ:(M → prod(M, M)). " +
			"∀α:(prod(num, num → prod(M, M)) → D). " +
			"∀t:prod(num, num → prod(M, M)). " +
			"    site_cech_refinement(C, F, S', ρ, α, t) = " +
			"    COND(t ∈ overlap_tuples(C, S', fst(t)), " +
			"        α(overlap_refine(C, ρ, t)), " +
			"        F(overlap_source(C, t)).zero)",
	},
	Deps: []registry.EntryLike{OverlapRefineDef},
	Reading: "From the cochains on the refined family to those on the refining family S', one " +
		"map for every degree. No restriction enters: the refined tuple lives over the same object.",
})}
