// definitions.go — fibre decompositions of the tuples of a family along a
// covariant functor to sets, and the presheaf of functions on its sets.

package pointed_presheaf

import (
	_ "github.com/euc-ai/xugo/library/proofs/algebra/module/chain_complex"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/module/function_module"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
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

// OverlapFibreDecompositionDef — A decomposition that a covariant functor to sets carries to the fibre product of its sets over the members.
var OverlapFibreDecompositionDef = overlapFibreDecompositionDefThm{family.Define(registry.DefEntry{
	Name:  "OverlapFibreDecompositionDef",
	Key:   "prop_959dcb637dae0e60",
	Const: "overlap_fibre_decomposition",
	Type: "category_ops(A, M) → " +
		"(A → set(Z)) → " +
		"(M → Z → Z) → " +
		"set(M) → " +
		"num → " +
		"set(prod(num, num → prod(M, M))) → " +
		"bool",
	Equations: []string{
		"∀C:category_ops(A, M). " +
			"∀P:(A → set(Z)). " +
			"∀a:(M → Z → Z). " +
			"∀S:set(M). " +
			"∀p:num. " +
			"∀N:set(prod(num, num → prod(M, M))). " +
			"    overlap_fibre_decomposition(C, P, a, S, p, N) ⇔ " +
			"    overlap_decomposition(C, S, p, N) ∧ " +
			"    (∀y:(num → prod(M, Z)). " +
			"        (∀j:num. " +
			"            j ≤ p ⇒ " +
			"            fst(y(j)) ∈ S ∧ " +
			"            snd(y(j)) ∈ P(C.source(fst(y(j)))) ∧ " +
			"            a(fst(y(j)), snd(y(j))) = a(fst(y(0)), snd(y(0)))) ⇒ " +
			"        (∃c:prod(num, num → prod(M, M)). ∃z:Z. " +
			"            c ∈ N ∧ " +
			"            z ∈ P(overlap_source(C, c)) ∧ " +
			"            (∀j:num. j ≤ p ⇒ fst(snd(c, j)) = fst(y(j)) ∧ a(snd(snd(c, j)), z) = snd(y(j))) ∧ " +
			"            (∀c':prod(num, num → prod(M, M)). ∀z':Z. " +
			"                c' ∈ N ∧ " +
			"                z' ∈ P(overlap_source(C, c')) ∧ " +
			"                (∀j:num. " +
			"                    j ≤ p ⇒ fst(snd(c', j)) = fst(y(j)) ∧ a(snd(snd(c', j)), z') = snd(y(j))) ⇒ " +
			"                c' = c ∧ z' = z)))",
	},
	Reading: "P gives each object a set and a pushes it forward. For p+1 members of S " +
		"and an element of P over the source of each, all with one image over the target, " +
		"exactly one component with those members carries exactly one element of P mapping to " +
		"the given ones. The lifts of a point of the site satisfy it for every decomposition; " +
		"so do the closed points of an étale site of curves, which are no point of the site.",
})}

// CopresheafPullbackDef — Restriction of functions on the sets of a covariant functor: composition with the push-forward.
var CopresheafPullbackDef = copresheafPullbackDefThm{family.Define(registry.DefEntry{
	Name:  "CopresheafPullbackDef",
	Key:   "prop_a97bd6ec53131805",
	Const: "copresheaf_pullback",
	Type: "category_ops(A, M) → " +
		"(A → set(Z)) → " +
		"(M → Z → Z) → " +
		"(Z → module_ops(B, D)) → " +
		"M → " +
		"(Z → D) → " +
		"Z → " +
		"D",
	Equations: []string{
		"∀C:category_ops(A, M). " +
			"∀P:(A → set(Z)). " +
			"∀a:(M → Z → Z). " +
			"∀N:(Z → module_ops(B, D)). " +
			"∀f:M. " +
			"∀s:(Z → D). " +
			"∀x:Z. " +
			"    copresheaf_pullback(C, P, a, N, f, s, x) = COND(x ∈ P(C.source(f)), s(a(f, x)), N(x).zero)",
	},
	Reading: "The functions on P(U) with value at x in the module N(x) are the " +
		"sections over U; along f a function on the target's set is composed with the " +
		"push-forward and normalized to the coordinate zero off the source's set. It " +
		"is a restriction of modules when N is constant along the push-forward.",
})}
