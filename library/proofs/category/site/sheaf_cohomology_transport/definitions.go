// definitions.go — the map of the complexes of sections of two Godement
// resolutions that an isomorphism of sites with points and sheaves
// induces.

package sheaf_cohomology_transport

import (
	_ "github.com/euc-ai/xugo/library/proofs/algebra/module/chain_complex"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	_ "github.com/euc-ai/xugo/library/proofs/cartesian/carrier"
	_ "github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	_ "github.com/euc-ai/xugo/library/proofs/category/category"
	_ "github.com/euc-ai/xugo/library/proofs/category/site/site"
	_ "github.com/euc-ai/xugo/library/proofs/sets/functions"
	_ "github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// GodementComplexTransportDef — The map of the complexes of sections of two
// Godement resolutions that an isomorphism of sites with points and sheaves
// induces.
var GodementComplexTransportDef = godementComplexTransportDefThm{family.Define(registry.DefEntry{
	Name:  "GodementComplexTransportDef",
	Key:   "prop_ec6522ca88c24f79",
	Const: "godement_complex_transport",
	Type: "ring_ops(B) → " +
		"category_ops(A, M) → " +
		"set(I) → " +
		"(I → A → set(Z)) → " +
		"(I → M → Z → Z) → " +
		"(A → module_ops(B, E)) → " +
		"(M → E → E) → " +
		"set(I) → " +
		"(I → A → set(Z)) → " +
		"functor_ops(A, M, A, M) → " +
		"(A → D → E) → " +
		"(I → I) → " +
		"(I → A → Z → Z) → " +
		"A → " +
		"(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))) → " +
		"num → " +
		"set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, E)))",
	Equations: []string{
		"∀R:ring_ops(B). " +
			"∀C':category_ops(A, M). " +
			"∀X':set(I). " +
			"∀P':(I → A → set(Z)). " +
			"∀a':(I → M → Z → Z). " +
			"∀F':(A → module_ops(B, E)). " +
			"∀res':(M → E → E). " +
			"∀X:set(I). " +
			"∀P:(I → A → set(Z)). " +
			"∀Θ:functor_ops(A, M, A, M). " +
			"∀θ:(A → D → E). " +
			"∀β:(I → I). " +
			"∀μ:(I → A → Z → Z). " +
			"∀U:A. " +
			"∀γ:(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). " +
			"∀m:num. " +
			"    godement_complex_transport(R, C', X', P', a', F', res', X, P, Θ, θ, β, μ, U, γ, m) = " +
			"    ⋃{godement_class(R, C', X', P', a', F', res', m, Θ.obj(U), τ'):set( " +
			"            prod(num, num → prod(I, Z)) → prod(A, prod(Z, E))) | " +
			"        τ:prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)), " +
			"        τ':prod(num, num → prod(I, Z)) → prod(A, prod(Z, E)) | " +
			"        τ ∈ γ(m) ∧ " +
			"        (∀c:prod(num, num → prod(I, Z)). ∀L:num. " +
			"            0 < L ∧ " +
			"            L ≤ m + 1 ∧ " +
			"            c ∈ godement_paths(X, P, U, λe:prod(num, num → prod(I, Z)). fst(τ(e)), L) ⇒ " +
			"            τ'(«pathImage»(β, μ, U, λe:prod(num, num → prod(I, Z)). fst(τ(e)), c)) = " +
			"            «nodeImage»(Θ, μ, θ, τ, c))}",
	},
	Reading: "A tree τ over U goes to the trees τ' over the image of U that take, at the image " +
		"of each path of τ, the image of the node of τ: the image of the object, of the lift and of " +
		"the section. An entry of a path is a lift to the object the tree chose at the prefix before " +
		"it, U for the first, and goes to its image by the component of μ at that object; the lift of " +
		"a node, a lift to the node's object, by the component there. The images of the paths of τ " +
		"are all the paths of τ', and are distinct, so such trees exist and represent one class. The " +
		"definition reads the target's site, points and sheaf, and of the source only its points, to " +
		"know the paths. The map it induces on cohomology is cochain_complex's cohomology_map of it.",
})}
