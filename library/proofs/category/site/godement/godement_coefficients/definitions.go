// definitions.go — the map of the complexes of sections of two Godement
// resolutions that a map of presheaves induces.

package godement_coefficients

import (
	_ "github.com/euc-ai/xugo/library/proofs/algebra/module/chain_complex"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/module/function_module"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	_ "github.com/euc-ai/xugo/library/proofs/cartesian/carrier"
	_ "github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	_ "github.com/euc-ai/xugo/library/proofs/category/category"
	_ "github.com/euc-ai/xugo/library/proofs/category/site/site"
	_ "github.com/euc-ai/xugo/library/proofs/sets/functions"
	_ "github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// GodementComplexMapDef — The map of the complexes of sections of two Godement
// resolutions that a map of presheaves induces.
var GodementComplexMapDef = godementComplexMapDefThm{family.Define(registry.DefEntry{
	Name:  "GodementComplexMapDef",
	Key:   "prop_74c2e69981b74578",
	Const: "godement_complex_map",
	Type: "ring_ops(B) → " +
		"category_ops(A, M) → " +
		"set(I) → " +
		"(I → A → set(Z)) → " +
		"(I → M → Z → Z) → " +
		"(A → module_ops(B, E)) → " +
		"(M → E → E) → " +
		"A → " +
		"(A → D → E) → " +
		"(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))) → " +
		"num → " +
		"set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, E)))",
	Equations: []string{
		"∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀X:set(I). " +
			"∀P:(I → A → set(Z)). " +
			"∀a:(I → M → Z → Z). " +
			"∀G:(A → module_ops(B, E)). " +
			"∀res':(M → E → E). " +
			"∀U:A. " +
			"∀φ:(A → D → E). " +
			"∀γ:(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). " +
			"∀m:num. " +
			"    godement_complex_map(R, C, X, P, a, G, res', U, φ, γ, m) = " +
			"    ⋃{ " +
			"        godement_class(R, C, X, P, a, G, res', m, U, λc:prod(num, num → prod(I, Z)). (fst(τ(c)), fst(snd(τ(c))), φ(fst(τ(c)), snd(snd(τ(c)))))):set( " +
			"            prod(num, num → prod(I, Z)) → prod(A, prod(Z, E))) | " +
			"        τ:prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)) | " +
			"        τ ∈ γ(m)}",
	},
	Reading: "One map serves every degree: in each degree the class, in the target " +
		"presheaf G, of the tree whose sections are the images of the sections of a " +
		"representative, over the same neighbourhoods. It carries the zero family to the zero " +
		"family. The map it induces on cohomology is cochain_complex's cohomology_map of it.",
})}
