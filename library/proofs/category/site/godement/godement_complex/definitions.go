// definitions.go — the differential of the Godement resolution on classes
// of trees, and the complex of sections over an object.

package godement_complex

import (
	. "github.com/euc-ai/xugo/library/authoring"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/module/chain_complex"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/module/function_module"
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

// GodementDifferentialDef — The differential of the resolution on classes of
// trees: the alternating sum of the classes of the cofaces.
var GodementDifferentialDef = godementDifferentialDefThm{family.Define(registry.DefEntry{
	Name:  "GodementDifferentialDef",
	Key:   "prop_36a1bdc570d5b86b",
	Const: "godement_differential",
	Type: "ring_ops(B) → " +
		"category_ops(A, M) → " +
		"set(I) → " +
		"(I → A → set(Z)) → " +
		"(I → M → Z → Z) → " +
		"(A → module_ops(B, D)) → " +
		"(M → D → D) → " +
		"num → " +
		"A → " +
		"set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))) → " +
		"set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))",
	Abbrev: Abbrev{
		{Name: "next", Text: "godement_module(R, C, X, P, a, F, res, n + 1, U)"},
	},
	Equations: []string{
		"∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀X:set(I). " +
			"∀P:(I → A → set(Z)). " +
			"∀a:(I → M → Z → Z). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀n:num. " +
			"∀U:A. " +
			"∀γ:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). " +
			"    godement_differential(R, C, X, P, a, F, res, n, U, γ) = " +
			"    ⋃{ " +
			"        module_sum(«next».add, «next».zero, 0 .. n + 1, λj:num. «next».smul(alternating_sign(R.one, R.neg, j), godement_class(R, C, X, P, a, F, res, n + 1, U, godement_coface(U, j, τ)))):set( " +
			"            prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))) | " +
			"        τ:prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)) | " +
			"        τ ∈ γ}",
	},
	Reading: "From the classes of degree n to those of degree n + 1 over the " +
		"same object. The sum has n + 2 terms, one for each level at which a new " +
		"level can be inserted, and is taken in the module of degree n + 1; it is " +
		"computed from each representative, and for a class the results are one class.",
})}

// GodementComplexDef — The complex of sections over an object of the Godement
// resolution, every degree on one host type.
var GodementComplexDef = godementComplexDefThm{family.Define(registry.DefEntry{
	Name:  "GodementComplexDef",
	Key:   "prop_6c1b6a41f3ac4d15",
	Const: "godement_complex",
	Type: "ring_ops(B) → " +
		"category_ops(A, M) → " +
		"set(I) → " +
		"(I → A → set(Z)) → " +
		"(I → M → Z → Z) → " +
		"(A → module_ops(B, D)) → " +
		"(M → D → D) → " +
		"A → " +
		"complex_ops(B, num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))))",
	Abbrev: Abbrev{
		{Name: "level", Text: "λm:num. godement_module(R, C, X, P, a, F, res, m, U)"},
	},
	Equations: []string{
		"∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀X:set(I). " +
			"∀P:(I → A → set(Z)). " +
			"∀a:(I → M → Z → Z). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀U:A. " +
			"    godement_complex(R, C, X, P, a, F, res, U) = " +
			"    supported_complex(«level», λn:num. godement_differential(R, C, X, P, a, F, res, n, U))",
	},
	Deps: []registry.EntryLike{GodementDifferentialDef},
	Reading: "A point of the host type is a family of classes, one for each degree. The " +
		"operations are those of the modules of classes, degree by degree; the cochains of degree n " +
		"are the families whose class of degree n is any and whose other classes are the zeros, so the " +
		"zero family is the zero of every degree. The term of degree n is the sections over U of the " +
		"(n+1)-fold iterate of the functor of families of germs. For a sheaf on a site with " +
		"conservative points, the augmentation identifies sections over U with the degree-zero cocycles.",
})}
