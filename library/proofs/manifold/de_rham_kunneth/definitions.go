// A finite homogeneous basis indexes the degreewise Künneth comparison.

package de_rham_kunneth

import (
	_ "github.com/euc-ai/xugo/library/proofs/algebra/module/function_module"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/module/linear_independence"
	_ "github.com/euc-ai/xugo/library/proofs/manifold/de_rham_product"
	"github.com/euc-ai/xugo/library/registry"
)

var HomogeneousBasisDef = homogeneousBasisDefThm{family.Define(registry.DefEntry{
	Name:  "HomogeneousBasisDef",
	Key:   "prop_597ba95c94ef3301",
	Const: "de_rham_homogeneous_basis",
	Type: "manifold_ops(A) → " +
		"set(prod(num, set(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real))) → " +
		"bool",
	Reading: "Each element is a pair of a degree and a class of whole " +
		"forms. The degree fibres are bases, and their union E is finite; " +
		"tagging prevents classes in different degrees from being identified.",
	Deps: []registry.EntryLike{},
	Equations: []string{
		"∀M:manifold_ops(A). " +
			"∀E:set(prod(num, " +
			"            set(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real))). " +
			"    de_rham_homogeneous_basis(M, E) ⇔ " +
			"    smooth_manifold_on(M) ∧ " +
			"    finite(E) ∧ " +
			"    (∀e:prod(num, " +
			"            set(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real)). " +
			"        e ∈ E ⇒ snd(e) ∈ de_rham_cohomology_module(M, fst(e)).carrier) ∧ " +
			"    (∀q:num. " +
			"        module_basis(real_ring, " +
			"            de_rham_cohomology_module(M, q), " +
			"            {s:set(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real) | " +
			"                (q, s) ∈ E}))",
	},
})}

var KunnethCoefficientModuleDef = kunnethCoefficientModuleDefThm{family.Define(registry.DefEntry{
	Name:  "KunnethCoefficientModuleDef",
	Key:   "prop_4b10d9fa030ddb77",
	Const: "de_rham_kunneth_module",
	Type: "manifold_ops(A) → " +
		"num → " +
		"set(prod(num, set(prod(set(B), B → num → real) → (num → real) → (num → num → real) → real))) → " +
		"module_ops(real, " +
		"    prod(num, set(prod(set(B), B → num → real) → (num → real) → (num → num → real) → real)) → " +
		"    set(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real))",
	Reading: "The same index set E is used in every total degree. A label of degree d>k " +
		"has the singleton zero module cut out of H^0, so natural subtraction never substitutes " +
		"H^0 for a negative-degree summand. Finite E makes this product the finite direct sum.",
	Deps: []registry.EntryLike{},
	Equations: []string{
		"∀M:manifold_ops(A). " +
			"∀k:num. " +
			"∀E:set(prod(num, " +
			"            set(prod(set(B), B → num → real) → (num → real) → (num → num → real) → real))). " +
			"    de_rham_kunneth_module(M, k, E) = " +
			"    indexed_product_module(E, " +
			"        (λe:prod(num, " +
			"                set(prod(set(B), B → num → real) → (num → real) → (num → num → real) → real)). " +
			"            COND(fst(e) ≤ k, " +
			"                de_rham_cohomology_module(M, k - fst(e)), " +
			"                restrict_module(de_rham_cohomology_module(M, 0), " +
			"                    {de_rham_cohomology_module(M, 0).zero}))))",
	},
})}

var KunnethMapDef = kunnethMapDefThm{family.Define(registry.DefEntry{
	Name:  "KunnethMapDef",
	Key:   "prop_2148bb715d9e2ce9",
	Const: "de_rham_kunneth_map",
	Type: "manifold_ops(A) → " +
		"manifold_ops(B) → " +
		"num → " +
		"set(prod(num, set(prod(set(B), B → num → real) → (num → real) → (num → num → real) → real))) → " +
		"(prod(num, set(prod(set(B), B → num → real) → (num → real) → (num → num → real) → real)) → " +
		"    set(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real)) → " +
		"set(prod(set(prod(A, B)), prod(A, B) → num → real) → (num → real) → (num → num → real) → real)",
	Reading: "The comparison sends coefficients to the finite sum of their " +
		"external products with the tagged classes. Its laws require finite E and " +
		"valid classes. Labels above the total degree contribute the target zero.",
	Deps: []registry.EntryLike{KunnethCoefficientModuleDef},
	Equations: []string{
		"∀M:manifold_ops(A). " +
			"∀N:manifold_ops(B). " +
			"∀k:num. " +
			"∀E:set(prod(num, " +
			"            set(prod(set(B), B → num → real) → (num → real) → (num → num → real) → real))). " +
			"∀a:(prod(num, set(prod(set(B), B → num → real) → (num → real) → (num → num → real) → real)) → " +
			"        set(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real)). " +
			"    de_rham_kunneth_map(M, N, k, E)(a) = " +
			"    module_sum(de_rham_cohomology_module(product_manifold(M, N), k).add, " +
			"        de_rham_cohomology_module(product_manifold(M, N), k).zero, " +
			"        E, " +
			"        (λe:prod(num, " +
			"                set(prod(set(B), B → num → real) → (num → real) → (num → num → real) → real)). " +
			"            COND(fst(e) ≤ k, " +
			"                de_rham_external_product(M, N, k - fst(e), fst(e), a(e), snd(e)), " +
			"                de_rham_cohomology_module(product_manifold(M, N), k).zero)))",
	},
})}
