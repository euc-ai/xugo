package chern_thom

import (
	"github.com/euc-ai/xugo/library/registry"
)

var DualDef = dualDefThm{family.Define(registry.DefEntry{
	Name:  "DualDef",
	Key:   "prop_50ce3e3a41ea5687",
	Const: "projection_dual",
	Type:  "projection_bundle_ops(A) → projection_bundle_ops(A)",
	Equations: []string{
		"∀E:projection_bundle_ops(A). " +
			"    projection_dual(E) = " +
			"    mk_projection_bundle(E.size, λx:A. λi:num. λj:num. complex_conj(E.projection(x, i, j)))",
	},
})}

var InverseToddDef = inverseToddDefThm{family.Define(registry.DefEntry{
	Name:  "InverseToddDef",
	Key:   "prop_14282a89a5d0417d",
	Const: "inverse_todd_class",
	Type: "manifold_ops(A) → " +
		"projection_bundle_ops(A) → " +
		"num → " +
		"set(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real)",
	Equations: []string{
		"∀M:manifold_ops(A). ∀E:projection_bundle_ops(A). " +
			"    inverse_todd_class(M, E) = " +
			"    εb:(num → set(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real)). " +
			"        (∀k:num. b(k) ∈ de_rham_cohomology_module(M, 2 * k).carrier) ∧ " +
			"        (∀k:num. " +
			"            module_sum(de_rham_cohomology_module(M, 2 * k).add, " +
			"                de_rham_cohomology_module(M, 2 * k).zero, " +
			"                {j:num | j ≤ k}, " +
			"                λj:num. de_rham_wedge(M, 2 * j, 2 * (k - j), todd_class(M, E, j), b(k - j))) = " +
			"            COND(k = 0, " +
			"                de_rham_class(M, 0, manifold_form_unit(M)), " +
			"                de_rham_cohomology_module(M, 2 * k).zero))",
	},
})}

var correctedCharacterDef = correctedCharacterDefThm{family.Define(registry.DefEntry{
	Name:  "correctedCharacterDef",
	Key:   "prop_68101d0eb5a30073",
	Deps:  []registry.EntryLike{DualDef, InverseToddDef},
	Const: "thom_corrected_character",
	Type: "manifold_ops(A) → " +
		"projection_bundle_ops(A) → " +
		"set(relative_triple(A)) → " +
		"num → " +
		"set(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real)",
	Equations: []string{
		"∀M:manifold_ops(A). ∀E:projection_bundle_ops(A). ∀a:set(relative_triple(A)). ∀k:num. " +
			"    thom_corrected_character(M, E, a, k) = " +
			"    module_sum(compact_de_rham_module(M, 2 * k).add, " +
			"        compact_de_rham_module(M, 2 * k).zero, " +
			"        {j:num | j ≤ k}, " +
			"        λj:num. " +
			"            compact_de_rham_product(M, " +
			"                2 * j, " +
			"                2 * (k - j), " +
			"                compact_chern_character(M, a, j), " +
			"                inverse_todd_class(M, projection_dual(E), k - j)))",
	},
})}
