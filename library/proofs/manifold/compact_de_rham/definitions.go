package compact_de_rham

import (
	"github.com/euc-ai/xugo/library/registry"
)

var ComplexDef = complexDefThm{family.Define(registry.DefEntry{
	Name:  "ComplexDef",
	Key:   "prop_3deb6bccbcabf1ea",
	Const: "compact_de_rham_complex",
	Type: "manifold_ops(A) → " +
		"complex_ops(real, prod(set(A), A → num → real) → (num → real) → (num → num → real) → real)",
	Equations: []string{
		"∀M:manifold_ops(A). " +
			"    compact_de_rham_complex(M) = " +
			"    pack_complex(λα:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real). " +
			"        λβ:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real). " +
			"        λc:prod(set(A), A → num → real). " +
			"        λy:(num → real). " +
			"        λP:(num → num → real). " +
			"            α(c, y, P) + β(c, y, P), " +
			"        «zero family», " +
			"        λα:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real). " +
			"        λc:prod(set(A), A → num → real). " +
			"        λy:(num → real). " +
			"        λP:(num → num → real). " +
			"            -α(c, y, P), " +
			"        λa:real. " +
			"        λα:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real). " +
			"        λc:prod(set(A), A → num → real). " +
			"        λy:(num → real). " +
			"        λP:(num → num → real). " +
			"            a * α(c, y, P), " +
			"        λk:num. " +
			"            {ω:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real) | " +
			"                manifold_form_on(M, k, ω) ∧ " +
			"                compact_in(M.topology, manifold_form_support(M, ω))}, " +
			"        λk:num. manifold_exterior_derivative(M, k))",
	},
})}

var ModuleDef = moduleDefThm{family.Define(registry.DefEntry{
	Name:  "ModuleDef",
	Key:   "prop_79ad93a8e65ad162",
	Deps:  []registry.EntryLike{ComplexDef},
	Const: "compact_de_rham_module",
	Type: "manifold_ops(A) → " +
		"num → " +
		"module_ops(real, set(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real))",
	Equations: []string{
		"∀M:manifold_ops(A). ∀k:num. " +
			"    compact_de_rham_module(M, k) = cohomology_module(compact_de_rham_complex(M), k)",
	},
})}

var ClassDef = classDefThm{family.Define(registry.DefEntry{
	Name:  "ClassDef",
	Key:   "prop_13677e6e1c83fc4c",
	Deps:  []registry.EntryLike{ComplexDef},
	Const: "compact_de_rham_class",
	Type: "manifold_ops(A) → " +
		"num → " +
		"(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real) → " +
		"set(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real)",
	Equations: []string{
		"∀M:manifold_ops(A). " +
			"∀k:num. " +
			"∀ω:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real). " +
			"    compact_de_rham_class(M, k, ω) = " +
			"    left_coset(compact_de_rham_complex(M).add, ω, coboundaries(compact_de_rham_complex(M), k))",
	},
})}

var ProductDef = productDefThm{family.Define(registry.DefEntry{
	Name:  "ProductDef",
	Key:   "prop_af833e7de61faa17",
	Deps:  []registry.EntryLike{ClassDef},
	Const: "compact_de_rham_product",
	Type: "manifold_ops(A) → " +
		"num → " +
		"num → " +
		"set(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real) → " +
		"set(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real) → " +
		"set(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real)",
	Equations: []string{
		"∀M:manifold_ops(A). " +
			"∀p q:num. " +
			"∀a b:set(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real). " +
			"    compact_de_rham_product(M, p, q, a, b) = " +
			"    induced_map(λα:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real). " +
			"            induced_map( " +
			"                λβ:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real). " +
			"                    compact_de_rham_class(M, p + q, manifold_form_wedge(M, p, q, α, β)), " +
			"                b), " +
			"        a)",
	},
})}

var PullbackDef = pullbackDefThm{family.Define(registry.DefEntry{
	Name:  "PullbackDef",
	Key:   "prop_a3fabe82b8dcfc75",
	Deps:  []registry.EntryLike{ComplexDef},
	Const: "compact_de_rham_pullback",
	Type: "manifold_ops(A) → " +
		"manifold_ops(B) → " +
		"num → " +
		"(A → B) → " +
		"set(prod(set(B), B → num → real) → (num → real) → (num → num → real) → real) → " +
		"set(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real)",
	Equations: []string{
		"∀M:manifold_ops(A). " +
			"∀N:manifold_ops(B). " +
			"∀k:num. " +
			"∀f:(A → B). " +
			"∀s:set(prod(set(B), B → num → real) → (num → real) → (num → num → real) → real). " +
			"    compact_de_rham_pullback(M, N, k, f, s) = " +
			"    cohomology_map(compact_de_rham_complex(M), λq:num. manifold_form_pullback(M, N, q, f), k, s)",
	},
})}

var ExtensionDef = extensionDefThm{family.Define(registry.DefEntry{
	Name:  "ExtensionDef",
	Key:   "prop_a4c83c09dac89b18",
	Deps:  []registry.EntryLike{ComplexDef},
	Const: "compact_de_rham_extension",
	Type: "manifold_ops(A) → " +
		"set(A) → " +
		"num → " +
		"set(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real) → " +
		"set(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real)",
	Equations: []string{
		"∀M:manifold_ops(A). " +
			"∀U:set(A). " +
			"∀k:num. " +
			"∀s:set(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real). " +
			"    compact_de_rham_extension(M, U, k, s) = " +
			"    cohomology_map(compact_de_rham_complex(M), λq:num. manifold_form_extend_zero(M, U), k, s)",
	},
})}

var IntegralDef = integralDefThm{family.Define(registry.DefEntry{
	Name:  "IntegralDef",
	Key:   "prop_f96f49fc347fc74d",
	Const: "compact_de_rham_integral",
	Type: "manifold_ops(A) → " +
		"set(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real) → " +
		"real",
	Equations: []string{
		"∀M:manifold_ops(A). " +
			"∀s:set(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real). " +
			"    compact_de_rham_integral(M, s) = induced_map(manifold_form_integral(M), s)",
	},
})}
