// The de Rham cochain complex and its coset-valued cohomology reuse the general complex machinery.

package de_rham

import (
	"github.com/euc-ai/xugo/library/registry"
)

var ComplexDef = complexDefThm{family.Define(registry.DefEntry{
	Name:  "ComplexDef",
	Key:   "prop_867d71d397c50e24",
	Const: "de_rham_complex",
	Type: "manifold_ops(A) → " +
		"complex_ops(real, prod(set(A), A → num → real) → (num → real) → (num → num → real) → real)",
	Reading: "All degrees share the normalized manifold-form host type and pointwise " +
		"real operations. The degree-k carrier consists of k-forms and d(k) is their exterior " +
		"derivative. This is a nonnegative cochain complex, so degree-zero coboundaries come " +
		"from the generic zero submodule, not from a truncated negative degree.",
	Equations: []string{
		"∀M:manifold_ops(A). " +
			"    de_rham_complex(M) = " +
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
			"                manifold_form_on(M, k, ω)}, " +
			"        λk:num. manifold_exterior_derivative(M, k))",
	},
})}

var CohomologyModuleDef = cohomologyModuleDefThm{family.Define(registry.DefEntry{
	Name:  "CohomologyModuleDef",
	Key:   "prop_bb543e0071f9540f",
	Const: "de_rham_cohomology_module",
	Type: "manifold_ops(A) → " +
		"num → " +
		"module_ops(real, set(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real))",
	Deps: []registry.EntryLike{ComplexDef},
	Reading: "Cohomology is the existing quotient module of cocycles by " +
		"coboundaries. Its elements are sets of whole normalized forms, represented by " +
		"cosets; total functions on other sets are not automatically maps on cohomology.",
	Equations: []string{
		"∀M:manifold_ops(A). ∀k:num. " +
			"    de_rham_cohomology_module(M, k) = cohomology_module(de_rham_complex(M), k)",
	},
})}

var ClassDef = classDefThm{family.Define(registry.DefEntry{
	Name:  "ClassDef",
	Key:   "prop_3371d3f3453c72e",
	Const: "de_rham_class",
	Type: "manifold_ops(A) → " +
		"num → " +
		"(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real) → " +
		"set(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real)",
	Deps: []registry.EntryLike{ComplexDef},
	Reading: "The coset expression is defined for any host form, but " +
		"it is a cohomology class only when the form lies in the degree " +
		"carrier and is closed. Its zero class is the set of coboundaries.",
	Equations: []string{
		"∀M:manifold_ops(A). " +
			"∀k:num. " +
			"∀ω:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real). " +
			"    de_rham_class(M, k, ω) = " +
			"    left_coset(de_rham_complex(M).add, ω, coboundaries(de_rham_complex(M), k))",
	},
})}
