// A manifold form is a normalized family of Euclidean forms whose
// expressions agree by pullback on every compatible-chart overlap.

package differential_form

import (
	_ "github.com/euc-ai/xugo/library/proofs/algebra/module/function_module"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/registry"
)

// FormOnDef — normalized compatible coordinate expressions of degree k.
var FormOnDef = formOnDefThm{family.Define(registry.DefEntry{
	Name:  "FormOnDef",
	Key:   "prop_69c25a45cd79b8af",
	Const: "manifold_form_on",
	Type: "manifold_ops(A) → " +
		"num → " +
		"(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real) → " +
		"bool",
	Reading: "The ambient dimension M.dim and degree k are separate. Compatible charts " +
		"carry Euclidean forms normalized outside their coordinate images; every incompatible " +
		"chart carries the zero form. Overlap compatibility uses normalized restriction, so " +
		"the equations hold as total functions, including arbitrary matrix tails.",
	Equations: []string{
		"∀M:manifold_ops(A). " +
			"∀k:num. " +
			"∀ω:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real). " +
			"    manifold_form_on(M, k, ω) ⇔ " +
			"    smooth_manifold_on(M) ∧ " +
			"    (∀c:prod(set(A), A → num → real). " +
			"        compatible_chart(M, c) ⇒ vec_form_on⟨M.dim⟩(«chart image»(c), k, ω(c))) ∧ " +
			"    (∀c:prod(set(A), A → num → real). ¬compatible_chart(M, c) ⇒ ω(c) = «zero») ∧ " +
			"    (∀c d:prod(set(A), A → num → real). " +
			"        compatible_chart(M, c) ∧ compatible_chart(M, d) ⇒ " +
			"        normalize_on(«overlap»(c, d), λP:(num → num → real). &0, ω(c)) = " +
			"        vec_form_pullback⟨M.dim, M.dim⟩(«overlap»(c, d), k, «transition»(c, d), ω(d)))",
	},
})}

// FormModuleDef — the degree carrier with pointwise real module operations.
var FormModuleDef = formModuleDefThm{family.Define(registry.DefEntry{
	Name:  "FormModuleDef",
	Key:   "prop_e5a4f7da08166f9",
	Const: "manifold_form_module",
	Type: "manifold_ops(A) → " +
		"num → " +
		"module_ops(real, prod(set(A), A → num → real) → (num → real) → (num → num → real) → real)",
	Deps: []registry.EntryLike{FormOnDef},
	Equations: []string{
		"∀M:manifold_ops(A). ∀k:num. " +
			"    manifold_form_module(M, k) = " +
			"    restrict_module(function_module(function_module( " +
			"                function_module(regular_module(real_ring), 𝕌⟨A:num → num → real⟩), " +
			"                𝕌⟨A:num → real⟩), " +
			"            𝕌⟨A:prod(set(A), A → num → real)⟩), " +
			"        {ω:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real) | " +
			"            manifold_form_on(M, k, ω)})",
	},
})}

// WedgeDef — the Euclidean wedge on each compatible chart, zero elsewhere.
var WedgeDef = wedgeDefThm{family.Define(registry.DefEntry{
	Name:  "WedgeDef",
	Key:   "prop_ca622baf6aea7858",
	Const: "manifold_form_wedge",
	Type: "manifold_ops(A) → " +
		"num → " +
		"num → " +
		"(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real) → " +
		"(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real) → " +
		"prod(set(A), A → num → real) → " +
		"(num → real) → " +
		"(num → num → real) → " +
		"real",
	Equations: []string{
		"∀M:manifold_ops(A). " +
			"∀p q:num. " +
			"∀α β:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real). " +
			"∀c:prod(set(A), A → num → real). " +
			"    manifold_form_wedge(M, p, q, α, β, c) = " +
			"    COND(compatible_chart(M, c), " +
			"        vec_form_wedge⟨M.dim⟩(«chart image»(c), p, q, α(c), β(c)), " +
			"        «zero»)",
	},
})}

// ExteriorDerivativeDef — the coordinate exterior derivative, raising k to k+1.
var ExteriorDerivativeDef = exteriorDerivativeDefThm{family.Define(registry.DefEntry{
	Name:  "ExteriorDerivativeDef",
	Key:   "prop_2f356be30788798d",
	Const: "manifold_exterior_derivative",
	Type: "manifold_ops(A) → " +
		"num → " +
		"(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real) → " +
		"prod(set(A), A → num → real) → " +
		"(num → real) → " +
		"(num → num → real) → " +
		"real",
	Equations: []string{
		"∀M:manifold_ops(A). " +
			"∀k:num. " +
			"∀ω:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real). " +
			"∀c:prod(set(A), A → num → real). " +
			"    manifold_exterior_derivative(M, k, ω, c) = " +
			"    COND(compatible_chart(M, c), " +
			"        vec_exterior_derivative⟨M.dim⟩(«chart image»(c), k, ω(c)), " +
			"        «zero»)",
	},
})}

// UnitDef — the normalized constant-one zero-form in every compatible chart.
var UnitDef = unitDefThm{family.Define(registry.DefEntry{
	Name:  "UnitDef",
	Key:   "prop_4dc200c23888ee13",
	Const: "manifold_form_unit",
	Type: "manifold_ops(A) → " +
		"prod(set(A), A → num → real) → " +
		"(num → real) → " +
		"(num → num → real) → " +
		"real",
	Reading: "The unit is zero on incompatible charts and outside coordinate images. On " +
		"the empty manifold it is the zero family, as required for the trivial form algebra.",
	Equations: []string{
		"∀M:manifold_ops(A). ∀c:prod(set(A), A → num → real). ∀y:(num → real). ∀P:(num → num → real). " +
			"    manifold_form_unit(M, c, y, P) = COND(compatible_chart(M, c) ∧ y ∈ «chart image»(c), &1, &0)",
	},
})}

// RestrictDef — retain exactly the compatible charts lying in the open subset.
var RestrictDef = restrictDefThm{family.Define(registry.DefEntry{
	Name:  "RestrictDef",
	Key:   "prop_611274beb475a3e4",
	Const: "manifold_form_restrict",
	Type: "manifold_ops(A) → " +
		"set(A) → " +
		"(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real) → " +
		"prod(set(A), A → num → real) → " +
		"(num → real) → " +
		"(num → num → real) → " +
		"real",
	Equations: []string{
		"∀M:manifold_ops(A). " +
			"∀U:set(A). " +
			"∀ω:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real). " +
			"    manifold_form_restrict(M, U, ω) = normalize_on(open_submanifold(M, U).atlas, «zero», ω)",
	},
})}
