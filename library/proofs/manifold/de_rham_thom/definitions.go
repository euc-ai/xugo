package de_rham_thom

import (
	"github.com/euc-ai/xugo/library/registry"
)

var thomFormDef = thomFormDefThm{family.Define(registry.DefEntry{
	Name:  "thomFormDef",
	Key:   "prop_54734426a13b3326",
	Const: "projection_thom_form",
	Type:  "manifold_ops(A) → projection_bundle_ops(A) → num → form(prod(A, num → complex))",
	Equations: []string{
		"∀M:manifold_ops(A). ∀E:projection_bundle_ops(A). ∀r:num. " +
			"    projection_thom_form(M, E, r) = " +
			"    ετ:form(prod(A, num → complex)). " +
			"        manifold_form_on(projection_total_manifold(M, E, r), 2 * r, τ) ∧ " +
			"        projection_fiber_proper(M, E, r, τ) ∧ " +
			"        manifold_exterior_derivative(projection_total_manifold(M, E, r), 2 * r, τ) = " +
			"        (λc:chart(prod(A, num → complex)). λy:(num → real). λV:(num → num → real). &0) ∧ " +
			"        projection_fiber_integral(M, E, r, 0, τ) = manifold_form_unit(M)",
	},
})}

var ThomMapDef = thomMapDefThm{family.Define(registry.DefEntry{
	Name:  "ThomMapDef",
	Key:   "prop_166bd8dc26dbd263",
	Deps:  []registry.EntryLike{thomFormDef},
	Const: "compact_de_rham_thom",
	Type: "manifold_ops(A) → " +
		"projection_bundle_ops(A) → " +
		"num → " +
		"num → " +
		"set(form(A)) → " +
		"set(form(prod(A, num → complex)))",
	Equations: []string{
		"∀M:manifold_ops(A). ∀E:projection_bundle_ops(A). ∀r k:num. ∀a:set(form(A)). " +
			"    compact_de_rham_thom(M, E, r, k, a) = " +
			"    induced_map(λω:form(A). " +
			"            compact_de_rham_class(projection_total_manifold(M, E, r), " +
			"                k + 2 * r, " +
			"                manifold_form_wedge(projection_total_manifold(M, E, r), " +
			"                    k, " +
			"                    2 * r, " +
			"                    manifold_form_pullback(projection_total_manifold(M, E, r), " +
			"                        M, " +
			"                        k, " +
			"                        λp:prod(A, num → complex). fst(p), " +
			"                        ω), " +
			"                    projection_thom_form(M, E, r))), " +
			"        a)",
	},
})}

var fiberMapDef = fiberMapDefThm{family.Define(registry.DefEntry{
	Name:  "fiberMapDef",
	Key:   "prop_24a2f423643a8b7",
	Const: "compact_de_rham_fiber",
	Type: "manifold_ops(A) → " +
		"projection_bundle_ops(A) → " +
		"num → " +
		"num → " +
		"set(form(prod(A, num → complex))) → " +
		"set(form(A))",
	Equations: []string{
		"∀M:manifold_ops(A). " +
			"∀E:projection_bundle_ops(A). " +
			"∀r k:num. " +
			"∀a:set(form(prod(A, num → complex))). " +
			"    compact_de_rham_fiber(M, E, r, k, a) = " +
			"    induced_map(λω:form(prod(A, num → complex)). " +
			"            compact_de_rham_class(M, k, projection_fiber_integral(M, E, r, k, ω)), " +
			"        a)",
	},
})}
