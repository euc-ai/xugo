package laplace_transform

import (
	"github.com/euc-ai/xugo/library/registry"
)

var LaplaceIntegrableDef = laplaceIntegrableDefThm{family.Define(registry.DefEntry{
	Name:  "LaplaceIntegrableDef",
	Key:   "prop_bf66b19521038be8",
	Deps:  []registry.EntryLike{},
	Const: "laplace_integrable",
	Type:  "(real → real) → complex → bool",
	Equations: []string{
		"∀q:(real → real). ∀z:complex. " +
			"    laplace_integrable(q, z) ⇔ " +
			"    complex_integrable(𝕌, " +
			"        «lebesgueSets», " +
			"        lebesgue_outer_measure, " +
			"        λx:real. " +
			"            COND(&0 ≤ x, " +
			"                complex_of_real(q(x)) * exp(-(z * complex_of_real(x))), " +
			"                complex_of_real(&0)))",
	},
	Reading: "The integrand q(x)·exp(−z·x) of the one-sided Laplace transform is " +
		"Lebesgue integrable over x ≥ 0: measurable, with the integral of its modulus finite.",
})}

var LaplaceTransformDef = laplaceTransformDefThm{family.Define(registry.DefEntry{
	Name:  "LaplaceTransformDef",
	Key:   "prop_115a7e9b0dd7e3e2",
	Deps:  []registry.EntryLike{},
	Const: "laplace_transform",
	Type:  "(real → real) → complex → complex",
	Equations: []string{
		"∀q:(real → real). ∀z:complex. " +
			"    laplace_transform(q, z) = " +
			"    complex_measure_integral(𝕌, " +
			"        «lebesgueSets», " +
			"        lebesgue_outer_measure, " +
			"        λx:real. " +
			"            COND(&0 ≤ x, " +
			"                complex_of_real(q(x)) * exp(-(z * complex_of_real(x))), " +
			"                complex_of_real(&0)))",
	},
	Reading: "The Lebesgue integral of q(x)·exp(−z·x) over x ≥ 0. It is the Laplace " +
		"transform where laplace_integrable holds and carries no meaning elsewhere.",
})}
