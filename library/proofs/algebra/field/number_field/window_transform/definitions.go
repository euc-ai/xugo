package window_transform

import (
	"github.com/euc-ai/xugo/library/registry"
)

var WindowFactorDef = windowFactorDefThm{family.Define(registry.DefEntry{
	Name:  "WindowFactorDef",
	Key:   "prop_217e8ef63f0abd8c",
	Deps:  []registry.EntryLike{},
	Const: "window_factor",
	Type:  "real → complex → complex",
	Equations: []string{
		"∀b:real. ∀w:complex. " +
			"    window_factor(b, w) = " +
			"    COND(w = complex_of_real(&0), " +
			"        complex_of_real(b), " +
			"        (complex_of_real(&1) - exp(-(w * complex_of_real(b)))) / w)",
	},
	Reading: "The entire function (1 − exp(−w·b))/w of w, with its removable value " +
		"b at w = 0. At w = 1/2 + z it is the transform of the band exp(−u/2) on 0 ≤ u < b.",
})}

var WindowTransformDef = windowTransformDefThm{family.Define(registry.DefEntry{
	Name: "WindowTransformDef",
	Key:  "prop_55df5f3e02f144ef",
	Deps: []registry.EntryLike{
		WindowFactorDef,
	},
	Const: "window_transform",
	Type:  "real → complex → complex",
	Equations: []string{
		"∀b:real. ∀z:complex. " +
			"    window_transform(b, z) = " +
			"    window_factor(b, complex_of_real(&1 / &2) + z) * " +
			"    window_factor(b, complex_of_real(&1 / &2) - z)",
	},
})}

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

var LogBucketDef = logBucketDefThm{family.Define(registry.DefEntry{
	Name:  "LogBucketDef",
	Key:   "prop_d220854166d9f809",
	Deps:  []registry.EntryLike{},
	Const: "log_bucket",
	Type:  "(real → real) → num → real",
	Equations: []string{
		"∀R:(real → real). ∀n:num. " +
			"    log_bucket(R, n) = " +
			"    COND(n = 0, " +
			"        real_of_num(0), " +
			"        lebesgue_integral(λx:real. COND(log(&n) ≤ x ∧ x < log(&(n + 1)), R(x), real_of_num(0))))",
	},
	Reading: "The integral of R over the bucket log n ≤ x < log(n + 1), for n ≥ 1. The " +
		"value at n = 0 is zero, so that the buckets are the coefficients of a Dirichlet series.",
})}
