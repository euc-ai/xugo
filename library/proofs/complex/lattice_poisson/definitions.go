package lattice_poisson

import (
	_ "github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/registry"
)

var PoissonIndicesDef = poissonIndicesDefThm{family.Define(registry.DefEntry{
	Name:  "PoissonIndicesDef",
	Key:   "prop_2e0e209c5a1d2e57",
	Deps:  []registry.EntryLike{},
	Const: "poisson_indices",
	Type:  "num → set(num → int)",
	Equations: []string{
		"∀n:num. poisson_indices(n) = indexed_functions({j:num | j < n}, λj:num. int_of_num(0), λj:num. 𝕌)",
	},
	Reading: "The integer vectors of dimension n: the integer sequences that vanish from n on.",
})}

var PoissonDotDef = poissonDotDefThm{family.Define(registry.DefEntry{
	Name:  "PoissonDotDef",
	Key:   "prop_ad1f21ce0e44018c",
	Deps:  []registry.EntryLike{},
	Const: "poisson_dot",
	Type:  "num → (num → real) → (num → real) → real",
	Equations: []string{
		"∀n:num. ∀x:(num → real). ∀y:(num → real). " +
			"    poisson_dot(n, x, y) = real_sum({j:num | j < n}, λj:num. x(j) * y(j))",
	},
})}

var PoissonLinearDef = poissonLinearDefThm{family.Define(registry.DefEntry{
	Name: "PoissonLinearDef",
	Key:  "prop_45f4f9bbaa72a14",
	Deps: []registry.EntryLike{
		PoissonDotDef,
	},
	Const: "poisson_linear",
	Type:  "num → (num → num → real) → (num → real) → (num → real)",
	Equations: []string{
		"∀n:num. ∀M:(num → num → real). ∀x:(num → real). " +
			"    poisson_linear(n, M, x) = λj:num. COND(j < n, poisson_dot(n, M(j), x), &0)",
	},
})}

var PoissonLatticeDef = poissonLatticeDefThm{family.Define(registry.DefEntry{
	Name: "PoissonLatticeDef",
	Key:  "prop_aeb4a0d8aff214fe",
	Deps: []registry.EntryLike{
		PoissonIndicesDef,
		PoissonLinearDef,
	},
	Const: "poisson_lattice",
	Type:  "num → (num → num → real) → set(num → real)",
	Equations: []string{
		"∀n:num. ∀M:(num → num → real). " +
			"    poisson_lattice(n, M) = " +
			"    image(λk:(num → int). poisson_linear(n, M, λj:num. real_of_int(k(j))), poisson_indices(n))",
	},
})}

var PoissonPhaseDef = poissonPhaseDefThm{family.Define(registry.DefEntry{
	Name: "PoissonPhaseDef",
	Key:  "prop_ca7909fe64a6d501",
	Deps: []registry.EntryLike{
		PoissonDotDef,
	},
	Const: "poisson_phase",
	Type:  "num → (num → real) → (num → real) → complex",
	Equations: []string{
		"∀n:num. ∀x:(num → real). ∀y:(num → real). " +
			"    poisson_phase(n, x, y) = exp(complex_i * complex_of_real(&2 * π * poisson_dot(n, x, y)))",
	},
})}

var PoissonGaussianDef = poissonGaussianDefThm{family.Define(registry.DefEntry{
	Name:  "PoissonGaussianDef",
	Key:   "prop_4e9023e90fe38c09",
	Deps:  []registry.EntryLike{},
	Const: "poisson_gaussian",
	Type:  "num → (num → real) → set(num) → (num → real) → complex",
	Equations: []string{
		"∀n:num. ∀t:(num → real). ∀J:set(num). ∀x:(num → real). " +
			"    poisson_gaussian(n, t, J, x) = " +
			"    complex_of_real(real_product({j:num | j < n}, " +
			"            λj:num. COND(j ∈ J, t(j) * x(j), &1) * exp(-π * (t(j) * x(j)) ^ 2)))",
	},
})}

var PoissonDualDef = poissonDualDefThm{family.Define(registry.DefEntry{
	Name:  "PoissonDualDef",
	Key:   "prop_20c9c3700eacd838",
	Deps:  []registry.EntryLike{},
	Const: "poisson_dual",
	Type:  "num → (num → real) → set(num) → (num → real) → complex",
	Equations: []string{
		"∀n:num. ∀t:(num → real). ∀J:set(num). ∀x:(num → real). " +
			"    poisson_dual(n, t, J, x) = " +
			"    complex_product({j:num | j < n}, " +
			"        λj:num. " +
			"            COND(j ∈ J, -complex_i * complex_of_real(x(j) / t(j)), &1) * " +
			"            complex_of_real(exp(-π * (x(j) / t(j)) ^ 2) / t(j)))",
	},
})}

var PoissonPeriodDef = poissonPeriodDefThm{family.Define(registry.DefEntry{
	Name: "PoissonPeriodDef",
	Key:  "prop_237e723601d3eabf",
	Deps: []registry.EntryLike{
		PoissonGaussianDef,
		PoissonLatticeDef,
		PoissonPhaseDef,
	},
	Const: "poisson_period",
	Type: "num → " +
		"(num → num → real) → " +
		"(num → real) → " +
		"set(num) → " +
		"(num → real) → " +
		"(num → real) → " +
		"complex",
	Equations: []string{
		"∀n:num. ∀M:(num → num → real). ∀t:(num → real). ∀J:set(num). ∀b:(num → real). ∀x:(num → real). " +
			"    poisson_period(n, M, t, J, b, x) = " +
			"    unordered_complex_sum(poisson_lattice(n, M), " +
			"        λy:(num → real). " +
			"            poisson_gaussian(n, t, J, λj:num. y(j) + x(j)) * " +
			"            poisson_phase(n, b, λj:num. y(j) + x(j)))",
	},
})}

var PoissonCoefDef = poissonCoefDefThm{family.Define(registry.DefEntry{
	Name: "PoissonCoefDef",
	Key:  "prop_aee6f2d720d23acb",
	Deps: []registry.EntryLike{
		PoissonDotDef,
	},
	Const: "poisson_coef",
	Type:  "num → ((num → real) → complex) → (num → int) → complex",
	Equations: []string{
		"∀n:num. ∀f:((num → real) → complex). ∀k:(num → int). " +
			"    poisson_coef(n, f, k) = " +
			"    complex_measure_integral({x:num → real | vec⟨n⟩(real_of_num(0), x)}, " +
			"        borel_sets(euclidean_topology(n)), " +
			"        product_lebesgue(n), " +
			"        λx:(num → real). " +
			"            COND((∀j:num. j < n ⇒ &0 ≤ x(j) ∧ x(j) ≤ &1), " +
			"                f(x) * " +
			"                exp(-complex_i * " +
			"                    complex_of_real(&2 * π * poisson_dot(n, x, λj:num. real_of_int(k(j))))), " +
			"                &0))",
	},
})}

var LatticeThetaDef = latticeThetaDefThm{family.Define(registry.DefEntry{
	Name: "LatticeThetaDef",
	Key:  "prop_422dfc0bf3e83503",
	Deps: []registry.EntryLike{
		PoissonLatticeDef,
	},
	Const: "lattice_theta",
	Type:  "num → (num → num → real) → (num → real) → complex",
	Equations: []string{
		"∀n:num. ∀M:(num → num → real). ∀t:(num → real). " +
			"    lattice_theta(n, M, t) = " +
			"    unordered_complex_sum(poisson_lattice(n, M), " +
			"        λy:(num → real). complex_of_real(exp(-π * Σ_{j<n} (t(j) * y(j)) ^ 2)))",
	},
})}
