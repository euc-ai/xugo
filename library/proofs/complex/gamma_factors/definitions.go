package gamma_factors

import (
	"github.com/euc-ai/xugo/library/registry"
)

var GammaPartialDef = gammaPartialDefThm{family.Define(registry.DefEntry{
	Name:  "GammaPartialDef",
	Key:   "prop_cf3ab9aed7590909",
	Deps:  []registry.EntryLike{},
	Const: "gamma_partial",
	Type:  "complex → num → complex",
	Equations: []string{
		"∀s:complex. ∀n:num. " +
			"    gamma_partial(s, n) = " +
			"    complex_of_real(&factorial(n)) * " +
			"    complex_cpow(complex_of_real(&n), s) / " +
			"    complex_rising(s, n + 1)",
	},
})}

// GammaCutoffDef — the gamma integral cut off to ⟦1/(n + 1), n + 1⟧:
// ∫ t^(s−1) e^(−t) dt over that interval.
var GammaCutoffDef = gammaCutoffDefThm{family.Define(registry.DefEntry{
	Name:  "GammaCutoffDef",
	Key:   "prop_fb1c8658886d8c28",
	Const: "gamma_cutoff",
	Type:  "complex → num → complex",
	Equations: []string{
		"∀s:complex. ∀n:num. " +
			"    gamma_cutoff(s, n) = " +
			"    complex_integral(λt:real. complex_cpow(&t, s - &1) * &exp(-t), &1 / &suc(n), &suc(n))",
	},
})}

var GammaMellinDef = gammaMellinDefThm{family.Define(registry.DefEntry{
	Name:  "GammaMellinDef",
	Key:   "prop_82d5a53914ac3730",
	Deps:  []registry.EntryLike{GammaCutoffDef},
	Const: "gamma_mellin",
	Type:  "complex → complex",
	Equations: []string{
		"∀s:complex. gamma_mellin(s) = εw:complex. (λn:num. gamma_cutoff(s, n)) ⟶ w",
	},
})}

var EulerGammaDef = eulerGammaDefThm{family.Define(registry.DefEntry{
	Name: "EulerGammaDef",
	Key:  "prop_34fb6236a129b2af",
	Deps: []registry.EntryLike{
		GammaMellinDef,
	},
	Const: "euler_gamma",
	Type:  "complex → complex",
	Equations: []string{
		"∀s:complex. " +
			"    euler_gamma(s) = " +
			"    εw:complex. ∃n:num. " +
			"        &0 < re(s) + &n ∧ w = gamma_mellin(s + complex_of_real(&n)) / complex_rising(s, n)",
	},
})}

var GammaRealPlaceDef = gammaRealPlaceDefThm{family.Define(registry.DefEntry{
	Name: "GammaRealPlaceDef",
	Key:  "prop_aa37148e70e2d81f",
	Deps: []registry.EntryLike{
		EulerGammaDef,
	},
	Const: "gamma_real_place",
	Type:  "complex → complex",
	Equations: []string{
		"∀s:complex. gamma_real_place(s) = complex_cpow(complex_of_real(π), -s / &2) * euler_gamma(s / &2)",
	},
})}

var GammaComplexPlaceDef = gammaComplexPlaceDefThm{family.Define(registry.DefEntry{
	Name: "GammaComplexPlaceDef",
	Key:  "prop_8aa877b05446bb1b",
	Deps: []registry.EntryLike{
		EulerGammaDef,
	},
	Const: "gamma_complex_place",
	Type:  "complex → complex",
	Equations: []string{
		"∀s:complex. " +
			"    gamma_complex_place(s) = " +
			"    complex_of_real(&2) * complex_cpow(complex_of_real(&2 * π), -s) * euler_gamma(s)",
	},
})}
