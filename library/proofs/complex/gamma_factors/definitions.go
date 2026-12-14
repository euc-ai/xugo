package gamma_factors

import (
	"github.com/euc-ai/xugo/library/registry"
)

var GammaPartialDef = gammaPartialDefThm{family.Define(registry.DefEntry{
	Name:  "GammaPartialDef",
	Key:   "prop_6346c2e3a2cca6f5",
	Deps:  []registry.EntryLike{},
	Const: "gamma_partial",
	Type:  "complex → num → complex",
	Equations: []string{
		"∀s:complex. ∀n:num. " +
			"    gamma_partial(s, n) = " +
			"    complex_of_real(&factorial(n)) * " +
			"    complex_cpow(complex_of_real(&n), s) / " +
			"    complex_product({k:num | k ≤ n}, λk:num. s + complex_of_real(&k))",
	},
})}

var GammaMellinDef = gammaMellinDefThm{family.Define(registry.DefEntry{
	Name:  "GammaMellinDef",
	Key:   "prop_ebe2c8c134df44e4",
	Deps:  []registry.EntryLike{},
	Const: "gamma_mellin",
	Type:  "complex → complex",
	Equations: []string{
		"∀s:complex. " +
			"    gamma_mellin(s) = " +
			"    εw:complex. " +
			"        (λn:num. " +
			"            complex_integral( " +
			"                λt:real. complex_cpow(complex_of_real(t), s - &1) * complex_of_real(exp(-t)), " +
			"                real_of_num(1) / real_of_num(suc(n)), " +
			"                &suc(n))) ⟶ " +
			"        w",
	},
})}

var EulerGammaDef = eulerGammaDefThm{family.Define(registry.DefEntry{
	Name: "EulerGammaDef",
	Key:  "prop_7de889f5b305f609",
	Deps: []registry.EntryLike{
		GammaMellinDef,
	},
	Const: "euler_gamma",
	Type:  "complex → complex",
	Equations: []string{
		"∀s:complex. " +
			"    euler_gamma(s) = " +
			"    εw:complex. ∃n:num. " +
			"        &0 < re(s) + &n ∧ " +
			"        w = " +
			"        gamma_mellin(s + complex_of_real(&n)) / " +
			"        complex_product({j:num | j < n}, λj:num. s + complex_of_real(&j))",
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
