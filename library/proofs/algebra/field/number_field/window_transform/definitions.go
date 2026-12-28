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
