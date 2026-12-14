package formal_dwork

import (
	"github.com/euc-ai/xugo/library/registry"
)

var DworkIntegralDef = dworkIntegralDefThm{family.Define(registry.DefEntry{
	Name:  "DworkIntegralDef",
	Key:   "prop_9ec54749ba2a43e5",
	Deps:  []registry.EntryLike{},
	Const: "dwork_integral",
	Type:  "num → real → bool",
	Equations: []string{
		"∀p:num. ∀x:real. " +
			"    dwork_integral(p, x) ⇔ ∃a b:int. ¬(int_of_num(p) ∣ b) ∧ x = real_of_int(a) / real_of_int(b)",
	},
})}

var ArtinHasseDef = artinHasseDefThm{family.Define(registry.DefEntry{
	Name:  "ArtinHasseDef",
	Key:   "prop_a14792f0f326edf4",
	Deps:  []registry.EntryLike{},
	Const: "artin_hasse",
	Type:  "num → (num → real)",
	Equations: []string{
		"∀p:num. " +
			"    artin_hasse(p) = " +
			"    formal_exp_zero(real_ring, " +
			"        λn:num. COND(∃i:num. p ^ i = n, real_of_num(1) / &n, real_of_num(0)))",
	},
})}
