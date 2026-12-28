package real_dyadic

import (
	"github.com/euc-ai/xugo/library/registry"
)

var RealDyadicDef = realDyadicDefThm{family.Define(registry.DefEntry{
	Name:  "RealDyadicDef",
	Key:   "prop_e1d659eeeafcf3a2",
	Deps:  []registry.EntryLike{},
	Const: "real_dyadic",
	Type:  "num → real → bool",
	Equations: []string{
		"∀h:num. ∀x:real. real_dyadic(h, x) ⇔ integer(&2 ^ h * x) ∧ |x| ≤ &2 ^ h",
	},
})}

var RealNearDef = realNearDefThm{family.Define(registry.DefEntry{
	Name:  "RealNearDef",
	Key:   "prop_406ace3c68cbbfd4",
	Deps:  []registry.EntryLike{},
	Const: "real_near",
	Type:  "num → real → real → real → bool",
	Equations: []string{
		"∀h:num. ∀e:real. ∀x:real. ∀y:real. " +
			"    real_near(h, e, x, y) ⇔ ∃z:real. integer(z) ∧ |x - y - &2 ^ h * z| ≤ e",
	},
})}
