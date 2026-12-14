package entropy_budget

import (
	"github.com/euc-ai/xugo/library/registry"
)

var EntropyCostDef = entropyCostDefThm{family.Define(registry.DefEntry{
	Name:  "EntropyCostDef",
	Key:   "prop_7da6619e67097542",
	Deps:  []registry.EntryLike{},
	Const: "entropy_cost",
	Type:  "real → real → real → real",
	Equations: []string{
		"∀D h k:real. entropy_cost(D, h, k) = COND(k = &0, &0, k * h + k * log(exp(&1) * D / k))",
	},
})}
