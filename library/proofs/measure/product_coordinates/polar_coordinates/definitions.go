package polar_coordinates

import (
	"github.com/euc-ai/xugo/library/registry"
)

var PolarDirectionDef = polarDirectionDefThm{family.Define(registry.DefEntry{
	Name:  "PolarDirectionDef",
	Key:   "prop_c74b0144553eefa4",
	Deps:  []registry.EntryLike{},
	Const: "polar_direction",
	Type:  "real → (num → real)",
	Equations: []string{
		"∀a:real. polar_direction(a) = λi:num. COND(i = 0, cos(a), COND(i = 1, sin(a), &0))",
	},
})}
