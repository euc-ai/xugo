package dedekind_critical_line

import (
	"github.com/euc-ai/xugo/library/registry"
)

var RationalHostDef = rationalHostDefThm{family.Define(registry.DefEntry{
	Name:  "RationalHostDef",
	Key:   "prop_f8c72b89b2c5be75",
	Deps:  []registry.EntryLike{},
	Const: "rational_host",
	Type:  "field_ops(real)",
	Equations: []string{
		"rational_host = restrict_field(real_field_ops, rational_image(real_field_ops))",
	},
})}
