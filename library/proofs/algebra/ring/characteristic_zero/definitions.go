package characteristic_zero

import (
	_ "github.com/euc-ai/xugo/library/proofs/int_num/int_construction"
	"github.com/euc-ai/xugo/library/registry"
)

var IntegerMapDef = integerMapDefThm{family.Define(registry.DefEntry{
	Name:  "IntegerMapDef",
	Key:   "prop_df64b9cb7313a2d6",
	Deps:  []registry.EntryLike{},
	Const: "integer_map",
	Type:  "ring_ops(A) → int → A",
	Equations: []string{
		"∀R:ring_ops(A). ∀z:int. " +
			"    integer_map(R, z) = " +
			"    COND(0 ≤ z, " +
			"        monoid_pow(R.add, R.zero, R.one, num_of_int(z)), " +
			"        R.neg(monoid_pow(R.add, R.zero, R.one, num_of_int(-z))))",
	},
})}

var IntegerImageDef = integerImageDefThm{family.Define(registry.DefEntry{
	Name:      "IntegerImageDef",
	Key:       "prop_b306508d0691b279",
	Deps:      []registry.EntryLike{IntegerMapDef},
	Const:     "integer_image",
	Type:      "ring_ops(A) → set(A)",
	Equations: []string{"∀R:ring_ops(A). integer_image(R) = image(integer_map(R), 𝕌)"},
})}

var IntegerValueDef = integerValueDefThm{family.Define(registry.DefEntry{
	Name:      "IntegerValueDef",
	Key:       "prop_27754ace2cf9d2fa",
	Deps:      []registry.EntryLike{IntegerMapDef},
	Const:     "integer_value",
	Type:      "ring_ops(A) → A → int",
	Equations: []string{"∀R:ring_ops(A). ∀a:A. integer_value(R, a) = εz:int. integer_map(R, z) = a"},
})}
