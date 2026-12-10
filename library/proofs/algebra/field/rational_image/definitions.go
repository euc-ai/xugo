// definitions.go — the rational map into a field, its image, and its
// inverse on that image.

package rational_image

import (
	// rational mints the predicate the definitions spell.
	_ "github.com/euc-ai/xugo/library/proofs/real/rational"

	"github.com/euc-ai/xugo/library/registry"
)

var rationalMapDef = rationalMapDefThm{family.Define(registry.DefEntry{
	Name: "rationalMapDef",
	Key:  "prop_ac9fc07ddee5edc3",

	Const: "rational_map",
	Type:  "field_ops(A) → real → A",
	Equations: []string{
		"∀F:field_ops(A). ∀r:real. " +
			"    rational_map(F, r) = " +
			"    COND(rational(r), " +
			"        εa:A. ∃m n:int. " +
			"            n ≠ 0 ∧ " +
			"            r = real_of_int(m) / real_of_int(n) ∧ " +
			"            a = F.mul(integer_map(field_ring(F), m), F.inv(integer_map(field_ring(F), n))), " +
			"        F.zero)",
	},
})}

var RationalImageDef = rationalImageDefThm{family.Define(registry.DefEntry{
	Name:  "RationalImageDef",
	Key:   "prop_fb4109a08c9f5b40",
	Deps:  []registry.EntryLike{rationalMapDef},
	Const: "rational_image",
	Type:  "field_ops(A) → set(A)",
	Equations: []string{
		"∀F:field_ops(A). rational_image(F) = image(rational_map(F), {r:real | rational(r)})",
	},
})}

var RationalValueDef = rationalValueDefThm{family.Define(registry.DefEntry{
	Name: "RationalValueDef",
	Key:  "prop_1f580467fd6216f3",
	Reading: "Inverse to the rational embedding only on " +
		"its image; no assertion about arbitrary host elements.",
	Deps:  []registry.EntryLike{rationalMapDef},
	Const: "rational_value",
	Type:  "field_ops(A) → A → real",
	Equations: []string{
		"∀F:field_ops(A). ∀a:A. rational_value(F, a) = εr:real. rational(r) ∧ rational_map(F, r) = a",
	},
})}
