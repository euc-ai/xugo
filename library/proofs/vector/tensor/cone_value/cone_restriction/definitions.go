// definitions.go — the definition of a symmetry of a context, `cone_symmetry(K, ν, S, C, Φ)`: the
// body of C read along a map Φ of its assignments is a restriction through truncations of the body
// itself, on the sites S.

package cone_restriction

import (
	"github.com/euc-ai/xugo/library/registry"
)

// ConeSymmetryDef — Φ is a symmetry of the context C on the sites S: the
// bodies of C at Φ(z), for z an assignment of C, are a restriction through
// truncations of the bodies at z, every leg at its site on both sides and
// the maps at sites of S the same for all z.
var ConeSymmetryDef = coneSymmetryDefThm{family.Define(registry.DefEntry{
	Name:  "ConeSymmetryDef",
	Key:   "prop_a2899fc1bd5a9dd7",
	Const: "cone_symmetry",
	Type: "field_ops(A) → " +
		"(A → real) → " +
		"set(num → real) → " +
		"cone_context(A) → " +
		"((num → num) → num → num) → " +
		"bool",
	Equations: []string{
		"∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀S:set(num → real). " +
			"∀C:cone_context(A). " +
			"∀Φ:((num → num) → num → num). " +
			"    cone_symmetry(K, ν, S, C, Φ) ⇔ " +
			"    truncation_restriction(K, " +
			"        ν, " +
			"        S, " +
			"        cone_assignments(C), " +
			"        λz:(num → num). C.body(Φ(z)), " +
			"        C.site, " +
			"        λz:(num → num). C.body(z), " +
			"        C.site)",
	},
	Reading: "Φ need not send the assignments of C to themselves, " +
		"nor be one-to-one: a statement that needs either says so beside it.",
})}
