// definitions.go — the definition of a restriction through truncations, `truncation_restriction(K,
// ν, S, E, X, a, Y, b)`: on a finite set S of sites, every truncation of the X(e), grouped at the
// sites a, is a simultaneous restriction of some truncation of the Y(e), grouped at b, the source
// level and the maps not depending on e; and of two families that are such restrictions of each
// other, `mutual_truncation_restriction(K, ν, S, E, X, a, Y, b)`.

package truncation_restriction

import (
	"github.com/euc-ai/xugo/library/registry"
)

// TruncationRestrictionDef — the family X of tensors on numbered legs, the
// leg j placed at the site v(j), is a simultaneous integral restriction of
// the family Y, the leg j placed at w(j), over the index set E and on the
// sites S: for every level n there is a level m such that the Y(e) truncated
// at m and grouped at their sites restrict to the X(e) truncated at n and
// grouped at theirs, by the same integral maps at sites of S for every e of
// E.
var TruncationRestrictionDef = truncationRestrictionDefThm{family.Define(registry.DefEntry{
	Name:  "TruncationRestrictionDef",
	Key:   "prop_609d94a83f70920f",
	Const: "truncation_restriction",
	Type: "field_ops(A) → " +
		"(A → real) → " +
		"set(B) → " +
		"set(D) → " +
		"(D → site_tensor(A, num)) → " +
		"(num → B) → " +
		"(D → site_tensor(A, num)) → " +
		"(num → B) → " +
		"bool",
	Equations: []string{
		"∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀S:set(B). " +
			"∀E:set(D). " +
			"∀X Y:(D → site_tensor(A, num)). " +
			"∀v w:(num → B). " +
			"    truncation_restriction(K, ν, S, E, X, v, Y, w) ⇔ " +
			"    ∀n:num. ∃m:num. " +
			"        simultaneous_restriction(K, " +
			"            ν, " +
			"            S, " +
			"            E, " +
			"            λe:D. site_group(field_ring(K), site_truncate(field_ring(K), n, X(e)), v), " +
			"            λe:D. site_group(field_ring(K), site_truncate(field_ring(K), m, Y(e)), w))",
	},
	Reading: "The set S of sites is fixed before the levels, and the source level m and " +
		"the maps are chosen for each target level n but not for each index e. A tensor is " +
		"grouped at its sites after it is truncated, so the infinite legs stay separate until " +
		"then. Where the legs of the X(e) and Y(e), e in E, have finitely many labels, the " +
		"truncations change nothing and this is simultaneous_restriction of the grouped tensors.",
})}

// MutualTruncationRestrictionDef — the families X, its leg j placed at the
// site v(j), and Y, its leg j placed at w(j), over the index set E are
// restrictions of each other through truncations on the sites S: X is one of
// Y, and Y one of X.
var MutualTruncationRestrictionDef = mutualTruncationRestrictionDefThm{family.Define(registry.DefEntry{
	Name:  "MutualTruncationRestrictionDef",
	Key:   "prop_681b20ae315ad6d",
	Const: "mutual_truncation_restriction",
	Type: "field_ops(A) → " +
		"(A → real) → " +
		"set(B) → " +
		"set(D) → " +
		"(D → site_tensor(A, num)) → " +
		"(num → B) → " +
		"(D → site_tensor(A, num)) → " +
		"(num → B) → " +
		"bool",
	Equations: []string{
		"∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀S:set(B). " +
			"∀E:set(D). " +
			"∀X Y:(D → site_tensor(A, num)). " +
			"∀v w:(num → B). " +
			"    mutual_truncation_restriction(K, ν, S, E, X, v, Y, w) ⇔ " +
			"    truncation_restriction(K, ν, S, E, X, v, Y, w) ∧ " +
			"    truncation_restriction(K, ν, S, E, Y, w, X, v)",
	},
	Deps: []registry.EntryLike{TruncationRestrictionDef},
})}
