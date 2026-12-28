// definitions.go — the definition of a simultaneous integral restriction,
// `simultaneous_restriction(K, ν, S, E, X, Y)`: the families X and Y over E are joined by finitely
// many integral site maps at sites of S, the same maps for every member; and of two families that are
// such restrictions of each other, `mutual_simultaneous_restriction(K, ν, S, E, X, Y)`.

package simultaneous_restriction

import (
	"github.com/euc-ai/xugo/library/registry"
)

// SimultaneousRestrictionDef — the family X is a simultaneous integral
// restriction of the family Y over the index set E, on the sites S, for the
// field K with the valuation -ν: every Y(e) is a tensor over K on S, and
// finitely many linear maps, each at one site of S with finitely many new
// labels and entries of K that are zero or have ν at most zero, carry
// Y(e) to X(e) for every e of E at once, the maps not depending on e.
var SimultaneousRestrictionDef = simultaneousRestrictionDefThm{family.Define(registry.DefEntry{
	Name:  "SimultaneousRestrictionDef",
	Key:   "prop_b44329b513738076",
	Const: "simultaneous_restriction",
	Type: "field_ops(A) → " +
		"(A → real) → " +
		"set(B) → " +
		"set(D) → " +
		"(D → site_tensor(A, B)) → " +
		"(D → site_tensor(A, B)) → " +
		"bool",
	Equations: []string{
		"∀K:field_ops(A). ∀ν:(A → real). ∀S:set(B). ∀E:set(D). ∀X Y:(D → site_tensor(A, B)). " +
			"    simultaneous_restriction(K, ν, S, E, X, Y) ⇔ " +
			"    (∀e:D. e ∈ E ⇒ site_tensor_on(field_ring(K), S, Y(e))) ∧ " +
			"    reflexive_transitive_closure(λU:(D → site_tensor(A, B)). λV:(D → site_tensor(A, B)). " +
			"            (∀e:D. e ∈ E ⇒ U(e) = V(e)) ∨ " +
			"            (∃s:B. ∃L:set(num → num). ∃M:((num → num) → (num → num) → A). " +
			"                s ∈ S ∧ " +
			"                finite(L) ∧ " +
			"                (∀u v:(num → num). " +
			"                    M(u, v) ∈ K.carrier ∧ (M(u, v) = K.zero ∨ ν(M(u, v)) ≤ &0)) ∧ " +
			"                (∀e:D. e ∈ E ⇒ U(e) = site_map(field_ring(K), s, L, M, V(e)))), " +
			"        X, " +
			"        Y)",
	},
	Reading: "The index set E carries the family: off E the two families are not " +
		"compared. A step that changes nothing on E is allowed, so two families that " +
		"agree on E are restrictions of each other. A single tensor is the family over " +
		"a one-point index set. With ν identically zero every entry of K is integral.",
})}

// MutualSimultaneousRestrictionDef — the families X and Y over the index set
// E are simultaneous integral restrictions of each other, on the sites S, for
// the field K with the valuation -ν: X is one of Y, and Y one of X.
var MutualSimultaneousRestrictionDef = mutualSimultaneousRestrictionDefThm{family.Define(registry.DefEntry{
	Name:  "MutualSimultaneousRestrictionDef",
	Key:   "prop_59b3bec415e0bf8e",
	Const: "mutual_simultaneous_restriction",
	Type: "field_ops(A) → " +
		"(A → real) → " +
		"set(B) → " +
		"set(D) → " +
		"(D → site_tensor(A, B)) → " +
		"(D → site_tensor(A, B)) → " +
		"bool",
	Equations: []string{
		"∀K:field_ops(A). ∀ν:(A → real). ∀S:set(B). ∀E:set(D). ∀X Y:(D → site_tensor(A, B)). " +
			"    mutual_simultaneous_restriction(K, ν, S, E, X, Y) ⇔ " +
			"    simultaneous_restriction(K, ν, S, E, X, Y) ∧ simultaneous_restriction(K, ν, S, E, Y, X)",
	},
	Deps: []registry.EntryLike{SimultaneousRestrictionDef},
})}
