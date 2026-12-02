// definitions.go — a CM type of a group for an element of order two.

package group_cm_type

import (
	_ "github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	_ "github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// GroupCmTypeDef — a CM type of G for c: a subset of G's carrier that
// holds exactly one of t and c·t for each t in G.
var GroupCmTypeDef = groupCmTypeDefThm{family.Define(registry.DefEntry{
	Name:  "GroupCmTypeDef",
	Key:   "prop_e4d0aa6862a81074",
	Const: "group_cm_type",
	Type:  "group_ops(A) → A → set(A) → bool",
	Equations: []string{
		"∀G:group_ops(A). ∀c:A. ∀S:set(A). " +
			"    group_cm_type(G, c, S) ⇔ S ⊆ G.carrier ∧ (∀t:A. t ∈ G.carrier ⇒ (t ∈ S ⇔ G.mul(c, t) ∉ S))",
	},
	Reading: "For c of order two in G the pairs {t, c·t} partition the carrier, and a " +
		"CM type picks one point of each: G is S ⊔ c·S. For a CM field E Galois over ℚ, with " +
		"G its Galois group and c complex conjugation, these are the CM types of E, read in " +
		"G = Hom(E, ℚ̄). The definition asks nothing of c: when c is the identity (or t and " +
		"c·t coincide for some t in G) no set qualifies unless G's carrier is empty.",
})}
