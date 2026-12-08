// definitions.go — the action of an automorphism of the ambient field on
// the lifts of the point of the étale site of a field: it moves a lift x
// of an object to its composite with x, normalized on the object.

package field_etale_cohomology

import (
	_ "github.com/euc-ai/xugo/library/proofs/algebra/group/symmetric_group"
	_ "github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/registry"
)

// FieldEtaleLiftActionDef — An automorphism σ of M moves a lift x of an object U to σ ∘ x, normalized on U.
var FieldEtaleLiftActionDef = fieldEtaleLiftActionDefThm{family.Define(registry.DefEntry{
	Name:  "FieldEtaleLiftActionDef",
	Key:   "prop_562e7131a0f6a662",
	Const: "field_etale_lift_action",
	Type:  "permutation(A) → set(A) → (A → A) → A → A",
	Equations: []string{
		"∀σ:permutation(A). ∀U:set(A). ∀x:(A → A). " +
			"    field_etale_lift_action(σ, U, x) = normalize_on(U, junk, permutation_map(σ) ∘ x)",
	},
	Reading: "For σ an automorphism of the separable closure of an object E over E, " +
		"the value is again a lift of U, and pushing along a morphism commutes with it " +
		"(fieldEtaleLiftActionNatural): the absolute Galois group of E acts on the point " +
		"of the site, and so on every stalk, by site_stalk_action(field_etale_lift_action).",
})}
