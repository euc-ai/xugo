// Cohomology multiplication descends via induced_map, and the external product pulls each factor to the product manifold.

package de_rham_product

import (
	_ "github.com/euc-ai/xugo/library/proofs/relations/equivalence"
	"github.com/euc-ai/xugo/library/registry"
)

var WedgeDef = wedgeDefThm{family.Define(registry.DefEntry{
	Name:  "WedgeDef",
	Key:   "prop_d590024020974d54",
	Const: "de_rham_wedge",
	Type: "manifold_ops(A) → " +
		"num → " +
		"num → " +
		"set(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real) → " +
		"set(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real) → " +
		"set(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real)",
	Deps: []registry.EntryLike{},
	Reading: "Defined by induced_map on the two cosets: every member of a genuine cohomology " +
		"class is a closed form representing it, and WedgeClass proves independence of the " +
		"selected representatives. No value or law is prescribed outside the cohomology carriers.",
	Equations: []string{
		"∀M:manifold_ops(A). " +
			"∀p q:num. " +
			"∀s t:set(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real). " +
			"    de_rham_wedge(M, p, q, s, t) = " +
			"    induced_map(λα:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real). " +
			"            induced_map( " +
			"                λβ:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real). " +
			"                    de_rham_class(M, p + q, manifold_form_wedge(M, p, q, α, β)), " +
			"                t), " +
			"        s)",
	},
})}

var ExternalProductDef = externalProductDefThm{family.Define(registry.DefEntry{
	Name:  "ExternalProductDef",
	Key:   "prop_ceaff189c422263d",
	Const: "de_rham_external_product",
	Type: "manifold_ops(A) → " +
		"manifold_ops(B) → " +
		"num → " +
		"num → " +
		"set(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real) → " +
		"set(prod(set(B), B → num → real) → (num → real) → (num → num → real) → real) → " +
		"set(prod(set(prod(A, B)), prod(A, B) → num → real) → (num → real) → (num → num → real) → real)",
	Deps: []registry.EntryLike{WedgeDef},
	Reading: "The order is first-factor pullback followed by second-factor pullback " +
		"in the wedge. Its result is a class of whole forms on the product point type.",
	Equations: []string{
		"∀M:manifold_ops(A). " +
			"∀N:manifold_ops(B). " +
			"∀p q:num. " +
			"∀s:set(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real). " +
			"∀t:set(prod(set(B), B → num → real) → (num → real) → (num → num → real) → real). " +
			"    de_rham_external_product(M, N, p, q, s, t) = " +
			"    de_rham_wedge(product_manifold(M, N), " +
			"        p, " +
			"        q, " +
			"        de_rham_pullback(product_manifold(M, N), M, p, fst)(s), " +
			"        de_rham_pullback(product_manifold(M, N), N, q, snd)(t))",
	},
})}
