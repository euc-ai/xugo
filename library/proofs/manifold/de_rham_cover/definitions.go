// The two-open-cover complex and its maps fix the difference convention α|U∩V − β|U∩V.

package de_rham_cover

import (
	_ "github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	_ "github.com/euc-ai/xugo/library/proofs/manifold/de_rham"
	"github.com/euc-ai/xugo/library/registry"
)

var CoverComplexDef = coverComplexDefThm{family.Define(registry.DefEntry{
	Name:  "CoverComplexDef",
	Key:   "prop_a2a253c1985384f0",
	Const: "de_rham_cover_complex",
	Type: "manifold_ops(A) → " +
		"set(A) → " +
		"set(A) → " +
		"complex_ops(real, " +
		"    prod(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real, " +
		"        prod(set(A), A → num → real) → (num → real) → (num → num → real) → real))",
	Deps: []registry.EntryLike{},
	Reading: "The middle complex is the direct product cochain complex of the de Rham " +
		"complexes of the two open submanifolds U and V. Its cohomology is identified with " +
		"the product of their cohomologies by cochain_complex.ProductCochainCohomologyIso.",
	Equations: []string{
		"∀M:manifold_ops(A). ∀U V:set(A). " +
			"    de_rham_cover_complex(M, U, V) = " +
			"    product_cochain_complex(de_rham_complex(open_submanifold(M, U)), " +
			"        de_rham_complex(open_submanifold(M, V)))",
	},
})}

var CoverRestrictionDef = coverRestrictionDefThm{family.Define(registry.DefEntry{
	Name:  "CoverRestrictionDef",
	Key:   "prop_ac34a0baf57e7435",
	Const: "de_rham_cover_restriction",
	Type: "manifold_ops(A) → " +
		"set(A) → " +
		"set(A) → " +
		"(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real) → " +
		"prod(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real, " +
		"    prod(set(A), A → num → real) → (num → real) → (num → num → real) → real)",
	Deps: []registry.EntryLike{},
	Reading: "This map restricts the same global form to both opens. It does " +
		"not depend on the degree, which enters only through the complex carriers.",
	Equations: []string{
		"∀M:manifold_ops(A). " +
			"∀U V:set(A). " +
			"∀ω:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real). " +
			"    de_rham_cover_restriction(M, U, V)(ω) = " +
			"    (manifold_form_restrict(M, U, ω), manifold_form_restrict(M, V, ω))",
	},
})}

var CoverDifferenceDef = coverDifferenceDefThm{family.Define(registry.DefEntry{
	Name:  "CoverDifferenceDef",
	Key:   "prop_e51aceaef8751637",
	Const: "de_rham_cover_difference",
	Type: "manifold_ops(A) → " +
		"set(A) → " +
		"set(A) → " +
		"prod(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real, " +
		"    prod(set(A), A → num → real) → (num → real) → (num → num → real) → real) → " +
		"prod(set(A), A → num → real) → " +
		"(num → real) → " +
		"(num → num → real) → " +
		"real",
	Deps: []registry.EntryLike{},
	Reading: "The order is U minus V. Reversing this convention reverses the connecting " +
		"homomorphism. Both restrictions are normalized families on the intersection.",
	Equations: []string{
		"∀M:manifold_ops(A). " +
			"∀U V:set(A). " +
			"∀z:prod(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real, " +
			"        prod(set(A), A → num → real) → (num → real) → (num → num → real) → real). " +
			"    de_rham_cover_difference(M, U, V)(z) = " +
			"    de_rham_complex(M).add(«open restriction»(U, U ∩ V, fst(z)), " +
			"        de_rham_complex(M).neg(«open restriction»(V, U ∩ V, snd(z))))",
	},
})}

var ConnectingDef = connectingDefThm{family.Define(registry.DefEntry{
	Name:  "ConnectingDef",
	Key:   "prop_8b4c811674da4122",
	Const: "de_rham_connecting",
	Type: "manifold_ops(A) → " +
		"set(A) → " +
		"set(A) → " +
		"num → " +
		"set(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real) → " +
		"set(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real)",
	Deps: []registry.EntryLike{CoverComplexDef, CoverRestrictionDef, CoverDifferenceDef},
	Reading: "The connecting map raises degree by one. It uses the generic lift, " +
		"differentiate and glue construction; its value on a genuine class is characterized " +
		"only under the short-exactness hypothesis, independently of all choices.",
	Equations: []string{
		"∀M:manifold_ops(A). " +
			"∀U V:set(A). " +
			"∀k:num. " +
			"∀s:set(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real). " +
			"    de_rham_connecting(M, U, V)(k, s) = " +
			"    coconnecting_hom(de_rham_complex(M), " +
			"        de_rham_cover_complex(M, U, V), " +
			"        (λq:num. de_rham_cover_restriction(M, U, V)), " +
			"        (λq:num. de_rham_cover_difference(M, U, V)), " +
			"        k, " +
			"        s)",
	},
})}
