// definitions.go — the étale site of a field inside an algebraically
// closed field: the category of its finite separable extensions with
// embeddings reversed, the coverage by nonempty families, the morphism of
// an embedding, the point of the site, and the components of the overlaps
// of a Galois cover with the map they give from Čech cochains to cochains
// of the Galois group.

package field_etale_site

import (
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_closure"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_element"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/field_automorphism"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/field_extension"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/galois_cohomology"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/galois_correspondence"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/group/symmetric_group"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/module/chain_complex"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/module/group_cohomology"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	_ "github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	_ "github.com/euc-ai/xugo/library/proofs/category/category"
	_ "github.com/euc-ai/xugo/library/proofs/category/site/cech/cech_complex"
	_ "github.com/euc-ai/xugo/library/proofs/category/site/cech/cech_refinement"
	_ "github.com/euc-ai/xugo/library/proofs/category/site/sheaf_cohomology"
	_ "github.com/euc-ai/xugo/library/proofs/category/site/site"
	_ "github.com/euc-ai/xugo/library/proofs/category/site/site_points"
	_ "github.com/euc-ai/xugo/library/proofs/sets/functions"
	_ "github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// FieldEtaleSiteDef — The category of the étale site of a field: the finite separable extensions of K inside M, a morphism from V to U being an embedding of U into V over K.
var FieldEtaleSiteDef = fieldEtaleSiteDefThm{family.Define(registry.DefEntry{
	Name:  "FieldEtaleSiteDef",
	Key:   "prop_ea04e9111cef9b24",
	Const: "field_etale_site",
	Type:  "field_ops(A) → set(A) → category_ops(set(A), morphism_triple(set(A), A → A))",
	Equations: []string{
		"∀M:field_ops(A). ∀K:set(A). " +
			"    field_etale_site(M, K) = " +
			"    category_from_hom({E:set(A) | " +
			"            subfield(M, E) ∧ " +
			"            K ⊆ E ∧ " +
			"            finite_extension(M, K, E) ∧ " +
			"            (∀x:A. x ∈ E ⇒ separable_over(M, K, x))}, " +
			"        λV:set(A). λU:set(A). " +
			"            {ι:A → A | " +
			"                ring_homomorphism(restrict_ring(field_ring(M), U), " +
			"                    restrict_ring(field_ring(M), V), " +
			"                    ι) ∧ " +
			"                (∀c:A. c ∈ K ⇒ ι(c) = c) ∧ " +
			"                normalize_on(U, junk, ι) = ι}, " +
			"        λU:set(A). normalize_on(U, junk, λx:A. x), " +
			"        λW:set(A). λV:set(A). λU:set(A). λκ:(A → A). λι:(A → A). normalize_on(U, junk, ι ∘ κ))",
	},
	Reading: "An object is a subfield of M, standing for its spectrum, so the arrows are " +
		"reversed: a morphism with source V and target U is a ring homomorphism from U to V that fixes " +
		"K, held as a function on the whole type that takes the one value junk off U, so that two " +
		"morphisms are equal exactly when they agree on U. The composite of f from W to V and g from V " +
		"to U applies the map of g first. Every morphism is an embedding, a homomorphism of fields " +
		"being injective, and two objects may be isomorphic without being equal: conjugate subfields.",
})}

// FieldEtaleCoverageDef — The coverage of the étale site of a field: every nonempty family of morphisms into an object covers it.
var FieldEtaleCoverageDef = fieldEtaleCoverageDefThm{family.Define(registry.DefEntry{
	Name:  "FieldEtaleCoverageDef",
	Key:   "prop_7c1b8d08944e566",
	Const: "field_etale_coverage",
	Type:  "field_ops(A) → set(A) → set(A) → set(set(morphism_triple(set(A), A → A)))",
	Equations: []string{
		"∀M:field_ops(A). ∀K U:set(A). " +
			"    field_etale_coverage(M, K, U) = " +
			"    {S:set(morphism_triple(set(A), A → A)) | " +
			"        ¬(S = ∅) ∧ " +
			"        (∀f:morphism_triple(set(A), A → A). " +
			"            f ∈ S ⇒ f ∈ field_etale_site(M, K).morphisms ∧ f.target = U)}",
	},
	Deps: []registry.EntryLike{FieldEtaleSiteDef},
	Reading: "The spectrum of a field is one point, so a family is jointly onto " +
		"as soon as it has a member. Families of any size are allowed. The empty " +
		"family covers nothing, and off the objects there is no covering family at all.",
})}

// FieldEtaleMorphismDef — The morphism of the site from V to U that an embedding of U into V gives.
var FieldEtaleMorphismDef = fieldEtaleMorphismDefThm{family.Define(registry.DefEntry{
	Name:  "FieldEtaleMorphismDef",
	Key:   "prop_82f967819fb8b81",
	Const: "field_etale_morphism",
	Type:  "set(A) → set(A) → (A → A) → morphism_triple(set(A), A → A)",
	Equations: []string{
		"∀V U:set(A). ∀ι:(A → A). " +
			"    field_etale_morphism(V, U, ι) = mk_morphism(V, U, normalize_on(U, junk, ι))",
	},
	Reading: "The source is written first and the embedding goes the other way, from U to V. " +
		"The map is normalized off U, so any function that embeds U into V over K names the morphism: " +
		"λx. x names the morphism of an inclusion U ⊆ V, and the map of an automorphism of V names " +
		"the automorphism of the object V it induces. It is a morphism of field_etale_site(M, K) when " +
		"V and U are objects and ι restricts to a homomorphism from U to V fixing K.",
})}

// FieldEtaleLiftsDef — The lifts of the point of the site to an object: the embeddings of the object into M over K.
var FieldEtaleLiftsDef = fieldEtaleLiftsDefThm{family.Define(registry.DefEntry{
	Name:  "FieldEtaleLiftsDef",
	Key:   "prop_24b0ca26f6c54f3c",
	Const: "field_etale_lifts",
	Type:  "field_ops(A) → set(A) → set(A) → set(A → A)",
	Equations: []string{
		"∀M:field_ops(A). ∀K E:set(A). " +
			"    field_etale_lifts(M, K, E) = " +
			"    {x:A → A | " +
			"        ring_homomorphism(restrict_ring(field_ring(M), E), field_ring(M), x) ∧ " +
			"        (∀c:A. c ∈ K ⇒ x(c) = c) ∧ " +
			"        normalize_on(E, junk, x) = x}",
	},
	Reading: "The geometric point is the spectrum of M over that of K, and a lift of it to the " +
		"spectrum of E is an embedding of E into M over K, normalized off E as a morphism's map is. " +
		"The inclusion of E is one, so every object has a lift; an embedding of a separable extension " +
		"lands in the separable closure of K, which could replace M here without changing the set.",
})}

// FieldEtalePushDef — A lift of the point carried along a morphism: the embedding composed with the morphism's map.
var FieldEtalePushDef = fieldEtalePushDefThm{family.Define(registry.DefEntry{
	Name:  "FieldEtalePushDef",
	Key:   "prop_1fa1b749edb560f4",
	Const: "field_etale_push",
	Type:  "morphism_triple(set(A), A → A) → (A → A) → A → A",
	Equations: []string{
		"∀f:morphism_triple(set(A), A → A). ∀x:(A → A). " +
			"    field_etale_push(f, x) = normalize_on(f.target, junk, x ∘ f.map)",
	},
	Reading: "For f from V to U and x an embedding of V into M, the value is " +
		"the embedding of U that first applies the map of f. With field_etale_lifts " +
		"it is the covariant functor to sets that the point of the site is.",
})}

// GaloisOverlapTupleDef — The component of the (n+1)-fold overlap of the cover of L by L' that a tuple of n automorphisms names.
var GaloisOverlapTupleDef = galoisOverlapTupleDefThm{family.Define(registry.DefEntry{
	Name:  "GaloisOverlapTupleDef",
	Key:   "prop_af727342e9a031a6",
	Const: "galois_overlap_tuple",
	Type: "set(A) → " +
		"set(A) → " +
		"num → " +
		"(num → permutation(A)) → " +
		"prod(num, num → prod(morphism_triple(set(A), A → A), morphism_triple(set(A), A → A)))",
	Equations: []string{
		"∀L L':set(A). ∀n:num. ∀u:(num → permutation(A)). " +
			"    galois_overlap_tuple(L, L', n, u) = " +
			"    (n, " +
			"        λj:num. " +
			"            COND(j ≤ n, " +
			"                (field_etale_morphism(L', L, λx:A. x), " +
			"                    field_etale_morphism(L', " +
			"                        L', " +
			"                        permutation_map(group_tuple_product(permutation_group, u, j)))), " +
			"                junk))",
	},
	Deps: []registry.EntryLike{FieldEtaleMorphismDef},
	Reading: "A tuple of common refinements of degree n of the one-member family of the " +
		"inclusion of L in L': it lives over L', its member is that inclusion at every index, " +
		"and its j-th morphism is the automorphism of L' given by the product of the first j " +
		"entries of u, the identity at j = 0. For L' Galois over L these tuples, u running " +
		"over the n-tuples of the Galois group, are a decomposition of the overlaps of degree " +
		"n: the overlap is a disjoint union of copies of the spectrum of L', one for each u.",
})}

// GaloisCechComparisonDef — A Čech cochain of the cover of L by L' read as a cochain of the Galois group: its values at the components.
var GaloisCechComparisonDef = galoisCechComparisonDefThm{family.Define(registry.DefEntry{
	Name:  "GaloisCechComparisonDef",
	Key:   "prop_7dabee4199e23c66",
	Const: "galois_cech_comparison",
	Type: "field_ops(A) → " +
		"set(A) → " +
		"set(A) → " +
		"D → " +
		"num → " +
		"(prod(num, num → prod(morphism_triple(set(A), A → A), morphism_triple(set(A), A → A))) → D) → " +
		"(num → permutation(A)) → " +
		"D",
	Equations: []string{
		"∀M:field_ops(A). " +
			"∀L L':set(A). " +
			"∀z:D. " +
			"∀n:num. " +
			"∀α:(prod(num, num → prod(morphism_triple(set(A), A → A), morphism_triple(set(A), A → A))) → D). " +
			"∀u:(num → permutation(A)). " +
			"    galois_cech_comparison(M, L, L', z, n, α, u) = " +
			"    COND(u ∈ group_tuples(galois_group(M, L, L'), n), α(galois_overlap_tuple(L, L', n, u)), z)",
	},
	Deps: []registry.EntryLike{GaloisOverlapTupleDef},
	Reading: "One map for each degree n, from functions on tuples of common refinements to " +
		"functions on sequences of automorphisms; z is the zero of the module of sections over L', " +
		"the value off the n-tuples of the Galois group. In the coordinates of group_tuple_product " +
		"it carries the Čech differential to the differential of inhomogeneous cochains, the group " +
		"acting on the sections over L' through the restrictions along its automorphisms.",
})}
