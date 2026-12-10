// definitions.go — a map of resolutions over a map of the sheaves they
// resolve, and the map from the cohomology of the sections of a resolution
// to the Godement cohomology of the sheaf it resolves.

package acyclic_resolution

import (
	. "github.com/euc-ai/xugo/library/authoring"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/module/chain_complex"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/module/cohomology_long_exact"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	_ "github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_coefficients"
	_ "github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_complex"
	_ "github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_terms"
	_ "github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_trees"
	_ "github.com/euc-ai/xugo/library/proofs/category/site/site"
	_ "github.com/euc-ai/xugo/library/proofs/category/site/site_points"
	_ "github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/registry"
)

// SiteResolutionMapDef — `site_resolution_map(R, C, F, res, E, r, ε, F', res',
// E', r', ε', φ, e)`: e is a map from the resolution E of F to the resolution
// E' of F' over the map of sheaves φ.
var SiteResolutionMapDef = siteResolutionMapDefThm{family.DefineStructure(registry.DefEntry{
	Name:    "SiteResolutionMapDef",
	Key:     "prop_4c6eb2a566394cf0",
	Const:   "site_resolution_map",
	Subject: "e",
	Type: "ring_ops(B) → " +
		"category_ops(A, M) → " +
		"(A → module_ops(B, D)) → " +
		"(M → D → D) → " +
		"(A → complex_ops(B, H)) → " +
		"(num → M → H → H) → " +
		"(A → D → H) → " +
		"(A → module_ops(B, G)) → " +
		"(M → G → G) → " +
		"(A → complex_ops(B, N)) → " +
		"(num → M → N → N) → " +
		"(A → G → N) → " +
		"(A → D → G) → " +
		"(num → A → H → N) → " +
		"bool",
	Equations: []string{
		"∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀E:(A → complex_ops(B, H)). " +
			"∀r:(num → M → H → H). " +
			"∀ε:(A → D → H). " +
			"∀F':(A → module_ops(B, G)). " +
			"∀res':(M → G → G). " +
			"∀E':(A → complex_ops(B, N)). " +
			"∀r':(num → M → N → N). " +
			"∀ε':(A → G → N). " +
			"∀φ:(A → D → G). " +
			"∀e:(num → A → H → N). " +
			"    site_resolution_map(R, C, F, res, E, r, ε, F', res', E', r', ε', φ, e) ⇔ " +
			"    site_sheaf_map(R, C, F, res, F', res', φ) ∧ " +
			"    site_sheaf_complex_map(R, C, E, r, E', r', e) ∧ " +
			"    (∀W:A. ∀s:D. W ∈ C.objects ∧ s ∈ F(W).carrier ⇒ e(0, W, ε(W, s)) = ε'(W, φ(W, s)))",
	},
	Reading: "φ is a map of the sheaves the two complexes resolve, and e a " +
		"map of the sheaves of complexes over it, carrying the first augmentation " +
		"to the second along φ. That E and E' are resolutions is not part of it; " +
		"a statement about a map of resolutions asks site_resolution of both.",
})}

// ResolutionMapOverSheafMap — a map of resolutions lies over a map of the
// sheaves they resolve.
var ResolutionMapOverSheafMap = resolutionMapOverSheafMapThm{family.Add(registry.ProofEntry{
	Name:  "ResolutionMapOverSheafMap",
	Key:   "prop_91c1e2da8bc986c9",
	Build: SiteResolutionMapDef.Axiom("site_sheaf_map(R, C, F, res, F', res', φ)"),
})}

// ResolutionMapComplexMap — a map of resolutions is a map of the sheaves of
// cochain complexes.
var ResolutionMapComplexMap = resolutionMapComplexMapThm{family.Add(registry.ProofEntry{
	Name:  "ResolutionMapComplexMap",
	Key:   "prop_71fdbb7cd92cb8f3",
	Build: SiteResolutionMapDef.Axiom("site_sheaf_complex_map(R, C, E, r, E', r', e)"),
})}

// ResolutionMapAugmentation — a map of resolutions carries the first
// augmentation of a section to the second augmentation of its image.
var ResolutionMapAugmentation = resolutionMapAugmentationThm{family.Add(registry.ProofEntry{
	Name: "ResolutionMapAugmentation",
	Key:  "prop_de28a52e795b8b12",
	Build: SiteResolutionMapDef.Axiom(Statement{
		Binders:    "∀W:A. ∀s:D.",
		Hypotheses: []string{"W ∈ C.objects", "s ∈ F(W).carrier"},
		Conclusion: "e(0, W, ε(W, s)) = ε'(W, φ(W, s))",
	}),
})}

// SheafResolutionComparisonDef — `sheaf_resolution_comparison(R, C, X, P, a, F,
// res, E, r, ε, U, k)`: the map from the degree-k cohomology of the sections
// of the resolution E of F over U to the degree-k Godement cohomology of F.
var SheafResolutionComparisonDef = sheafResolutionComparisonDefThm{family.Define(registry.DefEntry{
	Name:  "SheafResolutionComparisonDef",
	Key:   "prop_abd1ba039a1112db",
	Const: "sheaf_resolution_comparison",
	Type: "ring_ops(B) → " +
		"category_ops(A, M) → " +
		"set(I) → " +
		"(I → A → set(Z)) → " +
		"(I → M → Z → Z) → " +
		"(A → module_ops(B, D)) → " +
		"(M → D → D) → " +
		"(A → complex_ops(B, H)) → " +
		"(num → M → H → H) → " +
		"(A → D → H) → " +
		"A → " +
		"num → " +
		"set(H) → " +
		"set(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))))",
	Equations: []string{
		"∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀X:set(I). " +
			"∀P:(I → A → set(Z)). " +
			"∀a:(I → M → Z → Z). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀E:(A → complex_ops(B, H)). " +
			"∀r:(num → M → H → H). " +
			"∀ε:(A → D → H). " +
			"∀U:A. " +
			"∀k:num. " +
			"    sheaf_resolution_comparison(R, C, X, P, a, F, res, E, r, ε, U, k) = " +
			"    COND(k = 0, " +
			"        λc:set(H). «sectionClass»(inverse_on(F(U).carrier, ε(U), εv:H. v ∈ c)), " +
			"        λc:set(H). " +
			"            coconnecting_tower(«GF», " +
			"                «GZ», " +
			"                «GE», " +
			"                «resInclusion», " +
			"                «resProjection», " +
			"                «resUnit», " +
			"                k - 1, " +
			"                0, " +
			"                «cycleClass»(k, εv:H. v ∈ c)))",
	},
	Reading: "A class of degree k ≥ 1 is a coset of the coboundaries inside the " +
		"cocycles of E(U); a representative is a section of the cocycle sheaf of degree k, " +
		"its germs give a class of degree 0 over that sheaf's Godement resolution, and the " +
		"k connecting maps of the rows 0 → Z^j → E^j → Z^(j+1) → 0, the last one across the " +
		"foot where ε puts F in place of Z^0, carry it to degree k over F. In degree 0 the " +
		"class is one cocycle, which ε identifies with a section of F. No hypothesis is " +
		"read: that the value does not depend on the representative is what site_resolution " +
		"gives, and that the map is an isomorphism is what the acyclicity of the terms adds.",
})}
