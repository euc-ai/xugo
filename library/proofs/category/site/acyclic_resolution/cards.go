package acyclic_resolution

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cohomology_long_exact"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_coefficients"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_complex"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_terms"
	"github.com/euc-ai/xugo/library/proofs/category/site/sheaf_cohomology"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/registry"
)

// AcyclicResolutionComparison — for a resolution E of a sheaf F whose terms
// have no cohomology in positive degrees over U, the comparison is an
// isomorphism from the cohomology of the sections of E over U to the
// cohomology of F over U.
var AcyclicResolutionComparison = acyclicResolutionComparisonThm{family.Add(registry.ProofEntry{
	Name: "AcyclicResolutionComparison",
	Key:  "prop_f0900c78314df844",
	Deps: []registry.EntryLike{
		SheafResolutionComparisonDef,
		cohomology_long_exact.CoconnectingTowerIsomorphism,
		sheaf_cohomology.SheafComplexKernelShortExact,
		site.SiteShortExactReplaceKernel,
		sheaf_cohomology.SheafCohomologyLongExact,
		sheaf_cohomology.GodementZeroSections,
		sheaf_cohomology.GodementZeroSectionsNaturality,
	},
	Build: family.Card(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀J:(A → set(set(M))). " +
			"∀X:set(I). " +
			"∀P:(I → A → set(Z)). " +
			"∀a:(I → M → Z → Z). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀E:(A → complex_ops(B, H)). " +
			"∀r:(num → M → H → H). " +
			"∀ε:(A → D → H). " +
			"∀U:A. " +
			"∀k:num.",
		Hypotheses: []string{
			"coverage(C, J)",
			"conservative_points(C, J, X, P, a)",
			"module_site_sheaf(R, C, J, F, res)",
			"site_resolution(R, C, J, F, res, E, r, ε)",
			"U ∈ C.objects",
			"∀j m:num. 0 < m ⇒ cocycles(«GE»(j), m) = coboundaries(«GE»(j), m)",
		},
		Conclusion: "module_isomorphism(R, " +
			"    cohomology_module(E(U), k), " +
			"    sheaf_cohomology(R, C, X, P, a, F, res, U, k), " +
			"    sheaf_resolution_comparison(R, C, X, P, a, F, res, E, r, ε, U, k))",
	}, "The comparison is CoconnectingTowerIsomorphism's tower on the Godement complexes over U of "+
		"the rows 0 → Z^j → E^j → Z^(j+1) → 0. SheafComplexKernelShortExact makes each row a short "+
		"exact sequence of sheaves, from d ∘ d = 0 and the local exactness; at the foot "+
		"SiteShortExactReplaceKernel puts F in place of Z^0 through ε; SheafCohomologyLongExact turns "+
		"each row into a short exact sequence of Godement complexes over U, and the acyclicity at U is "+
		"the tower's acyclic middles. GodementZeroSections reads the classes of degree 0 over Z^k and "+
		"E^(k-1), godement_section_class, as their sections over U, and GodementZeroSectionsNaturality "+
		"reads the projection as d, so the tower's cokernel is Z^k(U)/dE^(k-1)(U) = H^k(E(U)) and the "+
		"map is an isomorphism for k ≥ 1; the choice of representative is harmless since the tower "+
		"kills the image of the projection. For k = 0 the map is the inverse of ε followed by the "+
		"class of a section, an isomorphism by GodementZeroSections."),
	Reading: "The resolution is site_resolution's, exact in positive degrees only locally. " +
		"The acyclicity is asked over U only, and only of the terms E^j, not of F; it is read " +
		"only for k ≥ 1. If no point lifts to U, conservative points make the empty family " +
		"cover U, every section module over U is one point and both sides are the zero module.",
})}

// AcyclicResolutionComparisonNaturality — the comparison of a resolution
// commutes with a map of resolutions over a map of sheaves, and with the
// restriction along a morphism into U.
var AcyclicResolutionComparisonNaturality = acyclicResolutionComparisonNaturalityThm{family.Add(registry.ProofEntry{
	Name: "AcyclicResolutionComparisonNaturality",
	Key:  "prop_a530bd178b5e2384",
	Deps: []registry.EntryLike{
		SheafResolutionComparisonDef,
		cohomology_long_exact.CoconnectingTowerNaturality,
		cohomology_long_exact.CoLongExactQuotient,
		sheaf_cohomology.SheafComplexKernelShortExact,
		site.SiteShortExactReplaceKernel,
		sheaf_cohomology.SheafCohomologyLongExact,
		sheaf_cohomology.GodementZeroSectionsNaturality,
		godement_coefficients.GodementCoefficientMap,
		godement_complex.GodementDifferentialRestriction,
		godement_terms.GodementUnitRestriction,
	},
	Build: family.Card(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀J:(A → set(set(M))). " +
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
			"∀c:set(H).",
		Hypotheses: []string{
			"coverage(C, J)",
			"conservative_points(C, J, X, P, a)",
			"module_site_sheaf(R, C, J, F, res)",
			"site_resolution(R, C, J, F, res, E, r, ε)",
			"U ∈ C.objects",
			"c ∈ cohomology(E(U), k)",
		},
		Conclusion: "(∀F':(A → module_ops(B, G)). " +
			"∀res':(M → G → G). " +
			"∀E':(A → complex_ops(B, N)). " +
			"∀r':(num → M → N → N). " +
			"∀ε':(A → G → N). " +
			"∀φ:(A → D → G). " +
			"∀e:(num → A → H → N). " +
			"    module_site_sheaf(R, C, J, F', res') ∧ " +
			"    site_resolution(R, C, J, F', res', E', r', ε') ∧ " +
			"    site_resolution_map(R, C, F, res, E, r, ε, F', res', E', r', ε', φ, e) ⇒ " +
			"    sheaf_resolution_comparison(R, " +
			"        C, " +
			"        X, " +
			"        P, " +
			"        a, " +
			"        F', " +
			"        res', " +
			"        E', " +
			"        r', " +
			"        ε', " +
			"        U, " +
			"        k, " +
			"        cohomology_map(E'(U), λj:num. e(j, U), k, c)) = " +
			"    cohomology_map(godement_complex(R, C, X, P, a, F', res', U), " +
			"        λm:num. godement_complex_map(R, C, X, P, a, F', res', U, φ), " +
			"        k, " +
			"        sheaf_resolution_comparison(R, C, X, P, a, F, res, E, r, ε, U, k, c))) ∧ " +
			"(∀V:A. ∀g:M. " +
			"    g ∈ C.morphisms ∧ C.source(g) = V ∧ C.target(g) = U ⇒ " +
			"    sheaf_resolution_comparison(R, " +
			"        C, " +
			"        X, " +
			"        P, " +
			"        a, " +
			"        F, " +
			"        res, " +
			"        E, " +
			"        r, " +
			"        ε, " +
			"        V, " +
			"        k, " +
			"        cohomology_map(E(V), λj:num. r(j, g), k, c)) = " +
			"    cohomology_map(godement_complex(R, C, X, P, a, F, res, V), " +
			"        λm:num. λγ:(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). λq:num. " +
			"            godement_restriction(R, C, X, P, a, F, res, q, g, γ(q)), " +
			"        k, " +
			"        sheaf_resolution_comparison(R, C, X, P, a, F, res, E, r, ε, U, k, c)))",
	}, "Both clauses are CoconnectingTowerNaturality for a map of the towers the comparison runs "+
		"on, with the identification in degree 0. (a): φ and the e(j), restricted to the cocycle "+
		"sheaves, give cochain maps of the Godement complexes over U (GodementCoefficientMap) that "+
		"commute with the rows' inclusions, projections and units, since godement_complex_map carries "+
		"a composite of coefficient maps to the composite of the cochain maps; degree 0 is "+
		"GodementZeroSectionsNaturality with ε' ∘ φ = e(0) ∘ ε. (b): the Godement restriction along g "+
		"is a cochain map from the complexes over U to those over V (GodementDifferentialRestriction) "+
		"commuting with every godement_complex_map, and GodementUnitRestriction carries the class of "+
		"a section over U to the class of its restriction. In both, the comparison does not depend on "+
		"the representative: the tower kills the image of the projection, by CoLongExactQuotient on "+
		"its first connecting map. The functoriality of godement_complex_map under composition and "+
		"the squares of the restriction are lemmas of the route, proved before the two clauses."),
	Reading: "No acyclicity is asked: the comparison is defined, and natural, for any " +
		"resolution with locally exact rows, and it is an isomorphism where " +
		"AcyclicResolutionComparison's acyclicity holds. The map of resolutions e is " +
		"site_resolution_map's, asked at every object, not only over U, since the Godement " +
		"complexes read the sheaves at every object. Clause (b) restricts along any morphism " +
		"g into U, the Godement side by the restriction of the Godement sheaves in each degree.",
})}
