package sheaf_cech_comparison

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cohomology_long_exact"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/category/site/cech/cech_complex"
	"github.com/euc-ai/xugo/library/proofs/category/site/cech/cech_refinement"
	"github.com/euc-ai/xugo/library/proofs/category/site/cech/first_cech"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_coefficients"
	"github.com/euc-ai/xugo/library/proofs/category/site/sheaf_cohomology"
	"github.com/euc-ai/xugo/library/registry"
)

// LerayComparisonRefinement — Leray's comparison commutes with refinement:
// on two covering families of U that satisfy Leray's hypothesis, one refining
// the other, the refinement map followed by the comparison of the finer family
// is the comparison of the coarser; and it is natural in a map of sheaves that
// both satisfy the hypothesis on S.
var LerayComparisonRefinement = lerayComparisonRefinementThm{family.Add(registry.ProofEntry{
	Name: "LerayComparisonRefinement",
	Key:  "prop_eacd9d169fbe4bdd",
	Deps: []registry.EntryLike{
		LerayComparisonDef,
		cohomology_long_exact.CoconnectingTowerNaturality,
		module_homomorphism.CommonKernelPreimageIsomorphism,
		lerayCechTowerOnSections,
		lerayGodementTowerOnSections,
		cech_refinement.CechRefinement,
		first_cech.CechMapRefinement,
		first_cech.CechRefinementAugmentation,
		godement_coefficients.GodementCoefficientMap,
		cech_complex.CechZeroSectionsNaturality,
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
			"∀U:A. " +
			"∀S:set(M). " +
			"∀k:num. " +
			"∀c:set(prod(num, num → prod(M, M)) → D).",
		Hypotheses: []string{
			"decomposable_coverage(C, J)",
			"conservative_points(C, J, X, P, a)",
			"module_site_sheaf(R, C, J, F, res)",
			"U ∈ C.objects",
			"S ∈ J(U)",
			"«acyclicOverlaps»(S)",
			"c ∈ cohomology(site_cech_complex(R, C, F, res, S), k)",
		},
		Conclusion: "(∀S':set(M). ∀ρ:(M → prod(M, M)). " +
			"    S' ∈ J(U) ∧ site_refinement(C, S, S', ρ) ∧ «acyclicOverlaps»(S') ⇒ " +
			"    leray_comparison(R, " +
			"        C, " +
			"        X, " +
			"        P, " +
			"        a, " +
			"        F, " +
			"        res, " +
			"        U, " +
			"        S', " +
			"        k, " +
			"        cohomology_map(site_cech_complex(R, C, F, res, S'), " +
			"            λn:num. site_cech_refinement(C, F, S', ρ), " +
			"            k, " +
			"            c)) = " +
			"    leray_comparison(R, C, X, P, a, F, res, U, S, k, c)) ∧ " +
			"(∀F':(A → module_ops(B, E)). ∀res':(M → E → E). ∀φ:(A → D → E). " +
			"    module_site_sheaf(R, C, J, F', res') ∧ " +
			"    site_sheaf_map(R, C, F, res, F', res', φ) ∧ " +
			"    (∀q:num. ∃N:set(prod(num, num → prod(M, M))). " +
			"        overlap_decomposition(C, S, q, N) ∧ " +
			"        (∀t:prod(num, num → prod(M, M)). ∀n:num. " +
			"            t ∈ N ∧ 0 < n ⇒ " +
			"            cocycles(godement_complex(R, C, X, P, a, F', res', overlap_source(C, t)), n) = " +
			"            coboundaries(godement_complex(R, C, X, P, a, F', res', overlap_source(C, t)), " +
			"                n))) ⇒ " +
			"    leray_comparison(R, " +
			"        C, " +
			"        X, " +
			"        P, " +
			"        a, " +
			"        F', " +
			"        res', " +
			"        U, " +
			"        S, " +
			"        k, " +
			"        cohomology_map(site_cech_complex(R, C, F', res', S), " +
			"            λn:num. site_cech_map(C, F', S, φ), " +
			"            k, " +
			"            c)) = " +
			"    cohomology_map(godement_complex(R, C, X, P, a, F', res', U), " +
			"        λm:num. godement_complex_map(R, C, X, P, a, F', res', U, φ), " +
			"        k, " +
			"        leray_comparison(R, C, X, P, a, F, res, U, S, k, c)))",
	},
		"Both clauses are CoconnectingTowerNaturality for a map of the Čech towers, then "+
			"CommonKernelPreimageIsomorphism on the towers read on sections (lerayCechTowerOnSections "+
			"on S and on S', lerayGodementTowerOnSections over U), whose second conjunct makes the "+
			"comparison independent of the chosen section: the Godement tower takes every preimage of "+
			"a class under the Čech tower to one value. (a): the refinement maps site_cech_refinement "+
			"of the Čech complexes of F, Z^j and G^j (cochain maps by CechRefinement) commute with the "+
			"rows' site_cech_map inclusions, projections and units (first_cech.CechMapRefinement) and "+
			"carry the augmentation of a section on S to its augmentation on S' "+
			"(first_cech.CechRefinementAugmentation); so the Čech tower on S' after the refinement of "+
			"the degree-0 class of a section s of Z^k over U is the refinement of the Čech tower on S, "+
			"and the Godement tower, which does not see the cover, is unchanged. (b): φ induces maps "+
			"of the Godement resolutions of F and F', hence of their cycle sheaves; site_cech_map of "+
			"those maps a Čech tower on S, and godement_complex_map (GodementCoefficientMap) a "+
			"Godement tower over U, with cech_complex.CechZeroSectionsNaturality and its Godement twin "+
			"sheaf_cohomology.GodementZeroSectionsNaturality in degree 0. The fill also proves that a "+
			"map of sheaves acts on the Godement terms commuting with the Godement differentials."),
	Reading: "Both covering families of (a) satisfy Leray's hypothesis for F, and both sheaves " +
		"of (b) satisfy it on S: the comparison chooses a section in its definition, and the " +
		"choice is immaterial only under the hypothesis. The refinement map goes from the Čech " +
		"complex of S to that of S', as CechRefinement's cochain map does; by its homotopy clause " +
		"any two refinements give the same map on cohomology, so the equation does not depend on ρ.",
})}
