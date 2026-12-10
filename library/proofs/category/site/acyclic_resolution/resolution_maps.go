// resolution_maps.go — maps of resolutions: the identity of a resolution is
// one, and a map of resolutions of one sheaf over its identity keeps the
// comparison.

package acyclic_resolution

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/registry"
)

// ResolutionMapIdentity — the identity of a resolution of a sheaf is a map of
// resolutions over the identity of the sheaf. The identity of each term, a
// sheaf of modules, is a map of sheaves, over each object the identity of a
// cochain complex is a cochain map, and the identities commute with the
// augmentation. The identity of F is a map of sheaves from its modules alone
// (SiteSheafMapIdentityOnModules): as SiteResolutionDef's reading says, F(U)
// is a module only as the source of the linear map ε(U).
var ResolutionMapIdentity = resolutionMapIdentityThm{family.Add(registry.ProofEntry{
	Name: "ResolutionMapIdentity",
	Key:  "prop_686d67d0a7c702db",
	Build: site.SiteResolutionDef.Law("site_resolution_map(R, "+
		"    C, "+
		"    F, "+
		"    res, "+
		"    E, "+
		"    r, "+
		"    ε, "+
		"    F, "+
		"    res, "+
		"    E, "+
		"    r, "+
		"    ε, "+
		"    λW:A. λs:D. s, "+
		"    λj:num. λW:A. λv:H. v)",
		func(a *Argument, resolution Fact) {
			augmentation := site.SheafIsomorphismMap.Read(site.ResolutionAugmentation.Read(resolution))
			complexes := site.ResolutionComplex.Read(resolution)
			a.Show(
				"the identities of F and of E are maps of sheaves, commuting with ε",
				SiteResolutionMapDef.Intro(
					Case(
						"the identity of F is a map of sheaves, each F(U) being the source of the linear map ε(U)",
						By(
							site.SheafMapLinear.Read(augmentation),
							module_homomorphism.HomSource,
							site.SiteSheafMapIdentityOnModules)),
					Case(
						"the identity of E is a map of sheaves of cochain complexes",
						site.SiteSheafComplexMapDef.Intro(
							Case(
								"in each degree the identity of a sheaf of modules",
								By(
									site.SheafComplexTermSheaf.Read(complexes),
									site.ModuleSheafPresheaf,
									site.SiteSheafMapIdentity)),
							Case(
								"and over each object the identity of a cochain complex",
								By(site.SheafComplexCochainComplex.Read(complexes), cochain_complex.CochainMapIdentity)))),
					Case(
						"and it carries the augmentation to itself",
						Basic())))
		}),
})}

// ResolutionMapComparison — for a resolution E of a sheaf F, a map of
// resolutions from E to a second resolution E' of F that is the identity on
// F carries the comparison of E to that of E'. It is a law of the first
// resolution: the right side is E's comparison and c a class of E's
// cohomology, while a law of site_resolution_map could not pin its map of
// sheaves to the identity. Naturality along the map and along the identity
// of E land on the same Godement class, the image under the Godement map of
// the identity of F, and the identity of E fixes every class of its sections.
var ResolutionMapComparison = resolutionMapComparisonThm{family.Add(registry.ProofEntry{
	Name: "ResolutionMapComparison",
	Key:  "prop_3a348a302febdf9a",
	Build: site.SiteResolutionDef.Law(Statement{
		Binders: "∀X:set(I). " +
			"∀P:(I → A → set(Z)). " +
			"∀a:(I → M → Z → Z). " +
			"∀E':(A → complex_ops(B, N)). " +
			"∀r':(num → M → N → N). " +
			"∀ε':(A → D → N). " +
			"∀e:(num → A → H → N). " +
			"∀U:A. " +
			"∀k:num. " +
			"∀c:set(H).",
		Hypotheses: []string{
			"coverage(C, J)",
			"conservative_points(C, J, X, P, a)",
			"module_site_sheaf(R, C, J, F, res)",
			"site_resolution(R, C, J, F, res, E', r', ε')",
			"site_resolution_map(R, C, F, res, E, r, ε, F, res, E', r', ε', λW:A. λs:D. s, e)",
			"U ∈ C.objects",
			"c ∈ cohomology(E(U), k)",
		},
		Conclusion: "«secondComparison»(cohomology_map(E'(U), λj:num. e(j, U), k, c)) = " +
			"«firstComparison»(c)",
		Abbrev: Abbrev{
			{Name: "firstComparison", Text: "sheaf_resolution_comparison(R, " +
				"    C, " +
				"    X, " +
				"    P, " +
				"    a, " +
				"    F, " +
				"    res, " +
				"    E, " +
				"    r, " +
				"    ε, " +
				"    U, " +
				"    k)"},
			{Name: "secondComparison", Text: "sheaf_resolution_comparison(R, " +
				"    C, " +
				"    X, " +
				"    P, " +
				"    a, " +
				"    F, " +
				"    res, " +
				"    E', " +
				"    r', " +
				"    ε', " +
				"    U, " +
				"    k)"},
			{Name: "godementIdentity", Text: "λm:num. " +
				"    godement_complex_map(R, C, X, P, a, F, res, U, λW:A. λs:D. s)"},
		},
	}, func(
		arg *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		J *Expr[Fun[A, Set[Set[M]]]],
		F *Expr[Fun[A, ModuleOps[B, D]]],
		res *Expr[Fun2[M, D, D]],
		E *Expr[Fun[A, ComplexOps[B, H]]],
		r *Expr[Fun3[Nat, M, H, H]],
		ε *Expr[Fun2[A, D, H]],
		first Fact,
		X *Expr[Set[I]],
		P *Expr[Fun2[I, A, Set[Z]]],
		a *Expr[Fun3[I, M, Z, Z]],
		Eʹ *Expr[Fun[A, ComplexOps[B, N]]],
		rʹ *Expr[Fun3[Nat, M, N, N]],
		εʹ *Expr[Fun2[A, D, N]],
		e *Expr[Fun3[Nat, A, H, N]],
		U *Expr[A],
		k *Expr[Nat],
		c *Expr[Set[H]],
		covers, points, sheaf, second, along, object, class Fact,
	) {
		throughE := arg.Have(
			"along e, the comparison of the second resolution meets the Godement map of the identity of F",
			"«secondComparison»(cohomology_map(E'(U), λj:num. e(j, U), k, c)) = "+
				"cohomology_map(«GF», «godementIdentity», k, «firstComparison»(c))",
			By(
				sheaf,
				second,
				along,
				GroupPremises(covers, points, sheaf, first, object, class,
					AcyclicResolutionComparisonNaturality.At[B, A, M, I, Z, D, H, D, N](
						R, C, J, X, P, a, F, res, E, r, ε, U, k, c))))
		throughIdentity := arg.Have(
			"along the identity of the first resolution, so does its own comparison",
			"«firstComparison»(cohomology_map(E(U), λj:num. λv:H. v, k, c)) = "+
				"cohomology_map(«GF», «godementIdentity», k, «firstComparison»(c))",
			By(
				sheaf,
				first,
				ResolutionMapIdentity.Read(first),
				GroupPremises(covers, points, sheaf, first, object, class,
					AcyclicResolutionComparisonNaturality.At[B, A, M, I, Z, D, H, D, H](
						R, C, J, X, P, a, F, res, E, r, ε, U, k, c))))
		arg.Show(
			"and the identity of the first resolution fixes the class c",
			By(
				throughIdentity,
				throughE,
				site.SheafComplexCochainComplex.Read(site.ResolutionComplex.Read(first)),
				object,
				class,
				cochain_complex.CohomologyMapIdentity.At(R, arg.TermAs[ComplexOps[B, H]]("E(U)"), k, c)))
	}),
})}
