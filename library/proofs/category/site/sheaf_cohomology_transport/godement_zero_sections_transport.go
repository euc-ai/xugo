package sheaf_cohomology_transport

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/chain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/category/category"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_complex"
	"github.com/euc-ai/xugo/library/proofs/category/site/sheaf_cohomology"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/category/site/site_isomorphism"
	"github.com/euc-ai/xugo/library/proofs/category/site/site_points"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/registry"
)

// GodementZeroSectionsTransport — the identification of degree-zero Godement
// cohomology with sections (GodementZeroSections) commutes with transport: an
// isomorphism of sites carrying the points and the sheaf sends the class of a
// section s to the class of θ(U, s). The transport is a cochain map carrying
// the augmentation of s to the augmentation of θ(U, s), and a cochain map acts
// on the classes of zero cocycles through their representatives.
var GodementZeroSectionsTransport = godementZeroSectionsTransportThm{family.Add(registry.ProofEntry{
	Name: "GodementZeroSectionsTransport",
	Key:  "prop_744ad2e0fa6c10bb",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀J:(A → set(set(M))). " +
			"∀X:set(I). " +
			"∀P:(I → A → set(Z)). " +
			"∀a:(I → M → Z → Z). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀C':category_ops(A, M). " +
			"∀J':(A → set(set(M))). " +
			"∀X':set(I). " +
			"∀P':(I → A → set(Z)). " +
			"∀a':(I → M → Z → Z). " +
			"∀F':(A → module_ops(B, E)). " +
			"∀res':(M → E → E). " +
			"∀Θ:functor_ops(A, M, A, M). " +
			"∀θ:(A → D → E). " +
			"∀β:(I → I). " +
			"∀μ:(I → A → Z → Z). " +
			"∀U:A. " +
			"∀s:D.",
		Hypotheses: []string{
			"coverage(C, J)",
			"conservative_points(C, J, X, P, a)",
			"module_site_sheaf(R, C, J, F, res)",
			"«siteTransport»",
			"«pointTransport»",
			"U ∈ C.objects",
			"s ∈ F(U).carrier",
		},
		Conclusion: "cohomology_map(«complexImage», λm:num. «cochainTransport»(U), 0, «comparison»(s)) = " +
			"«targetComparison»(θ(U, s))",
		Abbrev: Abbrev{
			{Name: "complex", Text: "godement_complex(R, C, X, P, a, F, res, U)"},
			{Name: "complexImage", Text: "godement_complex(R, C', X', P', a', F', res', Θ.obj(U))"},
			{Name: "unit", Text: "λt:D. λm:num. " +
				"    COND(m = 0, " +
				"        godement_unit(R, C, X, P, a, F, res, U, t), " +
				"        godement_module(R, C, X, P, a, F, res, m, U).zero)"},
			{Name: "targetUnit", Text: "λt:E. λm:num. " +
				"    COND(m = 0, " +
				"        godement_unit(R, C', X', P', a', F', res', Θ.obj(U), t), " +
				"        godement_module(R, C', X', P', a', F', res', m, Θ.obj(U)).zero)"},
			{Name: "comparison", Text: "coset_map(«complex».add, coboundaries(«complex», 0)) ∘ «unit»"},
			{Name: "targetComparison", Text: "coset_map(«complexImage».add, " +
				"    coboundaries(«complexImage», 0)) ∘ " +
				"«targetUnit»"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		J *Arrow2[A, Set[M], Bool],
		X *Expr[Set[I]],
		P *Expr[Fun3[I, A, Z, Bool]],
		a *Expr[Fun3[I, M, Z, Z]],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		C2 *Expr[CategoryOps[A, M]],
		J2 *Arrow2[A, Set[M], Bool],
		X2 *Expr[Set[I]],
		P2 *Expr[Fun3[I, A, Z, Bool]],
		a2 *Expr[Fun3[I, M, Z, Z]],
		F2 *Arrow[A, ModuleOps[B, E]],
		r2 *Arrow2[M, E, E],
		Θ *Expr[FunctorOps[A, M, A, M]],
		θ *Arrow2[A, D, E],
		β *Arrow[I, I],
		μ *Expr[Fun3[I, A, Z, Z]],
		U *Expr[A],
		s *Expr[D],
		coverage, points, sheaf, transport, pointsTransport, obj, carrier Fact,
	) {
		eachPoint := b.Have(
			"each index of the family is a point",
			"«sitePoints»",
			By(points, site_points.ConservativePointsArePoints))
		presheaf := b.Have(
			"the source sheaf is a module presheaf",
			"module_site_presheaf(R, C, F, res)",
			By(b.Unfolded(sheaf, site.ModuleSiteSheafDef)))
		sites := site_isomorphism.SiteTransportSites.Read(transport)
		targetCoverage := b.Have(
			"the transported coverage is a coverage",
			"coverage(C', J')",
			By(coverage, sites, site_isomorphism.IsomorphismOfSitesCoverage))
		targetPoints := b.Have(
			"each transported index is a point of the target site",
			"«targetSitePoints»",
			By(coverage, eachPoint, sites, pointsTransport, site_isomorphism.SitePointsTransportPoints))
		targetPresheaf := b.Have(
			"the transported sheaf is a module presheaf",
			"module_site_presheaf(R, C', F', res')",
			By(presheaf, transport, site_isomorphism.TransportTargetPresheaf))
		functor := category.IsomorphismOfCategoriesFunctor.Read(
			site_isomorphism.IsomorphismOfSitesCategories.Read(sites))
		targetObject := b.Have(
			"the image of U is a target object",
			"Θ.obj(U) ∈ C'.objects",
			By(obj, category.FunctorObjectImage.Read(functor).AsFact().At(U)))
		Q := b.TermAs[chain_complex.ComplexOps[B, cochainTreeFamily]]("«complex»")
		image := b.TermAs[chain_complex.ComplexOps[B, Fun[Nat, Set[Fun[liftPath, Prod[A, Prod[Z, E]]]]]]](
			"«complexImage»")
		source := b.Have(
			"the source sections form a Godement complex",
			"cochain_complex(R, «complex»)",
			By(
				coverage,
				eachPoint,
				presheaf,
				obj,
				At(godement_complex.GodementComplexes, R, C, J, X, P, a, F, res, U)))
		target := b.Have(
			"the transported sections form a Godement complex",
			"cochain_complex(R, «complexImage»)",
			By(
				targetCoverage,
				targetPoints,
				targetPresheaf,
				targetObject,
				At(godement_complex.GodementComplexes, R, C2, J2, X2, P2, a2, F2, r2, b.TermAs[A]("Θ.obj(U)"))))
		forward := b.Conjuncts(
			GroupPremises(
				transport,
				pointsTransport,
				obj,
				coverage,
				eachPoint,
				presheaf,
				At(
					godementTransportForwardResolution,
					R,
					C,
					J,
					X,
					P,
					a,
					F,
					res,
					C2,
					J2,
					X2,
					P2,
					a2,
					F2,
					r2,
					Θ,
					θ,
					β,
					μ,
					U)),
			"the transport is a cochain map",
			"the transport carries each augmentation to the augmentation of the image")
		augmentation := b.Have(
			"the augmentation is linear into the zero cocycles",
			"module_homomorphism(R, "+
				"    F(U), "+
				"    restrict_module(complex_module(«complex», 0), cocycles(«complex», 0)), "+
				"    «unit»)",
			By(
				coverage,
				points,
				sheaf,
				obj,
				At(sheaf_cohomology.GodementZeroAugmentation, R, C, J, X, P, a, F, res, U),
				module_homomorphism.ModuleIsomorphismDef))
		cycleCarrier := b.Have(
			"the carrier of the restricted module is the set of zero cocycles",
			"restrict_module(complex_module(«complex», 0), cocycles(«complex», 0)).carrier = "+
				"cocycles(«complex», 0)",
			Simp(Fwd(module_record.RestrictModuleDef), Fwd(module_record.ModCarrierDef)),
			Basic())
		isCycle := b.Have(
			"the augmentation of s is a zero cocycle",
			"«unit»(s) ∈ cocycles(«complex», 0)",
			By(carrier, cycleCarrier, module_homomorphism.HomIn.Read(augmentation).AsFact().At(s)))
		transportMaps := b.TermAs[Fun2[Nat, cochainTreeFamily, Fun[Nat, Set[Fun[liftPath, Prod[A, Prod[Z, E]]]]]]](
			"λn:num. «cochainTransport»(U)")
		class := b.Have(
			"transporting the class of the augmentation gives the class of its image",
			"cohomology_map(«complexImage», "+
				"    λn:num. «cochainTransport»(U), "+
				"    0, "+
				"    coset_map(«complex».add, coboundaries(«complex», 0), «unit»(s))) = "+
				"coset_map(«complexImage».add, coboundaries(«complexImage», 0), «cochainTransport»(U, «unit»(s)))",
			By(
				source,
				target,
				forward[0],
				isCycle,
				At(
					sheaf_cohomology.CohomologyZeroCocycleNaturality,
					R,
					Q,
					image,
					transportMaps,
					b.TermAs[cochainTreeFamily]("«unit»(s)"))))
		b.Show(
			"the transport carries the augmentation of s to that of θ(U, s)",
			Simp(Fwd(functions.ComposeApply)),
			By(class, forward[1].At(s), carrier))
	}),
})}
