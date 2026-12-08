package field_etale_cohomology

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/galois_cohomology"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/chain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cohomology_long_exact"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/category/category"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_acyclic"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_complex"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_germ_families"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_terms"
	"github.com/euc-ai/xugo/library/proofs/category/site/sheaf_cohomology"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/category/site/site_points"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/field_etale_site"
	"github.com/euc-ai/xugo/library/registry"
)

// FieldSiteCohomology — The cohomology of a sheaf on the étale site of a field over an object E is the Galois cohomology of E with values in the stalk of the sheaf at the point of the site.
var FieldSiteCohomology = fieldSiteCohomologyThm{family.Add(registry.ProofEntry{
	Name: "FieldSiteCohomology",
	Key:  "prop_946e47402480b638",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). " +
			"∀K:set(A). " +
			"∀R:ring_ops(B). " +
			"∀F:(set(A) → module_ops(B, D)). " +
			"∀res:(morphism_triple(set(A), A → A) → D → D). " +
			"∀X:set(I). " +
			"∀E:set(A). " +
			"∀n:num.",
		Hypotheses: []string{
			"algebraically_closed_field(M)",
			"subfield(M, K)",
			"module_site_sheaf(R, field_etale_site(M, K), field_etale_coverage(M, K), F, res)",
			"¬(X = ∅)",
			"E ∈ field_etale_site(M, K).objects",
		},
		Conclusion: "group_module(R, " +
			"    galois_group(M, E, separable_closure(M, E)), " +
			"    «stalk», " +
			"    site_stalk_action(field_etale_lift_action)) ∧ " +
			"module_isomorphic(R, " +
			"    sheaf_cohomology(R, " +
			"        field_etale_site(M, K), " +
			"        X, " +
			"        λi:I. field_etale_lifts(M, K), " +
			"        λi:I. field_etale_push, " +
			"        F, " +
			"        res, " +
			"        E, " +
			"        n), " +
			"    galois_cohomology(R, M, E, «stalk», site_stalk_action(field_etale_lift_action), n))",
		Abbrev: Abbrev{
			{Name: "stalk", Text: "site_stalk(field_etale_site(M, K), " +
				"    field_etale_lifts(M, K), " +
				"    field_etale_push, " +
				"    F, " +
				"    res)"},
		},
	}, func(
		b *Argument,
		ambient field.FieldFact[on.M],
		K *Expr[Set[A]],
		R *Expr[RingOps[B]],
		F *Arrow[Set[A], ModuleOps[B, D]],
		res *Arrow2[fieldEtaleArrow, D, D],
		X *Expr[Set[I]],
		E *Expr[Set[A]],
		n *Expr[Nat],
		closed, base, sheaf, nonempty, obj Fact,
	) {
		M := b.TermAs[FieldOps[A]]("M")
		C := b.TermAs[category.CategoryOps[Set[A], fieldEtaleArrow]]("field_etale_site(M,K)")
		J := b.TermAs[Fun2[Set[A], Set[fieldEtaleArrow], Bool]]("field_etale_coverage(M,K)")
		presheaf := b.Have(
			"the coefficient sheaf is a module presheaf",
			"module_site_presheaf(R,field_etale_site(M,K),F,res)",
			By(sheaf, site.ModuleSiteSheafDef.At(R, C, J, F, res)))
		b.Show(
			"the stalk is a Galois module and the cohomology modules agree",
			SplitConj(
				Case(
					"the action on the stalk is linear",
					By(ambient, closed, base, presheaf, obj, At(fieldEtaleStalkGroupModule, M, K, R, F, res, E))),
				Case(
					"compare the cohomology modules",
					Derive(func(c *Argument) {
						c.Cases(c.Term("n=0"))
						c.When(
							"in degree zero both are the sections over E",
							func(d *Argument, equal Fact) {
								type Tree = Fun[Prod[Nat, Fun[Nat, Prod[I, Fun[A, A]]]], fieldStalkTriple]
								type GodementCochain = Fun[Nat, Set[Tree]]
								type GaloisCochain = Fun[Fun[Nat, Permutation[A]], fieldStalkValue]
								P := d.TermAs[Fun3[I, Set[A], Fun[A, A], Bool]]("λi:I. field_etale_lifts(M, K)")
								push := d.TermAs[Fun3[I, fieldEtaleArrow, Fun[A, A], Fun[A, A]]]("λi:I. field_etale_push")
								fibre := d.TermAs[ModuleOps[B, D]]("F(E)")
								godement := d.TermAs[ModuleOps[B, Set[GodementCochain]]](
									"sheaf_cohomology(R, " +
										"    field_etale_site(M, K), " +
										"    X, " +
										"    λi:I. field_etale_lifts(M, K), " +
										"    λi:I. field_etale_push, " +
										"    F, " +
										"    res, " +
										"    E, " +
										"    0)")
								galois := d.TermAs[ModuleOps[B, Set[GaloisCochain]]](
									"galois_cohomology(R, M, E, «stalk», site_stalk_action(field_etale_lift_action), 0)")
								coverage := d.Have(
									"the nonempty families are a coverage",
									"coverage(field_etale_site(M, K), field_etale_coverage(M, K))",
									By(ambient, closed, base, At(field_etale_site.FieldEtaleCoverageOn, M, K)))
								points := d.Have(
									"the repeated point is conservative",
									"conservative_points(field_etale_site(M, K), "+
										"    field_etale_coverage(M, K), "+
										"    X, "+
										"    λi:I. field_etale_lifts(M, K), "+
										"    λi:I. field_etale_push)",
									By(ambient, closed, base, nonempty, field_etale_site.FieldEtaleSite.Read(ambient).At(K)))
								sheafZero := d.Have(
									"the sections over E are the sheaf cohomology in degree zero",
									"module_isomorphic(R, "+
										"    F(E), "+
										"    sheaf_cohomology(R, "+
										"        field_etale_site(M, K), "+
										"        X, "+
										"        λi:I. field_etale_lifts(M, K), "+
										"        λi:I. field_etale_push, "+
										"        F, "+
										"        res, "+
										"        E, "+
										"        0))",
									Simp(Fwd(sheaf_cohomology.SheafCohomologyDef)),
									By(
										coverage,
										points,
										sheaf,
										obj,
										At(sheaf_cohomology.GodementZeroSections, R, C, J, X, P, push, F, res, E),
										module_homomorphism.IsomorphicOfIsomorphism))
								galoisZero := d.Have(
									"the sections over E are the Galois cohomology in degree zero",
									"module_isomorphic(R, "+
										"    F(E), "+
										"    galois_cohomology(R, M, E, «stalk», site_stalk_action(field_etale_lift_action), 0))",
									Simp(Fwd(galois_cohomology.GaloisCohomologyDef)),
									By(
										ambient,
										closed,
										base,
										sheaf,
										obj,
										At(fieldEtaleAbsoluteZeroSections, M, K, R, F, res, E),
										module_homomorphism.IsomorphicOfIsomorphism))
								d.Show(
									"both are isomorphic to the sections over E",
									equal.Rw(),
									By(
										sheafZero,
										galoisZero,
										At(module_homomorphism.IsomorphicSym, R, fibre, godement),
										module_homomorphism.IsomorphicTrans.At(R, godement, fibre, galois)))
							})
						c.Otherwise(
							"positive degrees compare by dimension shifting",
							func(d *Argument, nonzero Fact) {
								k, equal := d.ObtainAs[Nat](
									"write the positive degree as a successor",
									"∃k:num. n=k+1",
									Derive(func(e *Argument) {
										e.Take(e.TermAs[Nat]("n-1"))
										e.Show(
											"subtract one from n to obtain its predecessor",
											ByArith(nonzero))
									}))
								d.Show(
									"apply the positive-degree comparison",
									equal.Rw(),
									Simp(Fwd(sheaf_cohomology.SheafCohomologyDef)),
									By(
										ambient,
										closed,
										base,
										sheaf,
										nonempty,
										obj,
										At(fieldSiteCohomologyPositive, M, K, R, F, res, X, E, k)))
							})
					})),
			))
	}),
	Reading: "The site is that of K and E is any of its objects, K itself for the " +
		"cohomology of the site; the group is that of the separable closure over E, the " +
		"separable closure of E being that of K. The point may be repeated: X is any nonempty " +
		"index set, each index naming the same embeddings, as the Godement resolution along " +
		"it requires. Galois cohomology is that of the cochains that factor through a finite " +
		"Galois level. An isomorphism is asserted to exist in each degree; it is not named.",
})}

// fieldEtaleFirstCohomologyShortExact — along a short exact sequence of sheaves
// whose middle term has no first cohomology in either theory, the first sheaf
// and Galois cohomology of the first term are both the cokernel of the map of
// sections over E, hence isomorphic.
var fieldEtaleFirstCohomologyShortExact = fieldEtaleFirstCohomologyShortExactThm{family.Add(registry.ProofEntry{
	Name: "fieldEtaleFirstCohomologyShortExact", Key: "prop_782a16ab1508a8f9",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). " +
			"∀K:set(A). " +
			"∀R:ring_ops(B). " +
			"∀F:(set(A) → module_ops(B, D)). " +
			"∀res:(morphism_triple(set(A), A → A) → D → D). " +
			"∀G:(set(A) → module_ops(B, E)). " +
			"∀rest:(morphism_triple(set(A), A → A) → E → E). " +
			"∀T:(set(A) → module_ops(B, I)). " +
			"∀rt:(morphism_triple(set(A), A → A) → I → I). " +
			"∀f:(set(A) → D → E). " +
			"∀p:(set(A) → E → I). " +
			"∀X:set(H). " +
			"∀E:set(A).",
		Hypotheses: []string{
			"algebraically_closed_field(M)",
			"subfield(M,K)",
			"«shortExact»",
			"¬(X=∅)",
			"E∈field_etale_site(M, K).objects",
			"cocycles(«middleS»,1)=coboundaries(«middleS»,1)",
			"cocycles(«targetAbsolute»,1)=coboundaries(«targetAbsolute»,1)",
		},
		Conclusion: "module_isomorphic(R,cohomology_module(«leftS»,1),cohomology_module( " +
			"        «sourceAbsolute»,1))",
		Abbrev: Abbrev{
			{Name: "map", Text: "site_stalk_map(field_etale_site(M, K), " +
				"    field_etale_lifts(M, K), " +
				"    field_etale_push, " +
				"    λU:set(A). G(U).carrier, " +
				"    rest, " +
				"    f)"},
			{Name: "cochains", Text: "λn:num. " +
				"λc:((num → permutation(A)) → set(prod(set(A), prod(A → A, D)))). " +
				"λt:(num → permutation(A)). " +
				"    «map»(c(t))"},
			{Name: "pointsLifts", Text: "λx:H. field_etale_lifts(M, K)"},
			{Name: "pointsPush", Text: "λx:H. field_etale_push"},
			{Name: "inclusionS", Text: "λn:num. " +
				"    godement_complex_map(R,field_etale_site(M, K),X,«pointsLifts»,«pointsPush»,G,rest,E,f)"},
			{Name: "leftS", Text: "godement_complex( " +
				"    R,field_etale_site(M, K),X,«pointsLifts»,«pointsPush»,F,res,E)"},
			{Name: "middleS", Text: "godement_complex( " +
				"    R,field_etale_site(M, K),X,«pointsLifts»,«pointsPush»,G,rest,E)"},
			{Name: "targetStalk", Text: "site_stalk(field_etale_site(M, K), " +
				"    field_etale_lifts(M, K), " +
				"    field_etale_push, " +
				"    G, " +
				"    rest)"},
			{Name: "targetAbsolute", Text: "galois_cochain_complex(R, " +
				"    M, " +
				"    E, " +
				"    «targetStalk», " +
				"    site_stalk_action(field_etale_lift_action))"},
			{Name: "abs", Text: "galois_group(M, E, separable_closure(M, E))"},
			{Name: "middleEval", Text: "λc:((num → permutation(A)) → set(prod(set(A), prod(A → A, E)))). " +
				"    c(λj:num. «abs».one)"},
			{Name: "targetGerm", Text: "site_germ(field_etale_site(M, K), " +
				"    field_etale_lifts(M, K), " +
				"    field_etale_push, " +
				"    λU:set(A). G(U).carrier, " +
				"    rest)"},
			{Name: "middleGerm", Text: "«targetGerm»(E,normalize_on(E,junk,λx:A. x))"},
			{Name: "middleSectionA", Text: "inverse_on( " +
				"    cohomology_module(«targetAbsolute»,0).carrier,induced_map(«middleEval»)) ∘ " +
				"«middleGerm»"},
			{Name: "middleUnit", Text: "λs:E. λm:num. " +
				"    COND( " +
				"        m=0,godement_unit(R,field_etale_site(M, K),X,«pointsLifts»,«pointsPush»,G,rest,E,s),godement_module( " +
				"            R,field_etale_site(M, K),X,«pointsLifts»,«pointsPush»,G,rest,m,E).zero)"},
			{Name: "middleSectionS", Text: "coset_map(«middleS».add,coboundaries(«middleS»,0)) ∘ «middleUnit»"},
			{Name: "project", Text: "site_stalk_map(field_etale_site(M, K), " +
				"    field_etale_lifts(M, K), " +
				"    field_etale_push, " +
				"    λU:set(A). T(U).carrier, " +
				"    rt, " +
				"    p)"},
			{Name: "projection", Text: "λn:num. " +
				"λc:((num → permutation(A)) → set(prod(set(A), prod(A → A, E)))). " +
				"λt:(num → permutation(A)). " +
				"    «project»(c(t))"},
			{Name: "projectionS", Text: "λn:num. " +
				"    godement_complex_map(R,field_etale_site(M, K),X,«pointsLifts»,«pointsPush»,T,rt,E,p)"},
			{Name: "rightS", Text: "godement_complex( " +
				"    R,field_etale_site(M, K),X,«pointsLifts»,«pointsPush»,T,rt,E)"},
			{Name: "thirdStalk", Text: "site_stalk(field_etale_site(M, K), " +
				"    field_etale_lifts(M, K), " +
				"    field_etale_push, " +
				"    T, " +
				"    rt)"},
			{Name: "thirdAbsolute", Text: "galois_cochain_complex(R, " +
				"    M, " +
				"    E, " +
				"    «thirdStalk», " +
				"    site_stalk_action(field_etale_lift_action))"},
			{Name: "rightEval", Text: "λc:((num → permutation(A)) → set(prod(set(A),prod(A → A,I)))). " +
				"    c(λj:num. «abs».one)"},
			{Name: "thirdGerm", Text: "site_germ( " +
				"    field_etale_site(M, K),field_etale_lifts(M, K),field_etale_push,λW:set(A). T(W).carrier,rt,E,normalize_on(E,junk,λx:A. x))"},
			{Name: "rightSectionA", Text: "inverse_on( " +
				"    cohomology_module(«thirdAbsolute»,0).carrier,induced_map(«rightEval»)) ∘ " +
				"«thirdGerm»"},
			{Name: "rightUnit", Text: "λs:I. λm:num. " +
				"    COND( " +
				"        m=0,godement_unit(R,field_etale_site(M, K),X,«pointsLifts»,«pointsPush»,T,rt,E,s),godement_module( " +
				"            R,field_etale_site(M, K),X,«pointsLifts»,«pointsPush»,T,rt,m,E).zero)"},
			{Name: "rightSectionS", Text: "coset_map(«rightS».add,coboundaries(«rightS»,0)) ∘ «rightUnit»"},
			{Name: "sectionQuot", Text: "quotient_module(T(E),image(p(E),G(E).carrier))"},
			{Name: "shortExact", Text: "site_short_exact(R, " +
				"    field_etale_site(M, K), " +
				"    field_etale_coverage(M, K), " +
				"    F, " +
				"    res, " +
				"    G, " +
				"    rest, " +
				"    T, " +
				"    rt, " +
				"    f, " +
				"    p)"},
			{Name: "stalk", Text: "site_stalk(field_etale_site(M, K), " +
				"    field_etale_lifts(M, K), " +
				"    field_etale_push, " +
				"    F, " +
				"    res)"},
			{Name: "sourceAbsolute", Text: "galois_cochain_complex(R, " +
				"    M, " +
				"    E, " +
				"    «stalk», " +
				"    site_stalk_action(field_etale_lift_action))"},
		},
	}, func(
		a *Argument,
		ambient field.FieldFact[on.M],
		K *Expr[Set[A]],
		R *Expr[RingOps[B]],
		F *Arrow[Set[A], ModuleOps[B, D]],
		res *Arrow2[fieldEtaleArrow, D, D],
		G *Arrow[Set[A], ModuleOps[B, targetSection]],
		rest *Arrow2[fieldEtaleArrow, targetSection, targetSection],
		T *Arrow[Set[A], ModuleOps[B, I]],
		rt *Arrow2[fieldEtaleArrow, I, I],
		f *Arrow2[Set[A], D, targetSection],
		p *Arrow2[Set[A], targetSection, I],
		X *Expr[Set[site.H]],
		E *Expr[Set[A]],
		closed, base, exact, nonempty, obj, sheafAcyclic, absAcyclic Fact,
	) {
		type TreeContext = Prod[Nat, Fun[Nat, Prod[site.H, Fun[A, A]]]]
		type S1 = Fun[Nat, Set[Fun[TreeContext, fieldStalkTriple]]]
		type S2 = Fun[Nat, Set[Fun[TreeContext, Prod[Set[A], Prod[Fun[A, A], targetSection]]]]]
		type S3 = Fun[Nat, Set[Fun[TreeContext, Prod[Set[A], Prod[Fun[A, A], I]]]]]
		type Tup = Fun[Nat, Permutation[A]]
		type A1 = Fun[Tup, fieldStalkValue]
		type A2 = Fun[Tup, Set[Prod[Set[A], Prod[Fun[A, A], targetSection]]]]
		type A3 = Fun[Tup, Set[Prod[Set[A], Prod[Fun[A, A], I]]]]
		M := a.TermAs[FieldOps[A]]("M")
		C := a.TermAs[category.CategoryOps[Set[A], fieldEtaleArrow]]("field_etale_site(M, K)")
		J := a.TermAs[Fun2[Set[A], Set[fieldEtaleArrow], Bool]]("field_etale_coverage(M, K)")
		P := a.TermAs[Fun3[site.H, Set[A], Fun[A, A], Bool]]("«pointsLifts»")
		push := a.TermAs[Fun3[site.H, fieldEtaleArrow, Fun[A, A], Fun[A, A]]]("«pointsPush»")
		cover := a.Have(
			"the field site carries its stated coverage",
			"coverage(field_etale_site(M, K),field_etale_coverage(M, K))",
			By(ambient, closed, base, At(field_etale_site.FieldEtaleCoverageOn, M, K)))
		points := a.Have(
			"the nonempty family of points is conservative",
			"conservative_points( "+
				"    field_etale_site(M, K),field_etale_coverage(M, K),X,«pointsLifts»,«pointsPush»)",
			By(ambient, closed, base, nonempty, field_etale_site.FieldEtaleSite.Read(ambient).At(K)))
		parts := a.Conjuncts(
			a.Unfolded(exact, site.SiteShortExactDef),
			"the left sheaf",
			"the middle sheaf",
			"the right sheaf",
			"the inclusion is natural",
			"the projection is natural",
			"the sections are left-exact",
			"the projection is locally onto")
		sectionMap := a.Have(
			"the projection is linear on sections over E",
			"module_homomorphism(R,G(E),T(E),p(E))",
			By(parts[4], obj, site.SiteSheafMapDef.At(R, C, G, rest, T, rt, p)))
		leftS := a.TermAs[chain_complex.ComplexOps[B, S1]]("«leftS»")
		middleS := a.TermAs[chain_complex.ComplexOps[B, S2]]("«middleS»")
		rightS := a.TermAs[chain_complex.ComplexOps[B, S3]]("«rightS»")
		iS := a.TermAs[Fun2[Nat, S1, S2]]("«inclusionS»")
		pS := a.TermAs[Fun2[Nat, S2, S3]]("«projectionS»")
		leftA := a.TermAs[chain_complex.ComplexOps[B, A1]]("«sourceAbsolute»")
		middleA := a.TermAs[chain_complex.ComplexOps[B, A2]]("«targetAbsolute»")
		rightA := a.TermAs[chain_complex.ComplexOps[B, A3]]("«thirdAbsolute»")
		iA := a.TermAs[Fun2[Nat, A1, A2]]("«cochains»")
		pA := a.TermAs[Fun2[Nat, A2, A3]]("«projection»")
		V := a.TermAs[ModuleOps[B, targetSection]]("G(E)")
		W := a.TermAs[ModuleOps[B, I]]("T(E)")
		pE := a.TermAs[Fun[targetSection, I]]("p(E)")
		vS := a.TermAs[Fun[targetSection, Set[S2]]]("«middleSectionS»")
		wS := a.TermAs[Fun[I, Set[S3]]]("«rightSectionS»")
		vA := a.TermAs[Fun[targetSection, Set[A2]]]("«middleSectionA»")
		wA := a.TermAs[Fun[I, Set[A3]]]("«rightSectionA»")
		middleSectionsS := a.Have(
			"the middle Godement H zero equals its sections",
			"module_isomorphism(R,G(E),cohomology_module(«middleS»,0),«middleSectionS»)",
			By(
				cover,
				points,
				parts[1],
				obj,
				At(sheaf_cohomology.GodementZeroSections, R, C, J, X, P, push, G, rest, E)))
		rightSectionsS := a.Have(
			"the right Godement H zero equals its sections",
			"module_isomorphism(R,T(E),cohomology_module(«rightS»,0),«rightSectionS»)",
			By(
				cover,
				points,
				parts[2],
				obj,
				At(sheaf_cohomology.GodementZeroSections, R, C, J, X, P, push, T, rt, E)))
		middleSectionsA := a.Have(
			"the middle absolute H zero equals its sections",
			"module_isomorphism(R,G(E),cohomology_module(«targetAbsolute»,0),«middleSectionA»)",
			By(ambient, closed, base, parts[1], obj, At(fieldEtaleAbsoluteZeroSections, M, K, R, G, rest, E)))
		rightSectionsA := a.Have(
			"the right absolute H zero equals its sections",
			"module_isomorphism(R,T(E),cohomology_module(«thirdAbsolute»,0),«rightSectionA»)",
			By(ambient, closed, base, parts[2], obj, At(fieldEtaleAbsoluteZeroSections, M, K, R, T, rt, E)))
		squareS := a.Have(
			"the map between middle and right Godement H zero is the section map",
			Statement{
				Binders: "∀s:E.",
				Hypotheses: []string{
					"s ∈ G(E).carrier",
				},
				Conclusion: "«rightSectionS»(p(E, s)) = " +
					"cohomology_map(«rightS», «projectionS», 0, «middleSectionS»(s))",
			},
			By(
				cover,
				points,
				parts[1],
				parts[2],
				parts[4],
				obj,
				At(
					sheaf_cohomology.GodementZeroSectionsNaturality,
					R,
					C,
					J,
					X,
					P,
					push,
					G,
					rest,
					T,
					rt,
					p,
					E)))
		squareA := a.Have(
			"the map between middle and right absolute H zero is the section map",
			Statement{
				Binders: "∀s:E.",
				Hypotheses: []string{
					"s ∈ G(E).carrier",
				},
				Conclusion: "«rightSectionA»(p(E, s)) = " +
					"cohomology_map(«thirdAbsolute», «projection», 0, «middleSectionA»(s))",
			},
			By(
				ambient,
				closed,
				base,
				parts[1],
				parts[2],
				parts[4],
				obj,
				At(fieldEtaleAbsoluteZeroSectionsNaturality, M, K, R, G, rest, T, rt, p, E)))
		shortS := a.Have(
			"the Godement complexes form a short exact sequence",
			"short_exact_cochain_complexes(R,«leftS»,«middleS»,«rightS»,«inclusionS»,«projectionS»)",
			By(
				cover,
				site_points.ConservativePointsArePoints.Read(points),
				exact,
				obj,
				At(
					sheaf_cohomology.SheafCohomologyLongExact,
					R,
					C,
					J,
					X,
					P,
					push,
					F,
					res,
					G,
					rest,
					T,
					rt,
					f,
					p,
					E)))
		shortA := a.Have(
			"the absolute complexes form a short exact sequence",
			"short_exact_cochain_complexes( "+
				"    R,«sourceAbsolute»,«targetAbsolute»,«thirdAbsolute»,«cochains»,«projection»)",
			By(
				ambient,
				closed,
				base,
				exact,
				obj,
				At(fieldEtaleAbsoluteShortExact, M, K, R, F, res, G, rest, T, rt, f, p, E)))
		a.Show(
			"both first cohomology modules are the cokernel of the section map",
			By(
				shortS,
				shortA,
				sheafAcyclic,
				absAcyclic,
				sectionMap,
				middleSectionsS,
				rightSectionsS,
				squareS,
				middleSectionsA,
				rightSectionsA,
				squareA,
				At(
					cohomology_long_exact.FirstCohomologyComparison,
					R,
					leftS,
					middleS,
					rightS,
					iS,
					pS,
					leftA,
					middleA,
					rightA,
					iA,
					pA,
					V,
					W,
					pE,
					vS,
					wS,
					vA,
					wA)))
	}),
})}

// fieldEtaleShiftPositiveCohomology — along a short exact sequence of sheaves
// whose middle term has no cohomology in degrees n and n + 1 in either theory,
// an isomorphism in degree n of the third terms gives one in degree n + 1 of
// the first: the connecting maps are isomorphisms in both theories.
var fieldEtaleShiftPositiveCohomology = fieldEtaleShiftPositiveCohomologyThm{family.Add(registry.ProofEntry{
	Name: "fieldEtaleShiftPositiveCohomology", Key: "prop_457aa9ee44a70445",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). " +
			"∀K:set(A). " +
			"∀R:ring_ops(B). " +
			"∀F:(set(A) → module_ops(B, D)). " +
			"∀res:(morphism_triple(set(A), A → A) → D → D). " +
			"∀G:(set(A) → module_ops(B, E)). " +
			"∀rest:(morphism_triple(set(A), A → A) → E → E). " +
			"∀T:(set(A) → module_ops(B, I)). " +
			"∀rt:(morphism_triple(set(A), A → A) → I → I). " +
			"∀f:(set(A) → D → E). " +
			"∀p:(set(A) → E → I). " +
			"∀X:set(H). " +
			"∀E:set(A). " +
			"∀n:num.",
		Hypotheses: []string{
			"algebraically_closed_field(M)",
			"subfield(M,K)",
			"«shortExact»",
			"¬(X=∅)",
			"E∈field_etale_site(M, K).objects",
			"cocycles(«middleS»,n)=coboundaries(«middleS»,n)",
			"cocycles(«middleS»,n+1)=coboundaries(«middleS»,n+1)",
			"cocycles(«targetAbsolute»,n)=coboundaries(«targetAbsolute»,n)",
			"cocycles(«targetAbsolute»,n+1)=coboundaries(«targetAbsolute»,n+1)",
			"module_isomorphic(R,cohomology_module(«rightS»,n),cohomology_module(«thirdAbsolute»,n))",
		},
		Conclusion: "module_isomorphic(R,cohomology_module(«leftS»,n+1),cohomology_module( " +
			"        «sourceAbsolute»,n+1))",
		Abbrev: Abbrev{
			{Name: "map", Text: "site_stalk_map(field_etale_site(M, K), " +
				"    field_etale_lifts(M, K), " +
				"    field_etale_push, " +
				"    λU:set(A). G(U).carrier, " +
				"    rest, " +
				"    f)"},
			{Name: "cochains", Text: "λn:num. " +
				"λc:((num → permutation(A)) → set(prod(set(A), prod(A → A, D)))). " +
				"λt:(num → permutation(A)). " +
				"    «map»(c(t))"},
			{Name: "pointsLifts", Text: "λx:H. field_etale_lifts(M, K)"},
			{Name: "pointsPush", Text: "λx:H. field_etale_push"},
			{Name: "inclusionS", Text: "λn:num. " +
				"    godement_complex_map(R,field_etale_site(M, K),X,«pointsLifts»,«pointsPush»,G,rest,E,f)"},
			{Name: "leftS", Text: "godement_complex( " +
				"    R,field_etale_site(M, K),X,«pointsLifts»,«pointsPush»,F,res,E)"},
			{Name: "middleS", Text: "godement_complex( " +
				"    R,field_etale_site(M, K),X,«pointsLifts»,«pointsPush»,G,rest,E)"},
			{Name: "project", Text: "site_stalk_map(field_etale_site(M, K), " +
				"    field_etale_lifts(M, K), " +
				"    field_etale_push, " +
				"    λU:set(A). T(U).carrier, " +
				"    rt, " +
				"    p)"},
			{Name: "projection", Text: "λn:num. " +
				"λc:((num → permutation(A)) → set(prod(set(A), prod(A → A, E)))). " +
				"λt:(num → permutation(A)). " +
				"    «project»(c(t))"},
			{Name: "projectionS", Text: "λn:num. " +
				"    godement_complex_map(R,field_etale_site(M, K),X,«pointsLifts»,«pointsPush»,T,rt,E,p)"},
			{Name: "rightS", Text: "godement_complex( " +
				"    R,field_etale_site(M, K),X,«pointsLifts»,«pointsPush»,T,rt,E)"},
			{Name: "shortExact", Text: "site_short_exact(R, " +
				"    field_etale_site(M, K), " +
				"    field_etale_coverage(M, K), " +
				"    F, " +
				"    res, " +
				"    G, " +
				"    rest, " +
				"    T, " +
				"    rt, " +
				"    f, " +
				"    p)"},
			{Name: "stalk", Text: "site_stalk(field_etale_site(M, K), " +
				"    field_etale_lifts(M, K), " +
				"    field_etale_push, " +
				"    F, " +
				"    res)"},
			{Name: "sourceAbsolute", Text: "galois_cochain_complex(R, " +
				"    M, " +
				"    E, " +
				"    «stalk», " +
				"    site_stalk_action(field_etale_lift_action))"},
			{Name: "targetStalk", Text: "site_stalk(field_etale_site(M, K), " +
				"    field_etale_lifts(M, K), " +
				"    field_etale_push, " +
				"    G, " +
				"    rest)"},
			{Name: "targetAbsolute", Text: "galois_cochain_complex(R, " +
				"    M, " +
				"    E, " +
				"    «targetStalk», " +
				"    site_stalk_action(field_etale_lift_action))"},
			{Name: "thirdStalk", Text: "site_stalk(field_etale_site(M, K), " +
				"    field_etale_lifts(M, K), " +
				"    field_etale_push, " +
				"    T, " +
				"    rt)"},
			{Name: "thirdAbsolute", Text: "galois_cochain_complex(R, " +
				"    M, " +
				"    E, " +
				"    «thirdStalk», " +
				"    site_stalk_action(field_etale_lift_action))"},
		},
	}, func(a *Argument, ambient field.FieldFact[on.M], K *Expr[Set[A]], R *Expr[RingOps[B]], F *Arrow[Set[A], ModuleOps[B, D]], res *Arrow2[fieldEtaleArrow, D, D],
		G *Arrow[Set[A], ModuleOps[B, targetSection]], rest *Arrow2[fieldEtaleArrow, targetSection, targetSection], T *Arrow[Set[A], ModuleOps[B, I]], rt *Arrow2[fieldEtaleArrow, I, I],
		f *Arrow2[Set[A], D, targetSection], p *Arrow2[Set[A], targetSection, I], X *Expr[Set[site.H]], E *Expr[Set[A]], n *Expr[Nat], closed, base, exact, nonempty, obj,
		Svanish, SvanishNext, Avanish, AvanishNext, compare Fact) {
		type TreeContext = Prod[Nat, Fun[Nat, Prod[site.H, Fun[A, A]]]]
		type S1 = Fun[Nat, Set[Fun[TreeContext, fieldStalkTriple]]]
		type S2 = Fun[Nat, Set[Fun[TreeContext, Prod[Set[A], Prod[Fun[A, A], targetSection]]]]]
		type S3 = Fun[Nat, Set[Fun[TreeContext, Prod[Set[A], Prod[Fun[A, A], I]]]]]
		type Tup = Fun[Nat, Permutation[A]]
		type A1 = Fun[Tup, fieldStalkValue]
		type A2 = Fun[Tup, Set[Prod[Set[A], Prod[Fun[A, A], targetSection]]]]
		type A3 = Fun[Tup, Set[Prod[Set[A], Prod[Fun[A, A], I]]]]
		M := a.TermAs[FieldOps[A]]("M")
		C := a.TermAs[category.CategoryOps[Set[A], fieldEtaleArrow]]("field_etale_site(M, K)")
		J := a.TermAs[Fun2[Set[A], Set[fieldEtaleArrow], Bool]]("field_etale_coverage(M, K)")
		P := a.TermAs[Fun3[site.H, Set[A], Fun[A, A], Bool]]("«pointsLifts»")
		push := a.TermAs[Fun3[site.H, fieldEtaleArrow, Fun[A, A], Fun[A, A]]]("«pointsPush»")
		cover := a.Have(
			"the field site carries its stated coverage",
			"coverage(field_etale_site(M, K),field_etale_coverage(M, K))",
			By(ambient, closed, base, At(field_etale_site.FieldEtaleCoverageOn, M, K)))
		points := a.Have(
			"the nonempty family of points is conservative",
			"conservative_points( "+
				"    field_etale_site(M, K),field_etale_coverage(M, K),X,«pointsLifts»,«pointsPush»)",
			By(ambient, closed, base, nonempty, field_etale_site.FieldEtaleSite.Read(ambient).At(K)))
		shortS := a.Have(
			"the Godement complexes form a short exact sequence",
			"short_exact_cochain_complexes(R,«leftS»,«middleS»,«rightS»,«inclusionS»,«projectionS»)",
			By(
				cover,
				site_points.ConservativePointsArePoints.Read(points),
				exact,
				obj,
				At(
					sheaf_cohomology.SheafCohomologyLongExact,
					R,
					C,
					J,
					X,
					P,
					push,
					F,
					res,
					G,
					rest,
					T,
					rt,
					f,
					p,
					E)))
		shortA := a.Have(
			"the absolute complexes form a short exact sequence",
			"short_exact_cochain_complexes( "+
				"    R,«sourceAbsolute»,«targetAbsolute»,«thirdAbsolute»,«cochains»,«projection»)",
			By(
				ambient,
				closed,
				base,
				exact,
				obj,
				At(fieldEtaleAbsoluteShortExact, M, K, R, F, res, G, rest, T, rt, f, p, E)))
		a.Show(
			"both connecting maps shift the comparison of the third terms up one degree",
			By(
				shortS,
				shortA,
				Svanish,
				SvanishNext,
				Avanish,
				AvanishNext,
				compare,
				At(
					cohomology_long_exact.CoconnectingComparison,
					R,
					a.Term("«leftS»"),
					a.Term("«middleS»"),
					a.Term("«rightS»"),
					a.Term("«inclusionS»"),
					a.Term("«projectionS»"),
					a.Term("«sourceAbsolute»"),
					a.Term("«targetAbsolute»"),
					a.Term("«thirdAbsolute»"),
					a.Term("«cochains»"),
					a.Term("«projection»"),
					n)))
	}),
})}

// fieldEtalePositiveCohomologyFromRows — for a sequence of short exact rows of
// sheaves with acyclic middle terms in both theories, the first cohomology
// comparison of every row gives the comparison in every positive degree of
// the first row.
var fieldEtalePositiveCohomologyFromRows = fieldEtalePositiveCohomologyFromRowsThm{family.Add(registry.ProofEntry{
	Name: "fieldEtalePositiveCohomologyFromRows", Key: "prop_59aeaac75655ca9b",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). " +
			"∀K:set(A). " +
			"∀R:ring_ops(B). " +
			"∀X:set(I). " +
			"∀E:set(A). " +
			"∀Z:(num→set(A)→module_ops(B,D)). " +
			"∀rz:(num→morphism_triple(set(A), A → A)→D→D). " +
			"∀T:(num→set(A)→module_ops(B,D)). " +
			"∀rt:(num→morphism_triple(set(A), A → A)→D→D). " +
			"∀i:(num→set(A)→D→D). " +
			"∀p:(num→set(A)→D→D). " +
			"∀n:num.",
		Hypotheses: []string{
			"algebraically_closed_field(M)",
			"subfield(M,K)",
			"¬(X=∅)",
			"E∈field_etale_site(M, K).objects",
			"«rows»",
			"«acyclicS»",
			"«acyclicA»",
		},
		Conclusion: "module_isomorphic(R,cohomology_module(«ZS»(0),n+1),cohomology_module(«ZA»(0),n+1))",
		Abbrev: Abbrev{
			{Name: "A", Text: "λF:(set(A)→module_ops(B,D)). λr:(morphism_triple(set(A), A → A)→D→D). " +
				"    galois_cochain_complex( " +
				"        R,M,E,site_stalk(field_etale_site(M, K),field_etale_lifts(M,K),field_etale_push,F,r),site_stalk_action( " +
				"            field_etale_lift_action))"},
			{Name: "TA", Text: "λk:num. «A»(T(k),rt(k))"},
			{Name: "pointsLifts", Text: "λj:I. field_etale_lifts(M,K)"},
			{Name: "pointsPush", Text: "λj:I. field_etale_push"},
			{Name: "S", Text: "λF:(set(A)→module_ops(B,D)). λr:(morphism_triple(set(A), A → A)→D→D). " +
				"    godement_complex(R,field_etale_site(M, K),X,«pointsLifts»,«pointsPush»,F,r,E)"},
			{Name: "TS", Text: "λk:num. «S»(T(k),rt(k))"},
			{Name: "ZA", Text: "λk:num. «A»(Z(k),rz(k))"},
			{Name: "ZS", Text: "λk:num. «S»(Z(k),rz(k))"},
			{Name: "acyclicA", Text: "∀k m:num. 0<m ⇒ cocycles(«TA»(k),m)=coboundaries(«TA»(k),m)"},
			{Name: "acyclicS", Text: "∀k m:num. 0<m ⇒ cocycles(«TS»(k),m)=coboundaries(«TS»(k),m)"},
			{Name: "Am", Text: "λF:(set(A)→module_ops(B,D)). " +
				"λr:(morphism_triple(set(A), A → A)→D→D). " +
				"λf:(set(A)→D→D). " +
				"λn:num. " +
				"λc:((num → permutation(A)) → set(prod(set(A), prod(A → A, D)))). " +
				"λt:(num → permutation(A)). " +
				"    site_stalk_map( " +
				"        field_etale_site(M, K),field_etale_lifts(M,K),field_etale_push,λU:set(A). F(U).carrier,r,f,c(t))"},
			{Name: "iA", Text: "λk:num. «Am»(T(k),rt(k),i(k))"},
			{Name: "Sm", Text: "λF:(set(A)→module_ops(B,D)). " +
				"λr:(morphism_triple(set(A), A → A)→D→D). " +
				"λf:(set(A)→D→D). " +
				"λn:num. " +
				"    godement_complex_map(R,field_etale_site(M, K),X,«pointsLifts»,«pointsPush»,F,r,E,f)"},
			{Name: "iS", Text: "λk:num. «Sm»(T(k),rt(k),i(k))"},
			{Name: "pA", Text: "λk:num. «Am»(Z(k+1),rz(k+1),p(k))"},
			{Name: "pS", Text: "λk:num. «Sm»(Z(k+1),rz(k+1),p(k))"},
			{Name: "rows", Text: "∀k:num. " +
				"    site_short_exact( " +
				"        R,field_etale_site(M, K),field_etale_coverage(M, K),Z(k),rz(k),T(k),rt(k),Z(k+1),rz(k+1),i(k),p( " +
				"            k))"},
		},
	}, func(
		a *Argument,
		ambient field.FieldFact[on.M],
		K *Expr[Set[A]],
		R *Expr[RingOps[B]],
		X *Expr[Set[I]],
		E *Expr[Set[A]],
		Z *Arrow2[Nat, Set[A], ModuleOps[B, D]],
		rz *Expr[Fun3[Nat, fieldEtaleArrow, D, D]],
		T *Arrow2[Nat, Set[A], ModuleOps[B, D]],
		rt *Expr[Fun3[Nat, fieldEtaleArrow, D, D]],
		i, p *Expr[Fun3[Nat, Set[A], D, D]],
		n *Expr[Nat],
		closed, base, nonempty, obj, rows, acyclicS, acyclicA Fact,
	) {
		type SC = Fun[Nat, Set[Fun[Prod[Nat, Fun[Nat, Prod[I, Fun[A, A]]]], fieldStalkTriple]]]
		type AC = Fun[Fun[Nat, Permutation[A]], fieldStalkValue]
		M := a.TermAs[FieldOps[A]]("M")
		C := a.TermAs[category.CategoryOps[Set[A], fieldEtaleArrow]]("field_etale_site(M, K)")
		J := a.TermAs[Fun2[Set[A], Set[fieldEtaleArrow], Bool]]("field_etale_coverage(M, K)")
		P := a.TermAs[Fun3[I, Set[A], Fun[A, A], Bool]]("«pointsLifts»")
		push := a.TermAs[Fun3[I, fieldEtaleArrow, Fun[A, A], Fun[A, A]]]("«pointsPush»")
		ZS := a.TermAs[Fun[Nat, chain_complex.ComplexOps[B, SC]]]("«ZS»")
		TS := a.TermAs[Fun[Nat, chain_complex.ComplexOps[B, SC]]]("«TS»")
		ZA := a.TermAs[Fun[Nat, chain_complex.ComplexOps[B, AC]]]("«ZA»")
		TA := a.TermAs[Fun[Nat, chain_complex.ComplexOps[B, AC]]]("«TA»")
		iS := a.TermAs[Fun3[Nat, Nat, SC, SC]]("«iS»")
		pS := a.TermAs[Fun3[Nat, Nat, SC, SC]]("«pS»")
		iA := a.TermAs[Fun3[Nat, Nat, AC, AC]]("«iA»")
		pA := a.TermAs[Fun3[Nat, Nat, AC, AC]]("«pA»")
		cover := a.Have(
			"the field site carries its stated coverage",
			"coverage(field_etale_site(M, K),field_etale_coverage(M, K))",
			By(ambient, closed, base, At(field_etale_site.FieldEtaleCoverageOn, M, K)))
		points := a.Have(
			"the nonempty family of points is conservative",
			"conservative_points( "+
				"    field_etale_site(M, K),field_etale_coverage(M, K),X,«pointsLifts»,«pointsPush»)",
			By(ambient, closed, base, nonempty, field_etale_site.FieldEtaleSite.Read(ambient).At(K)))
		context := func(b *Argument) (z, t, znext *Expr[Fun[Set[A], ModuleOps[B, D]]], zRes, tRes, znextRes *Expr[Fun2[fieldEtaleArrow, D, D]], inc, proj *Expr[Fun2[Set[A], D, D]]) {
			return b.TermAs[Fun[Set[A], ModuleOps[B, D]]]("Z(k)"),
				b.TermAs[Fun[Set[A], ModuleOps[B, D]]]("T(k)"),
				b.TermAs[Fun[Set[A], ModuleOps[B, D]]]("Z(k+1)"),
				b.TermAs[Fun2[fieldEtaleArrow, D, D]]("rz(k)"),
				b.TermAs[Fun2[fieldEtaleArrow, D, D]]("rt(k)"),
				b.TermAs[Fun2[fieldEtaleArrow, D, D]]("rz(k+1)"),
				b.TermAs[Fun2[Set[A], D, D]]("i(k)"),
				b.TermAs[Fun2[Set[A], D, D]]("p(k)")
		}
		shortS := a.Have(
			"each sheaf row gives a short exact sequence of Godement complexes",
			"∀k:num. short_exact_cochain_complexes(R,«ZS»(k),«TS»(k),«ZS»(k+1),«iS»(k),«pS»(k))",
			Derive(func(b *Argument) {
				k := b.FixAs[Nat]("k")
				z, t, znext, zr, tr, znr, inc, proj := context(b)
				b.Show(
					"apply the short exact complex comparison for sheaves",
					By(
						cover,
						site_points.ConservativePointsArePoints.Read(points),
						obj,
						rows.At(k),
						At(
							sheaf_cohomology.SheafCohomologyLongExact,
							R,
							C,
							J,
							X,
							P,
							push,
							z,
							zr,
							t,
							tr,
							znext,
							znr,
							inc,
							proj,
							E)))
			}))
		shortA := a.Have(
			"each sheaf row gives a short exact sequence of absolute cochain complexes",
			"∀k:num. short_exact_cochain_complexes(R,«ZA»(k),«TA»(k),«ZA»(k+1),«iA»(k),«pA»(k))",
			Derive(func(b *Argument) {
				k := b.FixAs[Nat]("k")
				z, t, znext, zr, tr, znr, inc, proj := context(b)
				b.Show(
					"apply short exactness of absolute stalk cochains",
					By(
						ambient,
						closed,
						base,
						obj,
						rows.At(k),
						At(fieldEtaleAbsoluteShortExact, M, K, R, z, zr, t, tr, znext, znr, inc, proj, E)))
			}))
		first := a.Have(
			"the first cohomology of each left-hand sheaf agrees under the two constructions",
			"∀k:num. module_isomorphic(R,cohomology_module(«ZS»(k),1),cohomology_module(«ZA»(k),1))",
			Derive(func(b *Argument) {
				k := b.FixAs[Nat]("k")
				one := b.TermAs[Nat]("1")
				positive := b.Have(
					"degree one is positive",
					"0<1",
					ByArith())
				z, t, znext, zr, tr, znr, inc, proj := context(b)
				b.Show(
					"reduce first cohomology to the quotient of the same section map",
					By(
						ambient,
						closed,
						base,
						obj,
						nonempty,
						rows.At(k),
						positive,
						acyclicS.At(k, one),
						acyclicA.At(k, one),
						At(
							fieldEtaleFirstCohomologyShortExact, M, K, R, z, zr, t, tr, znext, znr, inc, proj, X, E)))
			}))
		all := a.Have(
			"the comparison holds in degree n plus one for every left-hand sheaf",
			"∀k:num. module_isomorphic(R,cohomology_module(«ZS»(k),n+1),cohomology_module(«ZA»(k),n+1))",
			By(
				shortS,
				shortA,
				acyclicS,
				acyclicA,
				first,
				At(
					cohomology_long_exact.PositiveCohomologyComparisonInduction, R, ZS, ZA, TS, TA, iS, pS, iA, pA, n)))
		a.Show(
			"apply dimension shifting to the first left-hand sheaf",
			By(all.At(a.TermAs[Nat]("0"))))
	}),
})}

// fieldSiteCohomologyPositive — in every positive degree the cohomology of a sheaf
// over targetSection is its Galois cohomology: dimension shifting along the Godement
// resolution, whose terms are acyclic in both theories.
var fieldSiteCohomologyPositive = fieldSiteCohomologyPositiveThm{family.Add(registry.ProofEntry{
	Name: "fieldSiteCohomologyPositive", Key: "prop_822f67cc1960bf13",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). " +
			"∀K:set(A). " +
			"∀R:ring_ops(B). " +
			"∀F:(set(A) → module_ops(B, D)). " +
			"∀res:(morphism_triple(set(A), A → A) → D → D). " +
			"∀X:set(I). " +
			"∀E:set(A). " +
			"∀n:num.",
		Hypotheses: []string{
			"algebraically_closed_field(M)",
			"subfield(M,K)",
			"module_site_sheaf(R,field_etale_site(M, K),field_etale_coverage(M, K),F,res)",
			"¬(X=∅)",
			"E∈field_etale_site(M, K).objects",
		},
		Conclusion: "module_isomorphic(R,«leftS»(n+1),«leftA»(n+1))",
		Abbrev: Abbrev{
			{Name: "pointsLifts", Text: "λj:I. field_etale_lifts(M,K)"},
			{Name: "pointsPush", Text: "λj:I. field_etale_push"},
			{Name: "terms", Text: "godement_module( " +
				"    R,field_etale_site(M, K),X,«pointsLifts»,«pointsPush»,F,res)"},
			{Name: "restrict", Text: "godement_restriction( " +
				"    R,field_etale_site(M, K),X,«pointsLifts»,«pointsPush»,F,res)"},
			{Name: "TA", Text: "λk:num. " +
				"    galois_cochain_complex( " +
				"        R,M,E,site_stalk(field_etale_site(M, K),field_etale_lifts(M,K),field_etale_push,«terms»(k),«restrict»(k)),site_stalk_action( " +
				"            field_etale_lift_action))"},
			{Name: "TS", Text: "λk:num. " +
				"    godement_complex( " +
				"        R,field_etale_site(M, K),X,«pointsLifts»,«pointsPush»,«terms»(k),«restrict»(k),E)"},
			{Name: "differential", Text: "godement_differential( " +
				"    R,field_etale_site(M, K),X,«pointsLifts»,«pointsPush»,F,res)"},
			{Name: "cycles", Text: "λk:num. λU:set(A). " +
				"    group_kernel(«terms»(k+1,U).zero,«terms»(k,U).carrier,«differential»(k,U))"},
			{Name: "cycleSheaf", Text: "λk:num. λU:set(A). restrict_module(«terms»(k,U),«cycles»(k,U))"},
			{Name: "ZA", Text: "galois_cochain_complex( " +
				"    R,M,E,site_stalk(field_etale_site(M, K),field_etale_lifts(M,K),field_etale_push,«cycleSheaf»(1),«restrict»(1)),site_stalk_action( " +
				"        field_etale_lift_action))"},
			{Name: "ZS", Text: "godement_complex( " +
				"    R,field_etale_site(M, K),X,«pointsLifts»,«pointsPush»,«cycleSheaf»(1),«restrict»(1),E)"},
			{Name: "id", Text: "λU:set(A). λs:set(prod(num,num→prod(I,A→A))→prod(set(A),prod(A→A,D))). s"},
			{Name: "stalk", Text: "site_stalk( " +
				"    field_etale_site(M, K),field_etale_lifts(M,K),field_etale_push,F,res)"},
			{Name: "leftA", Text: "galois_cohomology(R,M,E,«stalk»,site_stalk_action( " +
				"        field_etale_lift_action))"},
			{Name: "unit", Text: "godement_unit(R,field_etale_site(M, K),X,«pointsLifts»,«pointsPush»,F,res)"},
			{Name: "leftRow", Text: "site_short_exact( " +
				"    R,field_etale_site(M, K),field_etale_coverage(M, K),F,res,«terms»(0),«restrict»(0),«cycleSheaf»(1),«restrict»(1),«unit»,«differential»( " +
				"        0))"},
			{Name: "godement", Text: "godement_complex( " +
				"    R,field_etale_site(M, K),X,«pointsLifts»,«pointsPush»,F,res)"},
			{Name: "leftS", Text: "cohomology_module(«godement»(E))"},
			{Name: "positiveCycles", Text: "λk:num. «cycleSheaf»(k+1)"},
			{Name: "positiveInclusion", Text: "λk:num. «id»"},
			{Name: "positiveProjection", Text: "λk:num. «differential»(k+1)"},
			{Name: "positiveRestriction", Text: "λk:num. «restrict»(k+1)"},
			{Name: "positiveTerms", Text: "λk:num. «terms»(k+1)"},
			{Name: "row", Text: "λk:num. " +
				"    site_short_exact( " +
				"        R,field_etale_site(M, K),field_etale_coverage(M, K),«cycleSheaf»(k),«restrict»(k),«terms»(k),«restrict»(k),«cycleSheaf»(k+1),«restrict»(k+1),«id»,«differential»( " +
				"            k))"},
		},
	}, func(
		b *Argument,
		ambient field.FieldFact[on.M],
		K *Expr[Set[A]],
		R *Expr[RingOps[B]],
		F *Arrow[Set[A], ModuleOps[B, D]],
		res *Arrow2[fieldEtaleArrow, D, D],
		X *Expr[Set[I]],
		E *Expr[Set[A]],
		n *Expr[Nat],
		closed, base, sheaf, nonempty, obj Fact,
	) {
		M := b.TermAs[FieldOps[A]]("M")
		C := b.TermAs[category.CategoryOps[Set[A], fieldEtaleArrow]]("field_etale_site(M, K)")
		J := b.TermAs[Fun2[Set[A], Set[fieldEtaleArrow], Bool]]("field_etale_coverage(M, K)")
		P := b.TermAs[Fun3[I, Set[A], Fun[A, A], Bool]]("«pointsLifts»")
		push := b.TermAs[Fun3[I, fieldEtaleArrow, Fun[A, A], Fun[A, A]]]("«pointsPush»")
		zero, one := b.TermAs[Nat]("0"), b.TermAs[Nat]("1")
		term0 := b.TermAs[Fun[Set[A], ModuleOps[B, fieldGodementClass]]]("«terms»(0)")
		kernel0 := b.TermAs[Fun[Set[A], ModuleOps[B, fieldGodementClass]]]("«cycleSheaf»(0)")
		kernel1 := b.TermAs[Fun[Set[A], ModuleOps[B, fieldGodementClass]]]("«cycleSheaf»(1)")
		res0 := b.TermAs[Fun2[fieldEtaleArrow, fieldGodementClass, fieldGodementClass]]("«restrict»(0)")
		res1 := b.TermAs[Fun2[fieldEtaleArrow, fieldGodementClass, fieldGodementClass]]("«restrict»(1)")
		inc := b.TermAs[Fun2[Set[A], fieldGodementClass, fieldGodementClass]]("«id»")
		proj := b.TermAs[Fun2[Set[A], fieldGodementClass, fieldGodementClass]]("«differential»(0)")
		unit := b.TermAs[Fun2[Set[A], D, fieldGodementClass]]("«unit»")
		cover := b.Have(
			"the field site is covered by the nonempty families",
			"coverage(field_etale_site(M, K),field_etale_coverage(M, K))",
			By(ambient, closed, base, At(field_etale_site.FieldEtaleCoverageOn, M, K)))
		cat := b.Have(
			"the covered field site is a category",
			"category(field_etale_site(M, K))",
			By(cover, site.CoverageDef.At(C, J)))
		points := b.Have(
			"the repeated family of points is conservative",
			"conservative_points( "+
				"    field_etale_site(M, K),field_etale_coverage(M, K),X,«pointsLifts»,«pointsPush»)",
			By(ambient, closed, base, nonempty, field_etale_site.FieldEtaleSite.Read(ambient).At(K)))
		presheaf := b.Have(
			"the coefficient sheaf is a module presheaf",
			"module_site_presheaf(R,field_etale_site(M, K),F,res)",
			By(sheaf, site.ModuleSiteSheafDef.At(R, C, J, F, res)))
		natural := b.Have(
			"the Godement differential is natural on section classes",
			Statement{
				Binders: "∀k:num. " +
					"∀f:morphism_triple(set(A), A → A). " +
					"∀s:set(prod(num, num → prod(I, A → A)) → prod(set(A), prod(A → A, D))).",
				Hypotheses: []string{
					"f ∈ field_etale_site(M, K).morphisms",
					"s ∈ «terms»(k, field_etale_site(M, K).target(f)).carrier",
				},
				Conclusion: "«differential»(k, field_etale_site(M, K).source(f), «restrict»(k, f, s)) = " +
					"«restrict»(k + 1, f, «differential»(k, field_etale_site(M, K).target(f), s))",
			},
			Derive(func(c *Argument) {
				k := c.FixAs[Nat]("k")
				f := c.FixAs[fieldEtaleArrow]("f")
				s := c.FixAs[fieldGodementClass]("s")
				c.Show(
					"use naturality in degree k",
					By(
						cover,
						site_points.ConservativePointsArePoints.Read(points),
						presheaf,
						c.Assume(),
						At(godement_complex.GodementDifferentialRestriction, R, C, J, X, P, push, F, res, k, f, s)))
			}))
		rows := b.Have(
			"each Godement term sits in a short exact sequence of consecutive kernel sheaves",
			"∀k:num. «row»(k)",
			Derive(func(c *Argument) {
				k := c.FixAs[Nat]("k")
				c.Show(
					"use the local exactness of the Godement terms",
					By(
						cover,
						points,
						presheaf,
						natural,
						At(sheaf_cohomology.GodementKernelSequences, R, C, J, X, P, push, F, res, k)))
			}))
		acyclic := b.Have(
			"the Godement terms yield exact cochains in both theories in positive degrees",
			Statement{
				Binders: "∀k m:num.",
				Hypotheses: []string{
					"0 < m",
				},
				Conclusion: "cocycles(«TS»(k), m) = coboundaries(«TS»(k), m) ∧ " +
					"cocycles(«TA»(k), m) = coboundaries(«TA»(k), m)",
			},
			By(
				ambient,
				closed,
				base,
				sheaf,
				nonempty,
				obj,
				At(fieldEtaleGodementTermsAcyclic, M, K, R, F, res, X, E)))
		unitIso := b.Have(
			"augmentation is an isomorphism onto the degree-zero kernel on all sections",
			Statement{
				Binders: "∀U:set(A).",
				Hypotheses: []string{
					"U ∈ field_etale_site(M, K).objects",
				},
				Conclusion: "module_isomorphism(R, F(U), «cycleSheaf»(0, U), «unit»(U))",
			},
			Derive(func(c *Argument) {
				U := c.FixAs[Set[A]]("U")
				c.Show(
					"identify sections of F with the degree-zero kernel",
					By(
						cover,
						points,
						sheaf,
						c.Assume(),
						At(sheaf_cohomology.GodementAugmentationKernelIsomorphism, R, C, J, X, P, push, F, res, U)))
			}))
		unitNatural := b.Have(
			"augmentation is a natural map from the coefficients to the degree-zero kernel",
			"site_sheaf_map(R,field_etale_site(M, K),F,res,«cycleSheaf»(0),«restrict»(0),«unit»)",
			Simp(Fwd(site.SiteSheafMapDef)),
			SplitConjAll(
				Case(
					"the component maps are linear",
					By(unitIso, module_homomorphism.ModuleIsomorphismDef)),
				Case(
					"the Godement unit commutes with restriction",
					Derive(func(c *Argument) {
						f := c.FixAs[fieldEtaleArrow]("f")
						s := c.FixAs[D]("s")
						c.Show(
							"the unit is natural on sections",
							By(
								cover,
								site_points.ConservativePointsArePoints.Read(points),
								presheaf,
								c.Assume(),
								At(godement_terms.GodementUnitRestriction, R, C, J, X, P, push, F, res, f, s)))
					})),
			))
		initial := b.Have(
			"the coefficient sheaf, first Godement term, and degree-one kernel form a short exact sequence",
			"«leftRow»",
			By(
				cat,
				rows.At(zero),
				sheaf,
				unitNatural,
				unitIso,
				site.SiteSheafIsomorphismDef.At(R, C, F, res, kernel0, res0, unit),
				At(
					site.SiteShortExactReplaceKernel,
					R,
					C,
					J,
					kernel0,
					res0,
					term0,
					res0,
					kernel1,
					res1,
					F,
					res,
					inc,
					proj,
					unit)))
		b.Cases(b.Term("n=0"))
		b.When(
			"the degree is one",
			func(c *Argument, equal Fact) {
				positive := c.Have(
					"degree one is positive",
					"0<1",
					ByArith())
				degree := c.Have(
					"the resulting degree is one",
					"n+1=1",
					ByArith(equal))
				c.Show(
					"use the common section quotient for the first cohomology",
					Simp(Fwd(degree), Fwd(galois_cohomology.GaloisCohomologyDef)),
					By(
						ambient,
						closed,
						base,
						initial,
						nonempty,
						obj,
						positive,
						acyclic.At(zero, one),
						At(
							fieldEtaleFirstCohomologyShortExact,
							M,
							K,
							R,
							F,
							res,
							term0,
							res0,
							kernel1,
							res1,
							unit,
							proj,
							X,
							E)))
			})
		b.Otherwise(
			"the degree is at least two",
			func(c *Argument, nonzero Fact) {
				positive := c.Have(
					"the preceding degree is positive",
					"0<n",
					ByArith(nonzero))
				p1 := c.Have(
					"the result degree is positive",
					"0<n+1",
					ByArith())
				q, predecessor := c.ObtainAs[Nat](
					"write the preceding positive degree as a successor",
					"∃q:num. n=q+1",
					Derive(func(d *Argument) {
						d.Take(d.TermAs[Nat]("n-1"))
						d.Show(
							"subtract one from the positive degree",
							ByArith(positive))
					}))
				Z := c.TermAs[Fun2[Nat, Set[A], ModuleOps[B, fieldGodementClass]]]("«positiveCycles»")
				T := c.TermAs[Fun2[Nat, Set[A], ModuleOps[B, fieldGodementClass]]]("«positiveTerms»")
				r := c.TermAs[Fun3[Nat, fieldEtaleArrow, fieldGodementClass, fieldGodementClass]](
					"«positiveRestriction»")
				i := c.TermAs[Fun3[Nat, Set[A], fieldGodementClass, fieldGodementClass]]("«positiveInclusion»")
				p := c.TermAs[Fun3[Nat, Set[A], fieldGodementClass, fieldGodementClass]]("«positiveProjection»")
				row := c.Have(
					"the positive parts give the required kernel sequences",
					"∀k:num. «row»(k+1)",
					Derive(func(d *Argument) {
						d.FixAs[Nat]("k")
						d.Show(
							"use the short exact row in degree k plus one",
							By(rows.At(d.TermAs[Nat]("k+1"))))
					}))
				middle := c.Have(
					"the middle terms of the positive rows are acyclic in both theories",
					Statement{
						Binders: "∀k m:num.",
						Hypotheses: []string{
							"0 < m",
						},
						Conclusion: "cocycles(«TS»(k + 1), m) = coboundaries(«TS»(k + 1), m) ∧ " +
							"cocycles(«TA»(k + 1), m) = coboundaries(«TA»(k + 1), m)",
					},
					Derive(func(d *Argument) {
						d.FixAs[Nat]("k")
						m := d.FixAs[Nat]("m")
						d.Show(
							"use the acyclicity of the corresponding Godement term",
							By(d.Assume(), acyclic.At(d.TermAs[Nat]("k+1"), m)))
					}))
				compares := c.Have(
					"the degree-one kernel has the same cohomology in degree n",
					"module_isomorphic(R,cohomology_module(«ZS»,n),cohomology_module(«ZA»,n))",
					Simp(Fwd(predecessor)),
					By(
						ambient,
						closed,
						base,
						nonempty,
						obj,
						row,
						middle,
						At(fieldEtalePositiveCohomologyFromRows, M, K, R, X, E, Z, r, T, r, i, p, q)))
				c.Show(
					"dimension shifting along the augmentation row gives the result",
					Simp(Fwd(galois_cohomology.GaloisCohomologyDef)),
					By(
						ambient,
						closed,
						base,
						initial,
						nonempty,
						obj,
						positive,
						p1,
						acyclic.At(zero, n),
						acyclic.At(zero, c.TermAs[Nat]("n+1")),
						compares,
						At(
							fieldEtaleShiftPositiveCohomology,
							M,
							K,
							R,
							F,
							res,
							term0,
							res0,
							kernel1,
							res1,
							unit,
							proj,
							X,
							E,
							n)))
			})
	}),
})}

type fieldGodementClass = Set[Fun[Prod[Nat, Fun[Nat, Prod[I, Fun[A, A]]]], fieldStalkTriple]]

// fieldEtaleGodementTermsAcyclic — the terms of the Godement resolution of a sheaf
// along the point have no cohomology in positive degrees, as sheaves and in
// Galois cohomology of their stalks.
var fieldEtaleGodementTermsAcyclic = fieldEtaleGodementTermsAcyclicThm{family.Add(registry.ProofEntry{
	Name: "fieldEtaleGodementTermsAcyclic", Key: "prop_25f972e5cd607a8e",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). " +
			"∀K:set(A). " +
			"∀R:ring_ops(B). " +
			"∀F:(set(A) → module_ops(B, D)). " +
			"∀res:(morphism_triple(set(A), A → A) → D → D). " +
			"∀X:set(I). " +
			"∀E:set(A). " +
			"∀k m:num.",
		Hypotheses: []string{
			"algebraically_closed_field(M)",
			"subfield(M,K)",
			"module_site_sheaf(R,field_etale_site(M, K),field_etale_coverage(M, K),F,res)",
			"¬(X=∅)",
			"E∈field_etale_site(M, K).objects",
			"0 < m",
		},
		Conclusion: "cocycles(«TS»(k),m)=coboundaries(«TS»(k),m) ∧ " +
			"cocycles(«TA»(k),m)=coboundaries(«TA»(k),m)",
		Abbrev: Abbrev{
			{Name: "pointsLifts", Text: "λj:I. field_etale_lifts(M,K)"},
			{Name: "pointsPush", Text: "λj:I. field_etale_push"},
			{Name: "terms", Text: "godement_module( " +
				"    R,field_etale_site(M, K),X,«pointsLifts»,«pointsPush»,F,res)"},
			{Name: "restrict", Text: "godement_restriction( " +
				"    R,field_etale_site(M, K),X,«pointsLifts»,«pointsPush»,F,res)"},
			{Name: "TA", Text: "λk:num. " +
				"    galois_cochain_complex( " +
				"        R,M,E,site_stalk(field_etale_site(M, K),field_etale_lifts(M,K),field_etale_push,«terms»(k),«restrict»(k)),site_stalk_action( " +
				"            field_etale_lift_action))"},
			{Name: "TS", Text: "λk:num. " +
				"    godement_complex( " +
				"        R,field_etale_site(M, K),X,«pointsLifts»,«pointsPush»,«terms»(k),«restrict»(k),E)"},
			{Name: "leafRes", Text: "godement_sheaf_restriction( " +
				"    field_etale_site(M, K),X,«pointsLifts»,«pointsPush»,F,res)"},
			{Name: "leaves", Text: "godement_sheaf(field_etale_site(M, K),X,«pointsLifts»,«pointsPush»,F,res)"},
			{Name: "subtreeRes", Text: "λk:num. " +
				"    godement_sheaf_restriction( " +
				"        field_etale_site(M, K),X,«pointsLifts»,«pointsPush»,«terms»(k),«restrict»(k))"},
			{Name: "subtrees", Text: "λk:num. " +
				"    godement_sheaf(field_etale_site(M, K),X,«pointsLifts»,«pointsPush»,«terms»(k),«restrict»(k))"},
		},
	}, func(
		b *Argument,
		ambient field.FieldFact[on.M],
		K *Expr[Set[A]],
		R *Expr[RingOps[B]],
		F *Arrow[Set[A], ModuleOps[B, D]],
		res *Arrow2[fieldEtaleArrow, D, D],
		X *Expr[Set[I]],
		E *Expr[Set[A]],
		k, m *Expr[Nat],
		closed, base, sheaf, nonempty, obj, positive Fact,
	) {
		type LeafFamily = Fun[Prod[I, Fun[A, A]], fieldStalkValue]
		type SubtreeFamily = Fun[Prod[I, Fun[A, A]], Set[Prod[Set[A], Prod[Fun[A, A], fieldGodementClass]]]]
		M := b.TermAs[FieldOps[A]]("M")
		C := b.TermAs[category.CategoryOps[Set[A], fieldEtaleArrow]]("field_etale_site(M, K)")
		J := b.TermAs[Fun2[Set[A], Set[fieldEtaleArrow], Bool]]("field_etale_coverage(M, K)")
		P := b.TermAs[Fun3[I, Set[A], Fun[A, A], Bool]]("«pointsLifts»")
		push := b.TermAs[Fun3[I, fieldEtaleArrow, Fun[A, A], Fun[A, A]]]("«pointsPush»")
		zero := b.TermAs[Nat]("0")
		cover := b.Have(
			"the field site carries its coverage",
			"coverage(field_etale_site(M, K),field_etale_coverage(M, K))",
			By(ambient, closed, base, At(field_etale_site.FieldEtaleCoverageOn, M, K)))
		points := b.Have(
			"the nonempty family of repeated points is conservative",
			"conservative_points( "+
				"    field_etale_site(M, K),field_etale_coverage(M, K),X,«pointsLifts»,«pointsPush»)",
			By(ambient, closed, base, nonempty, field_etale_site.FieldEtaleSite.Read(ambient).At(K)))
		presheaf := b.Have(
			"the coefficients form a module presheaf",
			"module_site_presheaf(R,field_etale_site(M, K),F,res)",
			By(sheaf, site.ModuleSiteSheafDef.At(R, C, J, F, res)))
		levelSheaves := b.Have(
			"every term of the Godement resolution is a sheaf",
			"∀k:num. "+
				"    module_site_sheaf( "+
				"        R,field_etale_site(M, K),field_etale_coverage(M, K),«terms»(k),«restrict»(k))",
			b.ForEach(func(k *Expr[Nat]) Action {
				return By(
					cover,
					site_points.ConservativePointsArePoints.Read(points),
					presheaf,
					At(godement_terms.GodementLevelsSheaves, R, C, J, X, P, push, F, res, k))
			}))
		levelPresheaves := b.Have(
			"every term is a module presheaf",
			"∀k:num. module_site_presheaf(R,field_etale_site(M, K),«terms»(k),«restrict»(k))",
			By(levelSheaves, site.ModuleSiteSheafDef))
		b.Show(
			"both cohomology constructions are exact on the Godement terms in positive degrees",
			Derive(func(c *Argument) {
				c.Cases(c.Term("k=0"))
				c.When(
					"the degree-zero term is families of leaf germs",
					func(d *Argument, equal Fact) {
						term := d.TermAs[Fun[Set[A], ModuleOps[B, fieldGodementClass]]]("«terms»(0)")
						rt := d.TermAs[Fun2[fieldEtaleArrow, fieldGodementClass, fieldGodementClass]]("«restrict»(0)")
						φ, iso := d.ObtainAs[Fun2[Set[A], fieldGodementClass, LeafFamily]](
							"choose the natural leaf-germ isomorphism",
							"∃φ:(set(A)→set(prod(num,num→prod(I,A→A))→prod(set(A),prod(A→A,D)))→( "+
								"        prod(I,A→A)→set(prod(set(A),prod(A→A,D))))).site_sheaf_map( "+
								"    R,field_etale_site(M, K),«terms»(0),«restrict»(0),«leaves»,«leafRes»,φ) ∧ "+
								"(∀U:set(A). "+
								"    U∈field_etale_site(M, K).objects ⇒ module_isomorphism(R,«terms»(0,U),«leaves»(U),φ(U)))",
							By(
								cover,
								site_points.ConservativePointsArePoints.Read(points),
								presheaf,
								At(godement_terms.GodementLevelGermIsomorphisms, R, C, J, X, P, push, F, res, zero)))
						acyclic := d.Have(
							"the sheaf cohomology of the leaf germ term vanishes in positive degrees",
							"sheaf_acyclic(R,field_etale_site(M, K),X,«pointsLifts»,«pointsPush»,«terms»(0),«restrict»(0))",
							By(
								cover,
								site_points.ConservativePointsArePoints.Read(points),
								presheaf,
								levelPresheaves.At(zero),
								iso,
								At(godement_acyclic.GodementAcyclicFromGermFamilies, R, C, J, X, P, push, F, res, term, rt, φ)))
						d.Show(
							"apply both acyclicity results at degree m",
							Simp(Fwd(equal)),
							SplitConj(
								Case(
									"positive sheaf cohomology vanishes",
									By(acyclic, obj, positive, sheaf_cohomology.SheafAcyclicDef.At(R, C, X, P, push, term, rt))),
								Case(
									"positive absolute cohomology vanishes",
									By(
										ambient,
										closed,
										base,
										levelSheaves.At(zero),
										nonempty,
										presheaf,
										iso,
										obj,
										positive,
										At(fieldEtaleAbsoluteAcyclicFromGermFamilies, M, K, R, term, rt, F, res, X, φ, E, m))),
							))
					})
				c.Otherwise(
					"a successor term is families of subtree germs",
					func(d *Argument, nonzero Fact) {
						q, equal := d.ObtainAs[Nat](
							"write the degree as a successor",
							"∃q:num. k=q+1",
							Derive(func(e *Argument) {
								e.Take(e.TermAs[Nat]("k-1"))
								e.Show(
									"subtracting one gives the predecessor",
									ByArith(nonzero))
							}))
						next := d.TermAs[Nat]("q+1")
						previous := d.TermAs[Fun[Set[A], ModuleOps[B, fieldGodementClass]]]("«terms»(q)")
						rprevious := d.TermAs[Fun2[fieldEtaleArrow, fieldGodementClass, fieldGodementClass]](
							"«restrict»(q)")
						term := d.TermAs[Fun[Set[A], ModuleOps[B, fieldGodementClass]]]("«terms»(q+1)")
						rt := d.TermAs[Fun2[fieldEtaleArrow, fieldGodementClass, fieldGodementClass]]("«restrict»(q+1)")
						φ, iso := d.ObtainAs[Fun2[Set[A], fieldGodementClass, SubtreeFamily]](
							"choose the natural subtree-germ isomorphism",
							"∃φ:(set(A)→set(prod(num,num→prod(I,A→A))→prod(set(A),prod(A→A,D)))→(prod(I,A→A)→set(prod( "+
								"                set(A),prod(A→A,set(prod(num,num→prod(I,A→A))→prod(set(A),prod(A→A,D)))))))).site_sheaf_map( "+
								"    R,field_etale_site(M, K),«terms»(q+1),«restrict»(q+1),«subtrees»(q),«subtreeRes»(q),φ) ∧ "+
								"(∀U:set(A). "+
								"    U∈field_etale_site(M, K).objects ⇒ module_isomorphism(R,«terms»(q+1,U),«subtrees»(q,U),φ(U)))",
							By(
								cover,
								site_points.ConservativePointsArePoints.Read(points),
								presheaf,
								At(godement_terms.GodementLevelGermIsomorphisms, R, C, J, X, P, push, F, res, q)))
						acyclic := d.Have(
							"the sheaf cohomology of the subtree germ term vanishes in positive degrees",
							"sheaf_acyclic(R,field_etale_site(M, K),X,«pointsLifts»,«pointsPush»,«terms»(q+1),«restrict»(q+1))",
							By(
								cover,
								site_points.ConservativePointsArePoints.Read(points),
								levelPresheaves.At(q),
								levelPresheaves.At(next),
								iso,
								At(
									godement_acyclic.GodementAcyclicFromGermFamilies,
									R,
									C,
									J,
									X,
									P,
									push,
									previous,
									rprevious,
									term,
									rt,
									φ)))
						d.Show(
							"apply both acyclicity results at degree m",
							Simp(Fwd(equal)),
							SplitConj(
								Case(
									"positive sheaf cohomology vanishes",
									By(acyclic, obj, positive, sheaf_cohomology.SheafAcyclicDef.At(R, C, X, P, push, term, rt))),
								Case(
									"positive absolute cohomology vanishes",
									By(
										ambient,
										closed,
										base,
										levelSheaves.At(next),
										nonempty,
										levelPresheaves.At(q),
										iso,
										obj,
										positive,
										At(
											fieldEtaleAbsoluteAcyclicFromGermFamilies, M, K, R, term, rt, previous, rprevious, X, φ, E, m))),
							))
					})
			}))
	}),
})}

// fieldEtaleAbsoluteAcyclicFromGermFamilies — a sheaf isomorphic to a sheaf of
// families of germs has no Galois cohomology in positive degrees: the sheaf of
// families is Čech-acyclic.
var fieldEtaleAbsoluteAcyclicFromGermFamilies = fieldEtaleAbsoluteAcyclicFromGermFamiliesThm{family.Add(registry.ProofEntry{
	Name: "fieldEtaleAbsoluteAcyclicFromGermFamilies", Key: "prop_25d2d43d5b155847",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). " +
			"∀K:set(A). " +
			"∀R:ring_ops(B). " +
			"∀F:(set(A) → module_ops(B, D)). " +
			"∀res:(morphism_triple(set(A), A → A) → D → D). " +
			"∀G:(set(A)→module_ops(B,E)). " +
			"∀rest:(morphism_triple(set(A), A → A)→E→E). " +
			"∀X:set(I). " +
			"∀φ:(set(A)→D→(prod(I,A→A)→set(prod(set(A),prod(A→A,E))))). " +
			"∀E:set(A). " +
			"∀n:num.",
		Hypotheses: []string{
			"algebraically_closed_field(M)",
			"subfield(M,K)",
			"module_site_sheaf(R,field_etale_site(M, K),field_etale_coverage(M, K),F,res)",
			"¬(X=∅)",
			"module_site_presheaf(R,field_etale_site(M, K),G,rest)",
			"site_sheaf_map(R,field_etale_site(M, K),F,res,«families»,«familyRes»,φ)",
			"∀U:set(A). U∈field_etale_site(M, K).objects ⇒ module_isomorphism(R,F(U),«families»(U),φ(U))",
			"E∈field_etale_site(M, K).objects",
			"0<n",
		},
		Conclusion: "cocycles(«sourceAbs»,n)=coboundaries(«sourceAbs»,n)",
		Abbrev: Abbrev{
			{Name: "back", Text: "λU:set(A). inverse_on(F(U).carrier,φ(U))"},
			{Name: "pointFamily", Text: "λj:I. field_etale_lifts(M, K)"},
			{Name: "pushFamily", Text: "λj:I. field_etale_push"},
			{Name: "families", Text: "godement_sheaf( " +
				"    field_etale_site(M, K),X,«pointFamily»,«pushFamily»,G,rest)"},
			{Name: "familyRes", Text: "godement_sheaf_restriction( " +
				"    field_etale_site(M, K),X,«pointFamily»,«pushFamily»,G,rest)"},
			{Name: "familyStalk", Text: "site_stalk( " +
				"    field_etale_site(M, K),field_etale_lifts(M, K),field_etale_push,«families»,«familyRes»)"},
			{Name: "familyAbs", Text: "galois_cochain_complex(R,M,E,«familyStalk»,site_stalk_action( " +
				"        field_etale_lift_action))"},
			{Name: "stalk", Text: "site_stalk(field_etale_site(M, K), " +
				"    field_etale_lifts(M, K), " +
				"    field_etale_push, " +
				"    F, " +
				"    res)"},
			{Name: "sourceAbs", Text: "galois_cochain_complex(R,M,E,«stalk»,site_stalk_action( " +
				"        field_etale_lift_action))"},
		},
	}, func(
		b *Argument,
		ambient field.FieldFact[on.M],
		K *Expr[Set[A]],
		R *Expr[RingOps[B]],
		F *Arrow[Set[A], ModuleOps[B, D]],
		res *Arrow2[fieldEtaleArrow, D, D],
		G *Arrow[Set[A], ModuleOps[B, targetSection]],
		rest *Arrow2[fieldEtaleArrow, targetSection, targetSection],
		X *Expr[Set[I]],
		φ *Arrow2[Set[A], D, Fun[Prod[I, Fun[A, A]], Set[Prod[Set[A], Prod[Fun[A, A], targetSection]]]]],
		E *Expr[Set[A]],
		n *Expr[Nat],
		closed, base, sheaf, nonempty, presheaf, natural, isos, obj, positive Fact,
	) {
		type Family = Fun[Prod[I, Fun[A, A]], Set[Prod[Set[A], Prod[Fun[A, A], targetSection]]]]
		M := b.TermAs[FieldOps[A]]("M")
		C := b.TermAs[category.CategoryOps[Set[A], fieldEtaleArrow]]("field_etale_site(M, K)")
		J := b.TermAs[Fun2[Set[A], Set[fieldEtaleArrow], Bool]]("field_etale_coverage(M, K)")
		P := b.TermAs[Fun3[I, Set[A], Fun[A, A], Bool]]("«pointFamily»")
		push := b.TermAs[Fun3[I, fieldEtaleArrow, Fun[A, A], Fun[A, A]]]("«pushFamily»")
		GF := b.TermAs[Fun[Set[A], ModuleOps[B, Family]]]("«families»")
		Gr := b.TermAs[Fun2[fieldEtaleArrow, Family, Family]]("«familyRes»")
		inverse := b.TermAs[Fun2[Set[A], Family, D]]("«back»")
		cover := b.Have(
			"nonempty families define the field site coverage",
			"coverage(field_etale_site(M, K),field_etale_coverage(M, K))",
			By(ambient, closed, base, At(field_etale_site.FieldEtaleCoverageOn, M, K)))
		cat := b.Have(
			"the field site is a category",
			"category(field_etale_site(M, K))",
			By(cover, site.CoverageDef.At(C, J)))
		point := b.Have(
			"the repeated family of points is conservative",
			"conservative_points( "+
				"    field_etale_site(M, K),field_etale_coverage(M, K),X,«pointFamily»,«pushFamily»)",
			By(ambient, closed, base, nonempty, field_etale_site.FieldEtaleSite.Read(ambient).At(K)))
		decomp := b.Have(
			"covering tuples admit overlap decompositions",
			"decomposable_coverage(field_etale_site(M, K),field_etale_coverage(M, K))",
			By(ambient, closed, base, nonempty, field_etale_site.FieldEtaleSite.Read(ambient).At(K)))
		points := b.Have(
			"the members of the family are points",
			Statement{
				Binders: "∀j:I.",
				Hypotheses: []string{
					"j ∈ X",
				},
				Conclusion: "site_point(field_etale_site(M, K), " +
					"    field_etale_coverage(M, K), " +
					"    «pointFamily»(j), " +
					"    «pushFamily»(j))",
			},
			By(point, site_points.ConservativePointsDef.At(C, J, X, P, push)))
		germSheaf := b.Have(
			"the families of germs form a sheaf",
			"module_site_sheaf(R,field_etale_site(M, K),field_etale_coverage(M, K),«families»,«familyRes»)",
			By(cover, points, presheaf, At(godement_acyclic.GodementAcyclic, R, C, J, X, P, push, G, rest)))
		cech := b.Have(
			"the sheaf of families of germs is Čech-acyclic",
			"cech_acyclic(R,field_etale_site(M, K),field_etale_coverage(M, K),«families»,«familyRes»)",
			By(
				decomp,
				points,
				presheaf,
				At(godement_germ_families.GodementCechAcyclic, R, C, J, X, P, push, G, rest)))
		exact := b.Have(
			"the absolute cochains of the sheaf of families have vanishing positive cohomology",
			"cocycles(«familyAbs»,n)=coboundaries(«familyAbs»,n)",
			By(
				ambient,
				closed,
				base,
				germSheaf,
				cech,
				obj,
				positive,
				At(fieldEtaleCechAcyclicGalois, M, K, R, GF, Gr, E, n)))
		backIso := b.Have(
			"the inverse of the comparison of sheaves is an isomorphism of presheaves",
			"site_sheaf_isomorphism(R,field_etale_site(M, K),«families»,«familyRes»,F,res,«back»)",
			By(
				cat,
				natural,
				isos,
				b.Unfolded(sheaf, site.ModuleSiteSheafDef),
				site.SiteSheafIsomorphismDef.At(R, C, F, res, GF, Gr, φ),
				At(site.SiteSheafIsomorphismInverse, R, C, F, res, GF, Gr, φ)))
		back := b.Have(
			"so it is natural and pointwise an isomorphism",
			"site_sheaf_map(R,field_etale_site(M, K),«families»,«familyRes»,F,res,«back») ∧ "+
				"(∀U:set(A). "+
				"    U∈field_etale_site(M, K).objects ⇒ module_isomorphism(R,«families»(U),F(U),«back»(U)))",
			By(backIso, site.SiteSheafIsomorphismDef.At(R, C, GF, Gr, F, res, inverse)))
		b.Show(
			"transport the vanishing along the inverse isomorphism",
			By(
				ambient,
				closed,
				base,
				germSheaf,
				sheaf,
				back,
				obj,
				exact,
				At(fieldEtaleAbsoluteTransportExactness, M, K, R, GF, Gr, F, res, inverse, E, n)))
	}),
})}
