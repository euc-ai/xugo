package acyclic_resolution

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/category/category"
	"github.com/euc-ai/xugo/library/proofs/category/site/sheaf_cohomology"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/category/site/site_points"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/registry"
)

// AcyclicResolutionComparisonNaturality — the comparison of a resolution
// commutes with a map of resolutions over a map of sheaves, and with the
// restriction along a morphism into U.
var AcyclicResolutionComparisonNaturality = acyclicResolutionComparisonNaturalityThm{family.Add(registry.ProofEntry{
	Name: "AcyclicResolutionComparisonNaturality",
	Key:  "prop_a530bd178b5e2384",
	Build: family.Sections(Statement{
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
		Abbrev: Abbrev{
			{Name: "cyclesPrime", Text: "λj:num. λW:A. " +
				"    restrict_module(complex_module(E'(W),j),cocycles(E'(W),j))"},
			{Name: "compareAt", Text: "sheaf_resolution_comparison(R,C,X,P,a,F,res,E,r,ε)"},
			{Name: "comparePrime", Text: "sheaf_resolution_comparison(R,C,X,P,a,F',res',E',r',ε',U)"},
			{Name: "sectionAt", Text: "godement_section_class(R,C,X,P,a,F,res)"},
			{Name: "sectionPrime", Text: "godement_section_class(R,C,X,P,a,F',res',U)"},
			{Name: "cycleClassAt", Text: "λW:A. λj:num. " +
				"    godement_section_class(R,C,X,P,a,«resCycles»(j),r(j),W)"},
			{Name: "cycleClassPrime", Text: "λj:num. " +
				"    godement_section_class(R,C,X,P,a,«cyclesPrime»(j),r'(j),U)"},
			{Name: "cycleGodement", Text: "λW:A. λj:num. godement_complex(R,C,X,P,a,«resCycles»(j),r(j),W)"},
			{Name: "cycleGodementPrime", Text: "λj:num. godement_complex(R,C,X,P,a,«cyclesPrime»(j),r'(j),U)"},
			{Name: "footGodement", Text: "godement_complex(R,C,X,P,a,F,res)"},
			{Name: "footGodementPrime", Text: "godement_complex(R,C,X,P,a,F',res',U)"},
			{Name: "footCoefficient", Text: "λm:num. godement_complex_map(R,C,X,P,a,F',res',U,φ)"},
			{Name: "cycleCoefficient", Text: "λj m:num. " +
				"    godement_complex_map(R,C,X,P,a,«cyclesPrime»(j),r'(j),U,e(j))"},
			{Name: "footRestriction", Text: "λm:num. " +
				"λγ:(num → set(prod(num,num → prod(I,Z)) → prod(A,prod(Z,D)))). " +
				"λq:num. " +
				"    godement_restriction(R,C,X,P,a,F,res,q,g,γ(q))"},
			{Name: "cycleRestriction", Text: "λj m:num. " +
				"λγ:(num → set(prod(num,num → prod(I,Z)) → prod(A,prod(Z,H)))). " +
				"λq:num. " +
				"    godement_restriction(R,C,X,P,a,«resCycles»(j),r(j),q,g,γ(q))"},
			{Name: "coefficientClass", Text: "λj:num. cohomology_map(E'(U),λq:num. e(q,U),j,c)"},
			{Name: "restrictedClass", Text: "λj:num. cohomology_map(E(V),λq:num. r(q,g),j,c)"},
			{Name: "towerAt", Text: "λW:A. " +
				"    coconnecting_tower(«footGodement»(W),«cycleGodement»(W), " +
				"        λj:num. godement_complex(R,C,X,P,a,«complexTerm»(j),r(j),W), " +
				"        λj m:num. godement_complex_map(R,C,X,P,a,«complexTerm»(j),r(j),W,λT:A. λv:H. v), " +
				"        λj m:num. godement_complex_map(R,C,X,P,a,«resCycles»(j+1),r(j+1),W,λT:A. E(T).d(j)), " +
				"        λm:num. godement_complex_map(R,C,X,P,a,«complexTerm»(0),r(0),W,ε))"},
			{Name: "termPrime", Text: "λj:num. λW:A. complex_module(E'(W),j)"},
			{Name: "towerPrime", Text: "coconnecting_tower(«footGodementPrime»,«cycleGodementPrime», " +
				"    λj:num. godement_complex(R,C,X,P,a,«termPrime»(j),r'(j),U), " +
				"    λj m:num. godement_complex_map(R,C,X,P,a,«termPrime»(j),r'(j),U,λT:A. λv:N. v), " +
				"    λj m:num. godement_complex_map(R,C,X,P,a,«cyclesPrime»(j+1),r'(j+1),U,λT:A. E'(T).d(j)), " +
				"    λm:num. godement_complex_map(R,C,X,P,a,«termPrime»(0),r'(0),U,ε'))"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		return comparisonNaturality(ctx, headline)
	}),
	Reading: "No acyclicity is asked: the comparison is defined, and natural, for any resolution " +
		"with locally exact rows, and it is an isomorphism where AcyclicResolutionComparison's " +
		"acyclicity holds. The map of resolutions e is site_resolution_map's, asked at every object, " +
		"not only over U, since the Godement complexes read the sheaves at every object. The " +
		"restriction formula applies along any morphism g into U, the Godement side by the " +
		"restriction of the Godement sheaves in each degree.",
})}

func comparisonNaturality(ctx *Script, headline string) *GoalStackNode {
	cocycleMap := resolutionCocycleMap(ctx).AsFact()
	coefficient := coefficientTower(ctx, cocycleMap).AsFact()
	restriction := restrictionTower(ctx).AsFact()
	return ctx.Theorem(headline, func(
		b *Argument,
		R *Expr[RingOps[B]], C *Expr[CategoryOps[A, M]], J *Arrow2[A, Set[M], Bool],
		X *Expr[Set[I]], P *Expr[Fun3[I, A, Z, Bool]], a *Expr[Fun3[I, M, Z, Z]],
		F *Arrow[A, ModuleOps[B, D]], res *Arrow2[M, D, D],
		E *Arrow[A, ComplexOps[B, H]], r *Expr[Fun3[Nat, M, H, H]], ε *Arrow2[A, D, H],
		U *Expr[A], k *Expr[Nat], c *Expr[Set[H]],
		cover, conservative, sheaf, resolved, object, class Fact,
	) {
		complex := b.Have(
			"the resolution is a complex of sheaves",
			"site_sheaf_complex(R,C,J,E,r)",
			By(site.ResolutionComplex.Read(resolved)))
		source := b.Have(
			"sections over U form a cochain complex",
			"cochain_complex(R,E(U))",
			By(object, site.SheafComplexCochainComplex.Read(complex).AsFact().At(U)))
		zero := b.TermAs[Nat]("0")
		b.Cases(b.Term("k = 0"))
		b.When(
			"degree zero is computed by the augmentation",
			func(d *Argument, degree Fact) {
				d.Do(degree.Rw())
				zeroClass := class
				u, from := d.ObtainAs[D](
					"choose a section whose augmentation represents c",
					"∃u:D. u ∈ F(U).carrier ∧ ε(U,u) ∈ c",
					By(resolved, object, zeroClass, ResolutionZeroClassSection.At(R, C, J, F, res, E, r, ε, U, c)))
				sourceValue := d.Have(
					"the comparison is the Godement class of that section",
					"«compareAt»(U,0,c) = «sectionAt»(U,u)",
					By(
						cover,
						conservative,
						sheaf,
						resolved,
						object,
						zeroClass,
						from,
						ResolutionComparisonZeroValue.At(R, C, J, X, P, a, F, res, E, r, ε, U, c, u)))
				d.Do(SplitConj(
					Case(
						"the augmentation commutes with a map of resolutions",
						Derive(func(e *Argument) {
							m := fixResolutionMap(e)
							Q := e.TermAs[ComplexOps[B, N]]("E'(U)")
							f := e.TermAs[Fun2[Nat, H, N]]("λj:num. e(j,U)")
							target := e.Have(
								"sections of the target resolution form a complex",
								"cochain_complex(R,E'(U))",
								By(object, site.SheafComplexCochainComplex.Read(m.complex).AsFact().At(U)))
							cochain := e.Have(
								"the section map is a cochain map",
								"cochain_map(R,E(U),E'(U),λj:num. e(j,U))",
								By(object, site.SheafComplexMapCochainMap.Read(m.complexMap).AsFact().At(U)))
							image := e.Have(
								"the image class is represented by the image of the augmentation",
								"«coefficientClass»(0) ∈ cohomology(E'(U),0) ∧ e(0,U,ε(U,u)) ∈ «coefficientClass»(0)",
								By(
									zeroClass,
									from,
									target,
									cochain,
									cochain_complex.CohomologyMapRepresentative.Read(source).AsFact().At(
										Q, f, zero, c, e.TermAs[H]("ε(U,u)"))))
							commutes := e.Have(
								"the image augmentation equals the augmentation of the image section",
								"e(0,U,ε(U,u)) = ε'(U,φ(U,u))",
								By(object, from, m.augmentation.At(U, u)))
							v := e.TermAs[G]("φ(U,u)")
							linear := e.Have(
								"the coefficient map is linear on sections over U",
								"module_homomorphism(R,F(U),F'(U),φ(U))",
								By(object, site.SheafMapLinear.Read(m.sheafMap).AsFact().At(U)))
							vIn := e.Have(
								"the image section belongs to the target sheaf over U",
								"φ(U,u) ∈ F'(U).carrier",
								By(from, module_homomorphism.HomIn.Read(linear).AsFact().At(u)))
							targetValue := e.Have(
								"the target comparison is the class of the image section",
								"«comparePrime»(0,«coefficientClass»(0)) = «sectionPrime»(φ(U,u))",
								By(
									cover,
									conservative,
									m.sheaf,
									m.resolved,
									object,
									image,
									vIn,
									commutes,
									ResolutionComparisonZeroValue.At(R, C, J, X, P, a, m.F, m.res, m.E, m.r, m.ε, U,
										e.TermAs[Set[N]]("«coefficientClass»(0)"), v)))
							natural := e.Have(
								"the Godement coefficient map takes the section class to the image section class",
								"cohomology_map(«footGodementPrime»,«footCoefficient»,0,«sectionAt»(U,u)) = «sectionPrime»(φ(U,u))",
								By(
									cover,
									conservative,
									sheaf,
									m.sheaf,
									m.sheafMap,
									object,
									from,
									sheaf_cohomology.GodementZeroSectionsNaturality.At(
										R, C, J, X, P, a, F, res, m.F, m.res, m.φ, U, u)))
							e.Show(
								"both coefficient comparisons give the class of the image section",
								By(sourceValue, targetValue, natural))
						})),
					Case(
						"the augmentation commutes with restriction",
						Derive(func(e *Argument) {
							V, g := e.FixAs[A]("V"), e.FixAs[M]("g")
							arrow := e.Assume()
							Vin := e.Have(
								"V is an object of the site",
								"V ∈ C.objects",
								By(Normalized, arrow, category.MorphismEnds.Read(site.CoverageCategory.Read(cover)).AsFact().At(g)))
							target := e.Have(
								"sections over V form a cochain complex",
								"cochain_complex(R,E(V))",
								By(Vin, site.SheafComplexCochainComplex.Read(complex).AsFact().At(V)))
							cochain := e.Have(
								"restriction gives a cochain map of the sections",
								"cochain_map(R,E(U),E(V),λj:num. r(j,g))",
								By(Normalized, complex, arrow, site.SheafComplexRestrictionCochainMap.At(R, C, J, E, r, g)))
							image := e.Have(
								"the image class is represented by the restricted augmentation",
								"«restrictedClass»(0) ∈ cohomology(E(V),0) ∧ r(0,g,ε(U,u)) ∈ «restrictedClass»(0)",
								By(
									zeroClass,
									from,
									target,
									cochain,
									cochain_complex.CohomologyMapRepresentative.Read(source).AsFact().At(
										E.Apply(V), e.TermAs[Fun2[Nat, H, H]]("λj:num. r(j,g)"), zero, c, e.TermAs[H]("ε(U,u)"))))
							augMap := e.Have(
								"the augmentation gives a map from F to the zero cocycles",
								"site_sheaf_map(R,C,F,res,«resCycles»(0),r(0),ε)",
								By(site.SheafIsomorphismMap.Read(site.ResolutionAugmentation.Read(resolved))))
							commutes := e.Have(
								"the restricted augmentation equals the augmentation of the restricted section",
								"r(0,g,ε(U,u)) = ε(V,res(g,u))",
								By(Normalized, arrow, from, site.SheafMapNatural.Read(augMap).AsFact().At(g, u)))
							v := e.TermAs[D]("res(g,u)")
							linear := e.Have(
								"restriction is linear from sections over U to sections over V",
								"module_homomorphism(R,F(U),F(V),res(g))",
								By(
									Normalized,
									arrow,
									site.ModulePresheafLinear.Read(site.ModuleSheafPresheaf.Read(sheaf)).AsFact().At(g)))
							vIn := e.Have(
								"the restricted section belongs to the sheaf over V",
								"res(g,u) ∈ F(V).carrier",
								By(from, module_homomorphism.HomIn.Read(linear).AsFact().At(u)))
							targetValue := e.Have(
								"the target comparison is the class of the restricted section",
								"«compareAt»(V,0,«restrictedClass»(0)) = «sectionAt»(V,res(g,u))",
								By(
									cover,
									conservative,
									sheaf,
									resolved,
									Vin,
									image,
									vIn,
									commutes,
									ResolutionComparisonZeroValue.At(R, C, J, X, P, a, F, res, E, r, ε, V,
										e.TermAs[Set[H]]("«restrictedClass»(0)"), v)))
							natural := e.Have(
								"Godement restriction takes the section class to the restricted section class",
								"cohomology_map(«footGodement»(V),«footRestriction»,0,«sectionAt»(U,u)) = «sectionAt»(V,res(g,u))",
								By(
									cover,
									conservative,
									sheaf,
									arrow,
									from,
									sheaf_cohomology.GodementSectionClassRestriction.At(R, C, J, X, P, a, F, res, g, u)))
							e.Show(
								"both restriction comparisons give the class of the restricted section",
								By(sourceValue, targetValue, natural))
						}))))
			})
		b.Otherwise(
			"positive degree is computed by the connecting tower",
			func(d *Argument, nonzero Fact) {
				n, degree := d.ObtainAs[Nat](
					"a positive degree has a predecessor",
					"∃n:num. k = n+1",
					By(nonzero, nat_arith.NonzeroIsSucc.At(k), nat_arith.Add1))
				d.Do(degree.Rw())
				rank := d.TermAs[Nat]("n+1")
				positiveClass := class
				u, from := d.ObtainAs[H](
					"choose a cocycle representing c",
					"∃u:H. u ∈ c ∧ u ∈ cocycles(E(U),n+1)",
					By(positiveClass, cochain_complex.CohomologyClassRepresentative.Read(source).At(rank, c)))
				value := d.Have(
					"the comparison evaluates the tower on the cocycle section class",
					"«compareAt»(U,n+1,c) = «towerAt»(U,n,0,«cycleClassAt»(U,n+1,u))",
					By(
						cover,
						conservative,
						sheaf,
						resolved,
						object,
						positiveClass,
						from,
						ResolutionComparisonPositiveValue.At(R, C, J, X, P, a, F, res, E, r, ε, U, n, c, u)))
				points := site_points.ConservativePointsArePoints.Read(conservative)
				cycle := d.TermAs[Fun[A, ModuleOps[B, H]]]("«resCycles»(n+1)")
				rankRestriction := d.TermAs[Fun2[M, H, H]]("r(n+1)")
				cycleAtU := d.TermAs[ModuleOps[B, H]]("«resCycles»(n+1,U)")
				sourceRows := d.Conjuncts(
					GroupPremises(cover, sheaf, resolved, ResolutionKernelRows.At(R, C, J, F, res, E, r, ε)),
					"the ordinary source rows are short exact",
					"the augmented source row is short exact")
				cycleSheaf := site.ShortExactQuotientSheaf.Read(d.Simplified(sourceRows[0].At(n)))
				cycleIn := d.Have(
					"the representative belongs to the cocycle sheaf over U",
					"u ∈ «resCycles»(n+1,U).carrier",
					By(
						from,
						module_record.RestrictModuleFields.At(d.TermAs[ModuleOps[B, H]]("«complexTerm»(n+1,U)"),
							d.TermAs[Set[H]]("cocycles(E(U),n+1)"))))
				GZ := d.TermAs[ComplexOps[B, resolutionGodementCochain[H]]]("«cycleGodement»(U,n+1)")
				classModule := d.TermAs[ModuleOps[B, Set[resolutionGodementCochain[H]]]](
					"cohomology_module(«cycleGodement»(U,n+1),0)")
				alpha := d.TermAs[Fun[H, Set[resolutionGodementCochain[H]]]]("«cycleClassAt»(U,n+1)")
				linear := d.Have(
					"the section-class identification is linear",
					"module_homomorphism( "+
						"    R,«resCycles»(n+1,U),cohomology_module(«cycleGodement»(U,n+1),0),«cycleClassAt»(U,n+1))",
					By(
						cover,
						conservative,
						cycleSheaf,
						object,
						sheaf_cohomology.GodementZeroSections.At(R, C, J, X, P, a, cycle, rankRestriction, U),
						module_homomorphism.ModuleIsomorphismDef.At(R, cycleAtU, classModule, alpha)))
				startClass := d.Have(
					"the first connecting map starts at this degree-zero cocycle class",
					"«cycleClassAt»(U,n+1,u) ∈ cohomology(«cycleGodement»(U,n+1),0)",
					By(
						cycleIn,
						module_homomorphism.HomIn.Read(linear).AsFact().At(u),
						cochain_complex.CohomologyClassCarrier.At(GZ, zero)))
				s := d.TermAs[Set[resolutionGodementCochain[H]]]("«cycleClassAt»(U,n+1,u)")
				d.Do(SplitConj(
					Case(
						"a map of resolutions commutes with the connecting tower",
						Derive(func(e *Argument) {
							m := fixResolutionMap(e)
							target := e.Have(
								"sections of the target form a cochain complex",
								"cochain_complex(R,E'(U))",
								By(object, site.SheafComplexCochainComplex.Read(m.complex).AsFact().At(U)))
							cochain := e.Have(
								"the maps on sections give a cochain map",
								"cochain_map(R,E(U),E'(U),λj:num. e(j,U))",
								By(object, site.SheafComplexMapCochainMap.Read(m.complexMap).AsFact().At(U)))
							f := e.TermAs[Fun2[Nat, H, N]]("λj:num. e(j,U)")
							image := e.Have(
								"the image cocycle represents the induced cohomology class",
								"«coefficientClass»(n+1) ∈ cohomology(E'(U),n+1) ∧ e(n+1,U,u) ∈ «coefficientClass»(n+1)",
								By(
									positiveClass,
									from,
									target,
									cochain,
									cochain_complex.CohomologyMapRepresentative.Read(source).AsFact().At(
										e.TermAs[ComplexOps[B, N]]("E'(U)"), f, rank, c, u)))
							targetValue := e.Have(
								"the target comparison evaluates its tower on the image cocycle class",
								"«comparePrime»(n+1,«coefficientClass»(n+1)) = «towerPrime»(n,0,«cycleClassPrime»(n+1,e(n+1,U,u)))",
								By(
									cover,
									conservative,
									m.sheaf,
									m.resolved,
									object,
									image,
									ResolutionComparisonPositiveValue.At(R, C, J, X, P, a, m.F, m.res, m.E, m.r, m.ε, U, n,
										e.TermAs[Set[N]]("«coefficientClass»(n+1)"), e.TermAs[N]("e(n+1,U,u)"))))
							targetRows := e.Conjuncts(
								GroupPremises(cover, m.sheaf, m.resolved,
									ResolutionKernelRows.At(R, C, J, m.F, m.res, m.E, m.r, m.ε)),
								"the ordinary target rows are short exact",
								"the augmented target row is short exact")
							targetCycles := site.ShortExactQuotientSheaf.Read(e.Simplified(targetRows[0].At(n)))
							cycleMorphism := e.Have(
								"the resolution map restricts to a map of cocycle sheaves",
								"site_sheaf_map(R,C,«resCycles»(n+1),r(n+1),«cyclesPrime»(n+1),r'(n+1),e(n+1))",
								By(complex, m.complex, m.complexMap, cocycleMap.At(R, C, J, E, r, m.E, m.r, m.e, rank)))
							input := e.Have(
								"the Godement coefficient map takes the tower input to the image cocycle class",
								"cohomology_map(«cycleGodementPrime»(n+1),«cycleCoefficient»(n+1),0,«cycleClassAt»(U,n+1,u)) = "+
									"«cycleClassPrime»(n+1,e(n+1,U,u))",
								By(
									cover,
									conservative,
									cycleSheaf,
									targetCycles,
									cycleMorphism,
									object,
									cycleIn,
									sheaf_cohomology.GodementZeroSectionsNaturality.At(R, C, J, X, P, a, cycle, rankRestriction,
										e.TermAs[Fun[A, ModuleOps[B, N]]]("«cyclesPrime»(n+1)"),
										e.TermAs[Fun2[M, N, N]]("r'(n+1)"), e.TermAs[Fun2[A, H, N]]("e(n+1)"), U, u)))
							towers := e.Have(
								"the coefficient cochain maps commute with the connecting towers",
								"cohomology_map(«footGodementPrime»,«footCoefficient»,n+1,«towerAt»( "+
									"        U,n,0,«cycleClassAt»(U,n+1,u))) = "+
									"«towerPrime»(n,0,cohomology_map( "+
									"        «cycleGodementPrime»(n+1),«cycleCoefficient»(n+1),0,«cycleClassAt»(U,n+1,u)))",
								By(
									cover,
									points,
									sheaf,
									m.sheaf,
									resolved,
									m.resolved,
									m.mapOfResolutions,
									object,
									startClass,
									coefficient.At(R, C, J, X, P, a, F, res, E, r, ε, m.F, m.res, m.E, m.r, m.ε, m.φ, m.e, U, n, s)))
							e.Show(
								"the coefficient map of towers gives the coefficient square of comparisons",
								By(value, targetValue, input, towers))
						})),
					Case(
						"restriction commutes with the connecting tower",
						Derive(func(e *Argument) {
							V, g := e.FixAs[A]("V"), e.FixAs[M]("g")
							arrow := e.Assume()
							Vin := e.Have(
								"V is an object of the site",
								"V ∈ C.objects",
								By(Normalized, arrow, category.MorphismEnds.Read(site.CoverageCategory.Read(cover)).AsFact().At(g)))
							target := e.Have(
								"sections over V form a cochain complex",
								"cochain_complex(R,E(V))",
								By(Vin, site.SheafComplexCochainComplex.Read(complex).AsFact().At(V)))
							cochain := e.Have(
								"restriction gives a cochain map of the sections",
								"cochain_map(R,E(U),E(V),λj:num. r(j,g))",
								By(Normalized, complex, arrow, site.SheafComplexRestrictionCochainMap.At(R, C, J, E, r, g)))
							image := e.Have(
								"the restricted cocycle represents the induced cohomology class",
								"«restrictedClass»(n+1) ∈ cohomology(E(V),n+1) ∧ r(n+1,g,u) ∈ «restrictedClass»(n+1)",
								By(
									positiveClass,
									from,
									target,
									cochain,
									cochain_complex.CohomologyMapRepresentative.Read(source).AsFact().At(
										E.Apply(V), e.TermAs[Fun2[Nat, H, H]]("λj:num. r(j,g)"), rank, c, u)))
							targetValue := e.Have(
								"the comparison over V evaluates its tower on the restricted cocycle class",
								"«compareAt»(V,n+1,«restrictedClass»(n+1)) = «towerAt»(V,n,0,«cycleClassAt»(V,n+1,r(n+1,g,u)))",
								By(
									cover,
									conservative,
									sheaf,
									resolved,
									Vin,
									image,
									ResolutionComparisonPositiveValue.At(R, C, J, X, P, a, F, res, E, r, ε, V, n,
										e.TermAs[Set[H]]("«restrictedClass»(n+1)"), e.TermAs[H]("r(n+1,g,u)"))))
							input := e.Have(
								"Godement restriction takes the tower input to the restricted cocycle class",
								"cohomology_map(«cycleGodement»(V,n+1),«cycleRestriction»(n+1),0,«cycleClassAt»(U,n+1,u)) = "+
									"«cycleClassAt»(V,n+1,r(n+1,g,u))",
								By(
									cover,
									conservative,
									cycleSheaf,
									arrow,
									cycleIn,
									sheaf_cohomology.GodementSectionClassRestriction.At(
										R, C, J, X, P, a, cycle, rankRestriction, g, u)))
							towers := e.Have(
								"the restriction cochain maps commute with the connecting towers",
								"cohomology_map(«footGodement»(V),«footRestriction»,n+1,«towerAt»(U,n,0,«cycleClassAt»(U,n+1,u))) = "+
									"«towerAt»(V,n,0,cohomology_map(«cycleGodement»(V,n+1),«cycleRestriction»(n+1),0,«cycleClassAt»( "+
									"            U,n+1,u)))",
								By(
									cover,
									points,
									sheaf,
									resolved,
									arrow,
									startClass,
									restriction.At(R, C, J, X, P, a, F, res, E, r, ε, g, n, s)))
							e.Show(
								"the restriction map of towers gives the restriction square of comparisons",
								By(value, targetValue, input, towers))
						}))))
			})
	})
}

type fixedResolutionMap struct {
	F                                           *Expr[Fun[A, ModuleOps[B, G]]]
	res                                         *Expr[Fun2[M, G, G]]
	E                                           *Expr[Fun[A, ComplexOps[B, N]]]
	r                                           *Expr[Fun3[Nat, M, N, N]]
	ε                                           *Expr[Fun2[A, G, N]]
	φ                                           *Expr[Fun2[A, D, G]]
	e                                           *Expr[Fun3[Nat, A, H, N]]
	sheaf, resolved, mapOfResolutions           Fact
	complex, complexMap, sheafMap, augmentation Fact
}

func fixResolutionMap(b *Argument) fixedResolutionMap {
	q := fixedResolutionMap{
		F:   b.FixAs[Fun[A, ModuleOps[B, G]]]("F'"),
		res: b.FixAs[Fun2[M, G, G]]("res'"),
		E:   b.FixAs[Fun[A, ComplexOps[B, N]]]("E'"),
		r:   b.FixAs[Fun3[Nat, M, N, N]]("r'"),
		ε:   b.FixAs[Fun2[A, G, N]]("ε'"),
		φ:   b.FixAs[Fun2[A, D, G]]("φ"),
		e:   b.FixAs[Fun3[Nat, A, H, N]]("e"),
	}
	given := b.Conjuncts(
		b.Assume(),
		"the target coefficients form a sheaf",
		"the target complex is a resolution",
		"the map respects the resolutions")
	q.sheaf, q.resolved, q.mapOfResolutions = given[0], given[1], given[2]
	q.complex = site.ResolutionComplex.Read(q.resolved).AsFact()
	q.sheafMap = ResolutionMapOverSheafMap.Read(q.mapOfResolutions).AsFact()
	q.complexMap = ResolutionMapComplexMap.Read(q.mapOfResolutions).AsFact()
	q.augmentation = ResolutionMapAugmentation.Read(q.mapOfResolutions).AsFact()
	return q
}
