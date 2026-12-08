package sheaf_cohomology_transport

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/chain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/category/category"
	"github.com/euc-ai/xugo/library/proofs/category/site/cech/cech_complex"
	"github.com/euc-ai/xugo/library/proofs/category/site/cech/cech_transport"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_complex"
	"github.com/euc-ai/xugo/library/proofs/category/site/sheaf_cech_comparison"
	"github.com/euc-ai/xugo/library/proofs/category/site/sheaf_cohomology"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/category/site/site_isomorphism"
	"github.com/euc-ai/xugo/library/proofs/category/site/site_points"
	"github.com/euc-ai/xugo/library/registry"
)

// godementFirstComparisonTransport reads the signed first Čech comparison through a transport of augmented resolutions.
var godementFirstComparisonTransport = godementFirstComparisonTransportThm{family.Add(registry.ProofEntry{
	Name: "godementFirstComparisonTransport",
	Key:  "prop_3c77ff56dfe71ebd",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A,M). " +
			"∀J:(A→set(set(M))). " +
			"∀X:set(I). " +
			"∀P:(I→A→set(Z)). " +
			"∀a:(I→M→Z→Z). " +
			"∀F:(A→module_ops(B,D)). " +
			"∀res:(M→D→D). " +
			"∀C':category_ops(A,M). " +
			"∀J':(A→set(set(M))). " +
			"∀X':set(I). " +
			"∀P':(I→A→set(Z)). " +
			"∀a':(I→M→Z→Z). " +
			"∀F':(A→module_ops(B,E)). " +
			"∀res':(M→E→E). " +
			"∀Θ:functor_ops(A,M,A,M). " +
			"∀θ:(A→D→E). " +
			"∀U:A. " +
			"∀τ:(A→set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D))))→set( " +
			"            (prod(num,num→prod(I,Z))→prod(A,prod(Z,E))))). " +
			"∀χ:(A→set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D))))→set( " +
			"            (prod(num,num→prod(I,Z))→prod(A,prod(Z,E))))). " +
			"∀T:(num→(num→set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D)))))→( " +
			"            num→set((prod(num,num→prod(I,Z))→prod(A,prod(Z,E)))))). " +
			"∀κ:set(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))).",
		Hypotheses: []string{
			"decomposable_coverage(C,J)",
			"conservative_points(C,J,X,P,a)",
			"module_site_sheaf(R,C,J,F,res)",
			"decomposable_coverage(C',J')",
			"conservative_points(C',J',X',P',a')",
			"module_site_sheaf(R,C',J',F',res')",
			"site_transport(R,C,J,F,res,C',J',F',res',Θ,θ)",
			"U∈C.objects",
			"site_transport(R,C,J,«level»(0),«resAt»(0),C',J',«levelImage»(0),«resImage»(0),Θ,τ)",
			"site_transport(R,C,J,«cycleModule»,«resAt»(1),C',J',«imageCycleModule»,«resImage»(1),Θ,χ)",
			"∀W:A. ∀s:D. W∈C.objects ∧ s∈F(W).carrier ⇒ τ(W,«unitAt»(W,s))=«unitImage»(Θ.obj(W),θ(W,s))",
			"∀W:A. ∀s:set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D)))). " +
				"    W∈C.objects ∧ s∈«level»(0,W).carrier ⇒ χ(W,«dif»(0,W,s))=«difImage»(0,Θ.obj(W),τ(W,s))",
			"cochain_map(R,«QF»,«QG»,T)",
			"∀γ:(num→set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D))))). " +
				"    γ∈cocycles(«QF»,1) ⇒ T(1,γ,1)=χ(U,γ(1))",
			"κ ∈ «derivedF».carrier",
		},
		Conclusion: "«compG»(«cohMap»(κ)) = «firstMap»(«compF»(κ))",
		Abbrev: Abbrev{
			{Name: "level", Text: "godement_module(R,C,X,P,a,F,res)"},
			{Name: "resAt", Text: "godement_restriction(R,C,X,P,a,F,res)"},
			{Name: "dif", Text: "godement_differential(R,C,X,P,a,F,res)"},
			{Name: "unitAt", Text: "godement_unit(R,C,X,P,a,F,res)"},
			{Name: "cycles", Text: "λW:A. group_kernel(«level»(2,W).zero,«level»(1,W).carrier,«dif»(1,W))"},
			{Name: "cycleModule", Text: "λW:A. restrict_module(«level»(1,W),«cycles»(W))"},
			{Name: "sectionComplex", Text: "godement_complex(R,C,X,P,a,F,res)"},
			{Name: "levelImage", Text: "godement_module(R,C',X',P',a',F',res')"},
			{Name: "resImage", Text: "godement_restriction(R,C',X',P',a',F',res')"},
			{Name: "difImage", Text: "godement_differential(R,C',X',P',a',F',res')"},
			{Name: "unitImage", Text: "godement_unit(R,C',X',P',a',F',res')"},
			{Name: "imageCycles", Text: "λW:A. " +
				"    group_kernel(«levelImage»(2,W).zero,«levelImage»(1,W).carrier,«difImage»(1,W))"},
			{Name: "imageCycleModule", Text: "λW:A. restrict_module(«levelImage»(1,W),«imageCycles»(W))"},
			{Name: "QF", Text: "«sectionComplex»(U)"},
			{Name: "QG", Text: "godement_complex(R,C',X',P',a',F',res',Θ.obj(U))"},
			{Name: "derivedF", Text: "sheaf_cohomology(R,C,X,P,a,F,res,U,1)"},
			{Name: "derivedG", Text: "sheaf_cohomology(R,C',X',P',a',F',res',Θ.obj(U),1)"},
			{Name: "compF", Text: "sheaf_cech_comparison(R,C,J,X,P,a,F,res,U)"},
			{Name: "compG", Text: "sheaf_cech_comparison(R,C',J',X',P',a',F',res',Θ.obj(U))"},
			{Name: "cohMap", Text: "cohomology_map(«QG»,T,1)"},
			{Name: "firstMap", Text: "site_first_cohomology_transport(R,C,C',J',F',res',Θ,θ,U)"},
			{Name: "deltaF", Text: "site_connecting_map( " +
				"    R,C,J,F,res,«level»(0),«resAt»(0),«cycleModule»,«resAt»(1),«unitAt»,«dif»(0),U)"},
			{Name: "deltaG", Text: "site_connecting_map( " +
				"    R,C',J',F',res',«levelImage»(0),«resImage»(0),«imageCycleModule»,«resImage»(1),«unitImage»,«difImage»(0),Θ.obj( " +
				"        U))"},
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
		U *Expr[A],
		τ, χ *Arrow2[A, treeClass, targetTreeClass],
		T *Arrow2[Nat, cochainTreeFamily, targetCochainTreeFamily],
		κ *Expr[Set[cochainTreeFamily]],
		given Fact,
	) {
		h := b.Conjuncts(
			given,
			"the source decomposable coverage",
			"the source conservative points",
			"the source sheaf",
			"the target decomposable coverage",
			"the target conservative points",
			"the target sheaf",
			"the coefficient transport",
			"the source object",
			"the degree-zero transport",
			"the cycle transport",
			"the unit square",
			"the differential square",
			"the cochain map",
			"the active class formula",
			"κ is a class of degree one")
		eachPoint := site_points.ConservativePointsArePoints.Read(h[1]).AsFact()
		coverF := b.Conjuncts(
			b.Unfolded(h[0], cech_complex.DecomposableCoverageDef),
			"the source coverage",
			"the source overlap decompositions")[0]
		coverG := b.Conjuncts(
			b.Unfolded(h[3], cech_complex.DecomposableCoverageDef),
			"the target coverage",
			"the target overlap decompositions")[0]
		preF := b.Have(
			"the source module sheaf is a presheaf",
			"module_site_presheaf(R,C,F,res)",
			By(h[2], site.ModuleSiteSheafDef.At(R, C, J, F, res)))
		functor := category.IsomorphismOfCategoriesFunctor.Read(
			site_isomorphism.IsomorphismOfSitesCategories.Read(site_isomorphism.SiteTransportSites.Read(h[6])))
		V := b.TermAs[A]("Θ.obj(U)")
		inV := b.Have(
			"the target object is the functor image",
			"Θ.obj(U)∈C'.objects",
			By(h[7], category.FunctorObjectImage.Read(functor).AsFact().At(U)))
		rowF := b.Have(
			"the source augmentation row is short exact",
			"site_short_exact(R,C,J,F,res,«level»(0),«resAt»(0),«cycleModule»,«resAt»(1),«unitAt»,«dif»(0))",
			By(
				coverF,
				h[1],
				h[2],
				At(sheaf_cech_comparison.GodementFirstComparisonRow, R, C, J, X, P, a, F, res)))
		SF0, SG0 :=
			b.TermAs[Fun[A, ModuleOps[B, treeClass]]]("«level»(0)"),
			b.TermAs[Fun[A, ModuleOps[B, targetTreeClass]]]("«levelImage»(0)")
		ZF, ZG :=
			b.TermAs[Fun[A, ModuleOps[B, treeClass]]]("«cycleModule»"),
			b.TermAs[Fun[A, ModuleOps[B, targetTreeClass]]]("«imageCycleModule»")
		rF0, rF1 :=
			b.TermAs[Fun2[M, treeClass, treeClass]]("«resAt»(0)"),
			b.TermAs[Fun2[M, treeClass, treeClass]]("«resAt»(1)")
		rG0, rG1 :=
			b.TermAs[Fun2[M, targetTreeClass, targetTreeClass]]("«resImage»(0)"),
			b.TermAs[Fun2[M, targetTreeClass, targetTreeClass]]("«resImage»(1)")
		iF, iG :=
			b.TermAs[Fun2[A, D, treeClass]]("«unitAt»"), b.TermAs[Fun2[A, E, targetTreeClass]]("«unitImage»")
		pF, pG :=
			b.TermAs[Fun2[A, treeClass, treeClass]]("«dif»(0)"),
			b.TermAs[Fun2[A, targetTreeClass, targetTreeClass]]("«difImage»(0)")
		cech := b.Conjuncts(
			GroupPremises(coverF, preF, h[6], h[7], cech_transport.CechTransport.Inst(
				TypeBinder.BindB[B](),
				TypeBinder.BindA[A](),
				TypeBinder.BindM[M](),
				TypeBinder.BindD[D](),
				TypeBinder.BindE[E](),
				TypeBinder.BindH[E](),
				TypeBinder.BindI[treeClass](),
				TypeBinder.BindZ[targetTreeClass](),
				TypeBinder.BindN[treeClass](),
				TypeBinder.BindG[targetTreeClass]()).
				At(R, C, J, F, res, C2, J2, F2, r2, Θ, θ, U)),
			"the first Čech isomorphism",
			"composition of first Čech transport",
			"naturality in the coefficients",
			"compatibility with connecting maps",
			"automorphism invariance")
		natural := b.Have(
			"transport commutes with the connecting maps of the two augmentation rows",
			Statement{
				Binders: "∀s:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))).",
				Hypotheses: []string{
					"s ∈ «cycleModule»(U).carrier",
				},
				Conclusion: "«firstMap»(«deltaF»(s)) = «deltaG»(χ(U, s))",
			},
			By(
				rowF,
				h[8],
				h[9],
				h[10],
				h[11],
				cech[3].At(SF0, rF0, ZF, rF1, iF, pF, SG0, rG0, ZG, rG1, iG, pG, τ, χ)))
		readF := b.Conjuncts(
			GroupPremises(
				h[0],
				h[1],
				h[2],
				h[7],
				At(sheaf_cech_comparison.GodementFirstCechIsomorphism, R, C, J, X, P, a, F, res, U)),
			"the source comparison is an isomorphism",
			"the source comparison is the signed quotient map",
			"the source comparison reads each representative")[2]
		readG := b.Conjuncts(
			GroupPremises(
				h[3],
				h[4],
				h[5],
				inV,
				At(sheaf_cech_comparison.GodementFirstCechIsomorphism, R, C2, J2, X2, P2, a2, F2, r2, V)),
			"the target comparison is an isomorphism",
			"the target comparison is the signed quotient map",
			"the target comparison reads each representative")[2]
		preG := b.Have(
			"the target module sheaf is a presheaf",
			"module_site_presheaf(R,C',F',res')",
			By(h[5], site.ModuleSiteSheafDef.At(R, C2, J2, F2, r2)))
		complexF := b.Have(
			"sections of the source resolution form a cochain complex",
			"cochain_complex(R,«QF»)",
			By(
				coverF,
				eachPoint,
				preF,
				h[7],
				At(godement_complex.GodementComplexes, R, C, J, X, P, a, F, res, U)))
		complexG := b.Have(
			"sections of the target resolution form a cochain complex",
			"cochain_complex(R,«QG»)",
			By(
				coverG,
				site_points.ConservativePointsArePoints.Read(h[4]),
				preG,
				inV,
				At(godement_complex.GodementComplexes, R, C2, J2, X2, P2, a2, F2, r2, V)))
		cycleSections := site_isomorphism.SiteTransportSections.Read(h[9])
		cycleMap := b.Have(
			"the transport of cycles is linear at the object",
			"module_homomorphism(R,«cycleModule»(U),«imageCycleModule»(Θ.obj(U)),χ(U))",
			By(
				h[7],
				cycleSections.AsFact().At(U),
				module_homomorphism.ModuleIsomorphismDef.At(
					R,
					b.TermAs[ModuleOps[B, treeClass]]("«cycleModule»(U)"),
					b.TermAs[ModuleOps[B, targetTreeClass]]("«imageCycleModule»(Θ.obj(U))"),
					b.TermAs[Fun[treeClass, targetTreeClass]]("χ(U)"))))
		one := b.Ctx().Nat(1)
		first := b.Have(
			"the first successor is one",
			"0+1=1",
			ByArith())
		second := b.Have(
			"the second successor is two",
			"1+1=2",
			ByArith())
		linearD := b.Have(
			"the source differential is linear at degree one",
			"module_homomorphism(R,«level»(1,U),«level»(2,U),«dif»(1,U))",
			By(
				coverF,
				eachPoint,
				preF,
				h[7],
				second,
				At(godement_complex.GodementDifferentialLinear, R, C, J, X, P, a, F, res, one, U)))
		eval := b.Have(
			"evaluation from degree-one cocycles takes values in the cycle sections",
			"module_homomorphism( "+
				"    R,restrict_module(complex_module(«QF»,1),cocycles(«QF»,1)),«cycleModule»(U),λγ:(num→set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D))))). γ(1))",
			By(
				complexF,
				linearD,
				second,
				At(godement_complex.GodementCycleSectionMap, R, C, X, P, a, F, res, one, U)))
		QF := b.TermAs[chain_complex.ComplexOps[B, cochainTreeFamily]]("«QF»")
		QG := b.TermAs[chain_complex.ComplexOps[B, targetCochainTreeFamily]]("«QG»")
		in := h[14]
		kcoh := b.Simplified(in, Fwd(sheaf_cohomology.SheafCohomologyDef))
		γ, rep := b.ObtainAs[cochainTreeFamily](
			"choose a cocycle representing the source class",
			"∃γ:(num→set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D))))). γ∈κ ∧ γ∈cocycles(«QF»,1)",
			By(
				complexF,
				kcoh,
				first,
				At(cochain_complex.CohomologyDef, QF, one),
				At(cochain_complex.CohomologyClassRepresentative, R, QF, one, κ)))
		representative := b.Conjuncts(
			rep,
			"the representative belongs to the class",
			"the representative is a source cocycle")
		mapped := b.Conjuncts(
			b.Have(
				"the mapped cocycle represents the image cohomology class",
				"«cohMap»(κ)∈«derivedG».carrier ∧ T(1,γ)∈«cohMap»(κ)",
				Simp(Fwd(sheaf_cohomology.SheafCohomologyDef)),
				By(
					complexF,
					complexG,
					h[12],
					kcoh,
					representative[0],
					representative[1],
					first,
					At(cochain_complex.CohomologyDef, QF, one),
					At(cochain_complex.CohomologyDef, QG, one),
					At(cochain_complex.CohomologyMapRepresentative, R, QF, QG, T, one, κ, γ))),
			"the image lies in the target cohomology module",
			"the mapped cocycle lies in the image class")
		left := b.Have(
			"the source comparison reads the signed augmentation connecting class",
			"«compF»(κ)=«deltaF»(«cycleModule»(U).neg(γ(1)))",
			By(in, representative[0], readF.At(κ, γ)))
		right := b.Have(
			"the target comparison reads the signed class of the transported cocycle",
			"«compG»(«cohMap»(κ))=«deltaG»(«imageCycleModule»(Θ.obj(U)).neg(χ(U,γ(1))))",
			By(
				mapped[0],
				mapped[1],
				representative[1],
				h[13].At(γ),
				readG.At(
					b.TermAs[Set[targetCochainTreeFamily]]("«cohMap»(κ)"),
					b.TermAs[targetCochainTreeFamily]("T(1,γ)"))))
		cycle := b.Have(
			"the representing cocycle is in the cycle submodule carrier",
			"γ∈restrict_module(complex_module(«QF»,1),cocycles(«QF»,1)).carrier",
			Simp(Fwd(module_record.RestrictModuleDef), Fwd(module_record.ModCarrierDef)),
			By(representative[1]))
		active := b.TermAs[treeClass]("γ(1)")
		activeIn := b.Have(
			"its active class is a cycle section",
			"γ(1)∈«cycleModule»(U).carrier",
			By(cycle, module_homomorphism.HomIn.Read(eval).AsFact().At(γ)))
		negIn := b.Have(
			"its negative active class is a cycle section",
			"«cycleModule»(U).neg(γ(1))∈«cycleModule»(U).carrier",
			By(
				activeIn,
				group.InvIn.Read(module.AddGroupOn.Read(module_homomorphism.HomSource.Read(cycleMap))).AsFact().At(
					active)))
		neg := b.Have(
			"transport of cycles preserves negation",
			"χ(U,«cycleModule»(U).neg(γ(1)))=«imageCycleModule»(Θ.obj(U)).neg(χ(U,γ(1)))",
			By(
				activeIn,
				cycleMap,
				module_homomorphism.HomNeg.At(
					R,
					b.TermAs[ModuleOps[B, treeClass]]("«cycleModule»(U)"),
					b.TermAs[ModuleOps[B, targetTreeClass]]("«imageCycleModule»(Θ.obj(U))"),
					b.TermAs[Fun[treeClass, targetTreeClass]]("χ(U)"),
					active)))
		b.Show(
			"connecting naturality of the negative cycle gives transport compatibility of the comparison",
			By(negIn, neg, left, right, natural.At(b.TermAs[treeClass]("«cycleModule»(U).neg(γ(1))"))))
	}),
})}
