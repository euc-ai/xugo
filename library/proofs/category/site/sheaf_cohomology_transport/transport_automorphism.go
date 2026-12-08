// transport_automorphism.go — an automorphism of a site naturally isomorphic
// to the identity acts trivially on cohomology.
//
// In degree zero the transport fixes the classes of the sections, since it
// fixes the augmented sections. The tower of kernels of the Godement
// resolution carries canonical coefficient transports on each row, which
// commute with the inclusions, the differentials and the augmentation, so
// dimension shifting carries the identity in degree zero to every degree.

package sheaf_cohomology_transport

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/chain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cohomology_long_exact"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/category/category"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_acyclic"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_complex"
	"github.com/euc-ai/xugo/library/proofs/category/site/sheaf_cohomology"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/category/site/site_points"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// godementTransportDegreeZeroIdentity compares an endomorphism with the identity on augmented sections.
var godementTransportDegreeZeroIdentity = godementTransportDegreeZeroIdentityThm{family.Add(registry.ProofEntry{
	Name: "godementTransportDegreeZeroIdentity",
	Key:  "prop_1ec57539515b9793",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A,M). " +
			"∀J:(A→set(set(M))). " +
			"∀X:set(I). " +
			"∀P:(I→A→set(Z)). " +
			"∀a:(I→M→Z→Z). " +
			"∀F:(A→module_ops(B,D)). " +
			"∀res:(M→D→D). " +
			"∀U:A. " +
			"∀f:(num→(num→set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D)))))→( " +
			"            num→set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D)))))). " +
			"∀κ:set(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))).",
		Hypotheses: []string{
			"coverage(C,J)",
			"conservative_points(C,J,X,P,a)",
			"module_site_sheaf(R,C,J,F,res)",
			"U∈C.objects",
			"cochain_map(R,«termComplex»,«termComplex»,f)",
			"∀s:D. s∈F(U).carrier ⇒ f(0,«augmentation»(s))=«augmentation»(s)",
			"κ ∈ «cohomology».carrier",
		},
		Conclusion: "cohomology_map(«termComplex», f, 0, κ) = κ",
		Abbrev: Abbrev{
			{Name: "unit", Text: "godement_unit(R,C,X,P,a,F,res,U)"},
			{Name: "termLevel", Text: "λk:num. godement_module(R,C,X,P,a,F,res,k,U)"},
			{Name: "termComplex", Text: "godement_complex(R,C,X,P,a,F,res,U)"},
			{Name: "cycles", Text: "cocycles(«termComplex»,0)"},
			{Name: "cochain zero module", Text: "complex_module(«termComplex»,0)"},
			{Name: "cycle module", Text: "restrict_module(«cochain zero module»,«cycles»)"},
			{Name: "insert", Text: "λγ:set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D)))). λm:num. " +
				"    COND(m=0,γ,«termLevel»(m).zero)"},
			{Name: "augmentation", Text: "λs:D. «insert»(«unit»(s))"},
			{Name: "cohomology", Text: "sheaf_cohomology(R,C,X,P,a,F,res,U,0)"},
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
		U *Expr[A],
		f *Arrow2[Nat, cochainTreeFamily, cochainTreeFamily],
		κ *Expr[Set[cochainTreeFamily]],
		given Fact,
	) {
		h := b.Conjuncts(
			given,
			"the coverage",
			"the conservative points",
			"the module sheaf",
			"the object",
			"the transport is a cochain map",
			"the transport fixes augmented sections",
			"κ is a class of degree zero")
		eachPoint := site_points.ConservativePointsArePoints.Read(h[1]).AsFact()
		zero := b.Ctx().Nat(0)
		pre := b.Have(
			"the original sheaf is a module presheaf",
			"module_site_presheaf(R,C,F,res)",
			By(h[2], site.ModuleSiteSheafDef.At(R, C, J, F, res)))
		complex := b.Have(
			"the Godement complex is a cochain complex",
			"cochain_complex(R,«termComplex»)",
			By(h[0], eachPoint, pre, h[3], At(godement_complex.GodementComplexes, R, C, J, X, P, a, F, res, U)))
		aug := b.Have(
			"the augmentation is an isomorphism onto zero cocycles",
			"module_isomorphism(R,F(U),«cycle module»,«augmentation»)",
			By(
				h[0],
				h[1],
				h[2],
				h[3],
				At(sheaf_cohomology.GodementZeroAugmentation, R, C, J, X, P, a, F, res, U)))
		onto := b.Have(
			"every zero cocycle is the augmentation of a section",
			"image(«augmentation»,F(U).carrier)=cocycles(«termComplex»,0)",
			By(
				aug,
				At(
					module_homomorphism.ModuleIsomorphismDef,
					R,
					b.Term("F(U)"),
					b.Term("«cycle module»"),
					b.Term("«augmentation»")),
				module_record.RestrictModuleDef,
				module_record.ModCarrierDef))
		fixed := b.Have(
			"every zero cocycle is fixed by the cochain map",
			"∀u:(num→set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D))))). u∈cocycles(«termComplex»,0) ⇒ f(0,u)=u",
			Derive(func(c *Argument) {
				u := c.FixAs[cochainTreeFamily]("u")
				s, rep := c.ObtainAs[D](
					"choose a section mapping to the cocycle",
					"∃s:D. u=«augmentation»(s) ∧ s∈F(U).carrier",
					By(
						c.Assume(),
						onto,
						set_basic.InImage.At(
							c.TermAs[Fun[D, cochainTreeFamily]]("«augmentation»"), c.TermAs[Set[D]]("F(U).carrier"), u)))
				c.Show(
					"transport fixes the image of the chosen section",
					By(rep, h[5].At(s)))
			}))
		complexTerm := b.TermAs[chain_complex.ComplexOps[B, cochainTreeFamily]]("«termComplex»")
		in := b.Simplified(h[6], Fwd(sheaf_cohomology.SheafCohomologyDef))
		b.Show(
			"the induced map fixes its cohomology classes",
			By(
				complex,
				h[4],
				fixed,
				in,
				cochain_complex.CohomologyClassCarrier.At(complexTerm, zero),
				At(cochain_complex.CohomologyMapFixesClasses, R, complexTerm, f, zero, κ)))
	}),
})}

// godementAutomorphismTowerData equips the kernel rows with the canonical coefficient transports.
var godementAutomorphismTowerData = godementAutomorphismTowerDataThm{family.Add(registry.ProofEntry{
	Name: "godementAutomorphismTowerData",
	Key:  "prop_69110e74d529d3ae",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A,M). " +
			"∀J:(A→set(set(M))). " +
			"∀X:set(I). " +
			"∀P:(I→A→set(Z)). " +
			"∀a:(I→M→Z→Z). " +
			"∀F:(A→module_ops(B,D)). " +
			"∀res:(M→D→D). " +
			"∀Ψ:functor_ops(A,M,A,M). " +
			"∀ψ:(A→D→D). " +
			"∀η:(A→M).",
		Hypotheses: []string{
			"coverage(C,J)",
			"conservative_points(C,J,X,P,a)",
			"module_site_sheaf(R,C,J,F,res)",
			"site_transport(R,C,J,F,res,C,J,F,res,Ψ,ψ)",
			"natural_isomorphism(C,C,identity_functor(C),Ψ,η)",
		},
		Conclusion: "(∀k:num. " +
			"    «row»(k) ∧ " +
			"    «term presheaf»(k) ∧ " +
			"    «cycle presheaf»(k) ∧ " +
			"    «term site transport»(k) ∧ " +
			"    «cycle site transport»(k)) ∧ " +
			"«augmented»",
		Abbrev: Abbrev{
			{Name: "terms", Text: "godement_module(R, C, X, P, a, F, res)"},
			{Name: "restrict", Text: "godement_restriction(R, C, X, P, a, F, res)"},
			{Name: "d", Text: "godement_differential(R, C, X, P, a, F, res)"},
			{Name: "cycles", Text: "λn:num. λU:A. " +
				"    group_kernel(«terms»(n + 1, U).zero, «terms»(n, U).carrier, «d»(n, U))"},
			{Name: "cycleSheaf", Text: "λn:num. λU:A. restrict_module(«terms»(n, U), «cycles»(n, U))"},
			{Name: "include", Text: "λV:A. λs:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). s"},
			{Name: "row", Text: "λk:num. " +
				"    site_short_exact( " +
				"        R,C,J,«cycleSheaf»(k),«restrict»(k),«terms»(k),«restrict»(k),«cycleSheaf»(k+1),«restrict»(k+1),«include»,«d»( " +
				"            k))"},
			{Name: "unit", Text: "godement_unit(R,C,X,P,a,F,res)"},
			{Name: "augmented", Text: "site_short_exact( " +
				"    R,C,J,F,res,«terms»(0),«restrict»(0),«cycleSheaf»(1),«restrict»(1),«unit»,«d»(0))"},
			{Name: "tower action", Text: "λk:num. λW:A. «restrict»(k,«inverseComponent»(W))"},
			{Name: "term presheaf", Text: "λk:num. module_site_presheaf(R,C,«terms»(k),«restrict»(k))"},
			{Name: "cycle presheaf", Text: "λk:num. module_site_presheaf(R,C,«cycleSheaf»(k),«restrict»(k))"},
			{Name: "term site transport", Text: "λk:num. " +
				"    site_transport( " +
				"        R,C,J,«terms»(k),«restrict»(k),C,J,«terms»(k),«restrict»(k),Ψ,«tower action»(k))"},
			{Name: "cycle site transport", Text: "λk:num. " +
				"    site_transport( " +
				"        R,C,J,«cycleSheaf»(k),«restrict»(k),C,J,«cycleSheaf»(k),«restrict»(k),Ψ,«tower action»( " +
				"            k))"},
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
		Ψ *Expr[category.FunctorOps[A, M, A, M]],
		ψ *Arrow2[A, D, D],
		η *Arrow[A, M],
		given Fact,
	) {
		h := b.Conjuncts(
			given,
			"coverage",
			"the conservative points",
			"the coefficient sheaf",
			"the reference site transport",
			"η is a natural isomorphism from the identity")
		kernelRows := b.Conjuncts(
			GroupPremises(h[0], h[1], h[2], At(sheaf_cohomology.GodementKernelRows, R, C, J, X, P, a, F, res)),
			"the rows between successive kernels are short exact",
			"so is the augmentation row")
		rows := kernelRows[0]
		b.Show(
			"the canonical transports exist for the kernels and middle terms",
			SplitConj(
				Case(
					"both coefficient transports come from inverse restrictions",
					Derive(func(c *Argument) {
						k := c.FixAs[Nat]("k")
						r := c.TermAs[Fun2[M, treeClass, treeClass]]("«restrict»(k)")
						term := c.TermAs[Fun[A, ModuleOps[B, treeClass]]]("«terms»(k)")
						cycle := c.TermAs[Fun[A, ModuleOps[B, treeClass]]]("«cycleSheaf»(k)")
						sheaves := c.Unfolded(rows.At(k), site.SiteShortExactDef)
						termPre := c.Have(
							"the middle term is a module presheaf",
							"«term presheaf»(k)",
							By(sheaves, site.ModuleSiteSheafDef.At(R, C, J, term, r)))
						cyclePre := c.Have(
							"the kernel is a module presheaf",
							"«cycle presheaf»(k)",
							By(sheaves, site.ModuleSiteSheafDef.At(R, C, J, cycle, r)))
						c.Show(
							"restrict along the inverse natural components",
							SplitConjAll(
								Case(
									"the short exact row",
									By(rows.At(k))),
								Case(
									"the middle term presheaf",
									By(termPre)),
								Case(
									"the kernel presheaf",
									By(cyclePre)),
								Case(
									"the site transport on middle terms",
									By(h[3], h[4], termPre, At(siteTransportCanonicalCoefficients, R, C, J, F, res, Ψ, ψ, η, term, r))),
								Case(
									"the site transport on kernels",
									By(
										h[3],
										h[4],
										cyclePre,
										At(siteTransportCanonicalCoefficients, R, C, J, F, res, Ψ, ψ, η, cycle, r)))))
					})),
				Case(
					"the augmentation is the initial short exact row",
					By(kernelRows[1]))))
	}),
})}

// godementAutomorphismMappedCoefficientSquare specializes coefficient naturality to an automorphism at a fixed object.
var godementAutomorphismMappedCoefficientSquare = godementAutomorphismMappedCoefficientSquareThm{family.Add(registry.ProofEntry{
	Name: "godementAutomorphismMappedCoefficientSquare",
	Key:  "prop_bbd6e920e3ebebd4",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A,M). " +
			"∀J:(A→set(set(M))). " +
			"∀X:set(I). " +
			"∀P:(I→A→set(Z)). " +
			"∀a:(I→M→Z→Z). " +
			"∀F:(A→module_ops(B,D)). " +
			"∀res:(M→D→D). " +
			"∀Ψ:functor_ops(A,M,A,M). " +
			"∀ψ:(A→D→D). " +
			"∀η:(A→M). " +
			"∀β:(I→I). " +
			"∀μ:(I → A → Z → Z). " +
			"∀G:(A→module_ops(B,E)). " +
			"∀r:(M→E→E). " +
			"∀χ:(A→E→E). " +
			"∀φ:(A→D→E). " +
			"∀U:A. " +
			"∀m:num. " +
			"∀u:(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))).",
		Hypotheses: []string{
			"coverage(C,J)",
			"«sitePoints»",
			"module_site_presheaf(R,C,F,res)",
			"module_site_presheaf(R,C,G,r)",
			"site_transport(R,C,J,F,res,C,J,F,res,Ψ,ψ)",
			"site_transport(R,C,J,G,r,C,J,G,r,Ψ,χ)",
			"site_points_transport(C,X,P,a,X,P,a,Ψ,β,μ)",
			"natural_isomorphism(C,C,identity_functor(C),Ψ,η)",
			"site_sheaf_map(R,C,F,res,G,r,φ)",
			"∀W:A. ∀s:D. W∈C.objects ∧ s∈F(W).carrier ⇒ ψ(W,s)=res(«inverseComponent»(W),s)",
			"∀W:A. ∀s:E. W∈C.objects ∧ s∈G(W).carrier ⇒ χ(W,s)=r(«inverseComponent»(W),s)",
			"U∈C.objects",
			"Ψ.obj(U)=U",
			"u ∈ «original cochain complex».terms(m)",
		},
		Conclusion: "«new coefficient transport»(«coefficient morphism»(u)) = " +
			"«coefficient morphism»(«original coefficient transport»(u))",
		Abbrev: Abbrev{
			{Name: "original cochain complex", Text: "godement_complex(R,C,X,P,a,F,res,U)"},
			{Name: "original coefficient transport", Text: "godement_complex_transport( " +
				"    R,C,X,P,a,F,res,X,P,Ψ,ψ,β,μ,U)"},
			{Name: "new coefficient transport", Text: "godement_complex_transport( " +
				"    R,C,X,P,a,G,r,X,P,Ψ,χ,β,μ,U)"},
			{Name: "coefficient morphism", Text: "godement_complex_map(R,C,X,P,a,G,r,U,φ)"},
			{Name: "image coefficient morphism", Text: "godement_complex_map(R,C,X,P,a,G,r,Ψ.obj(U),φ)"},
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
		Ψ *Expr[category.FunctorOps[A, M, A, M]],
		ψ *Arrow2[A, D, D],
		η *Arrow[A, M],
		β *Arrow[I, I],
		μ *Expr[Fun3[I, A, Z, Z]],
		G *Arrow[A, ModuleOps[B, E]],
		r *Arrow2[M, E, E],
		χ *Arrow2[A, E, E],
		φ *Arrow2[A, D, E],
		U *Expr[A],
		m *Expr[Nat],
		u *Expr[cochainTreeFamily],
		given Fact,
	) {
		h := b.Conjuncts(
			given,
			"coverage",
			"each index is a point",
			"the source module presheaf",
			"the new module presheaf",
			"the reference site transport",
			"the new site transport",
			"the point transport",
			"η is a natural isomorphism from the identity",
			"the coefficient morphism",
			"the original comparison with restriction",
			"the new comparison with restriction",
			"the object",
			"the object is fixed",
			"u is a cochain of degree m")
		sections := b.Have(
			"the coefficient morphism commutes with the automorphism on sections",
			"∀W:A. ∀s:D. W∈C.objects ∧ s∈F(W).carrier ⇒ χ(W,φ(W,s))=φ(Ψ.obj(W),ψ(W,s))",
			By(
				h[7],
				h[8],
				h[9],
				h[10],
				At(siteTransportCoefficientNaturality, R, C, F, res, Ψ, ψ, η, G, r, χ, φ)))
		square := b.Have(
			"the cochain coefficient square is calculated at the image object",
			Statement{
				Binders: "∀m:num. ∀u:(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))).",
				Hypotheses: []string{
					"u ∈ «original cochain complex».terms(m)",
				},
				Conclusion: "«new coefficient transport»(«coefficient morphism»(u)) = " +
					"«image coefficient morphism»(«original coefficient transport»(u))",
			},
			By(
				h[0],
				h[1],
				h[2],
				h[3],
				h[4],
				h[5],
				h[6],
				h[8],
				h[11],
				sections,
				godementTransportCoefficientSquare.Inst(
					TypeBinder.BindB[B](),
					TypeBinder.BindA[A](),
					TypeBinder.BindM[M](),
					TypeBinder.BindI[I](),
					TypeBinder.BindZ[Z](),
					TypeBinder.BindD[D](),
					TypeBinder.BindE[D](),
					TypeBinder.BindN[E](),
					TypeBinder.BindG[E]()).At(
					R, C, J, X, P, a, F, res, C, J, X, P, a, F, res, Ψ, ψ, β, μ, G, r, G, r, χ, φ, φ, U)))
		b.Show(
			"write the fixed object for its image",
			By(h[13], b.Simplified(square, Fwd(h[12])).At(m, u)))
	}),
})}

// godementAutomorphismTowerMaps — for an automorphism Ψ of the site with a
// natural isomorphism η from the identity that is the identity at U, the
// transport of F along (Ψ, ψ) and the transports of the kernel sheaves and
// the terms of its Godement resolution by restriction along the inverse
// components are cochain maps of the complexes of sections at U, carrying
// augmentations to augmentations and commuting with the inclusions, the
// differentials and the augmentation of the tower of kernels.
var godementAutomorphismTowerMaps = godementAutomorphismTowerMapsThm{family.Add(registry.ProofEntry{
	Name: "godementAutomorphismTowerMaps",
	Key:  "prop_ece716325f9f932c",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A,M). " +
			"∀J:(A→set(set(M))). " +
			"∀X:set(I). " +
			"∀P:(I→A→set(Z)). " +
			"∀a:(I→M→Z→Z). " +
			"∀F:(A→module_ops(B,D)). " +
			"∀res:(M→D→D). " +
			"∀Ψ:functor_ops(A,M,A,M). " +
			"∀ψ:(A→D→D). " +
			"∀η:(A→M). " +
			"∀β:(I→I). " +
			"∀μ:(I → A → Z → Z). " +
			"∀U:A.",
		Hypotheses: []string{
			"coverage(C,J)",
			"conservative_points(C,J,X,P,a)",
			"module_site_sheaf(R,C,J,F,res)",
			"U∈C.objects",
			"site_transport(R,C,J,F,res,C,J,F,res,Ψ,ψ)",
			"site_points_transport(C,X,P,a,X,P,a,Ψ,β,μ)",
			"natural_isomorphism(C,C,identity_functor(C),Ψ,η)",
			"∀W:A. ∀s:D. W∈C.objects ∧ s∈F(W).carrier ⇒ res(η(W),ψ(W,s))=s",
			"η(U)=C.identity(U)",
		},
		Conclusion: "(cochain_map(R,«QF»,«QF Image»,«S») ∧ " +
			"    (∀s:D. s∈F(U).carrier ⇒ «S»(0,«Faug»(s))=«Faug Image»(s))) ∧ " +
			"(∀k:num. " +
			"    cochain_map(R,«QZ»(k),«QZ Image»(k),«T»(k)) ∧ " +
			"    (∀s:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). " +
			"        s∈«cycleSheaf»(k,U).carrier ⇒ «T»(k,0,«Zaug»(k,s))=«Zaug Image»(k,s))) ∧ " +
			"(∀k:num. cochain_map(R,«QG»(k),«QG Image»(k),«V»(k))) ∧ " +
			"(∀k:num. «kernel Transport Square»(k)) ∧ " +
			"(∀k:num. «quotient Transport Square»(k)) ∧ " +
			"(«unit Transport Square»)",
		Abbrev: Abbrev{
			{Name: "terms", Text: "godement_module(R, C, X, P, a, F, res)"},
			{Name: "restrict", Text: "godement_restriction(R, C, X, P, a, F, res)"},
			{Name: "d", Text: "godement_differential(R, C, X, P, a, F, res)"},
			{Name: "cycles", Text: "λn:num. λU:A. " +
				"    group_kernel(«terms»(n + 1, U).zero, «terms»(n, U).carrier, «d»(n, U))"},
			{Name: "cycleSheaf", Text: "λn:num. λU:A. restrict_module(«terms»(n, U), «cycles»(n, U))"},
			{Name: "include", Text: "λV:A. λs:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). s"},
			{Name: "unit", Text: "godement_unit(R,C,X,P,a,F,res)"},
			{Name: "QF", Text: "godement_complex(R,C,X,P,a,F,res,U)"},
			{Name: "QG", Text: "λk:num. godement_complex(R,C,X,P,a,«terms»(k),«restrict»(k),U)"},
			{Name: "QZ", Text: "λk:num. godement_complex(R,C,X,P,a,«cycleSheaf»(k),«restrict»(k),U)"},
			{Name: "towerInclusion", Text: "λk:num. λm:num. " +
				"    godement_complex_map(R,C,X,P,a,«terms»(k),«restrict»(k),U,«include»)"},
			{Name: "towerProjection", Text: "λk:num. λm:num. " +
				"    godement_complex_map(R,C,X,P,a,«cycleSheaf»(k+1),«restrict»(k+1),U,«d»(k))"},
			{Name: "towerUnit", Text: "λm:num. " +
				"    godement_complex_map(R,C,X,P,a,«terms»(0),«restrict»(0),U,«unit»)"},
			{Name: "Faug", Text: "λs:D. λm:num. COND(m=0,«unit»(U,s),«terms»(m,U).zero)"},
			{Name: "Zaug", Text: "λk:num. λs:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). λm:num. " +
				"    COND(m=0,godement_unit(R,C,X,P,a,«cycleSheaf»(k),«restrict»(k),U,s),godement_module( " +
				"            R,C,X,P,a,«cycleSheaf»(k),«restrict»(k),m,U).zero)"},
			{Name: "T", Text: "λk:num. λm:num. " +
				"    godement_complex_transport( " +
				"        R,C,X,P,a,«cycleSheaf»(k),«restrict»(k),X,P,Ψ,λW:A. «restrict»(k,«inverseComponent»(W)),β,μ,U)"},
			{Name: "V", Text: "λk:num. λm:num. " +
				"    godement_complex_transport( " +
				"        R,C,X,P,a,«terms»(k),«restrict»(k),X,P,Ψ,λW:A. «restrict»(k,«inverseComponent»(W)),β,μ,U)"},
			{Name: "S", Text: "λm:num. godement_complex_transport(R,C,X,P,a,F,res,X,P,Ψ,ψ,β,μ,U)"},
			{Name: "QF Image", Text: "godement_complex(R,C,X,P,a,F,res,Ψ.obj(U))"},
			{Name: "QG Image", Text: "λk:num. godement_complex(R,C,X,P,a,«terms»(k),«restrict»(k),Ψ.obj(U))"},
			{Name: "QZ Image", Text: "λk:num. " +
				"    godement_complex(R,C,X,P,a,«cycleSheaf»(k),«restrict»(k),Ψ.obj(U))"},
			{Name: "Faug Image", Text: "λs:D. λm:num. " +
				"    COND(m=0,«unit»(Ψ.obj(U),ψ(U,s)),«terms»(m,Ψ.obj(U)).zero)"},
			{Name: "Zaug Image", Text: "λk:num. " +
				"λs:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). " +
				"λm:num. " +
				"    COND( " +
				"        m=0,godement_unit(R,C,X,P,a,«cycleSheaf»(k),«restrict»(k),Ψ.obj(U),«restrict»(k,«inverseComponent»(U),s)),godement_module( " +
				"            R,C,X,P,a,«cycleSheaf»(k),«restrict»(k),m,Ψ.obj(U)).zero)"},
			{Name: "kernel Transport Square", Text: "λk:num. " +
				"∀m:num. " +
				"∀u:(num→set(prod(num,num→prod(I,Z))→prod(A,prod(Z,set( " +
				"                        prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))))))). " +
				"    u∈«QZ»(k).terms(m) ⇒ «V»(k,m,«towerInclusion»(k,m,u))=«towerInclusion»(k,m,«T»(k,m,u))"},
			{Name: "quotient Transport Square", Text: "λk:num. " +
				"∀m:num. " +
				"∀u:(num→set(prod(num,num→prod(I,Z))→prod(A,prod(Z,set( " +
				"                        prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))))))). " +
				"    u∈«QG»(k).terms(m) ⇒ «T»(k+1,m,«towerProjection»(k,m,u))=«towerProjection»(k,m,«V»(k,m,u))"},
			{Name: "unit Transport Square", Text: "∀m:num. " +
				"∀u:(num→set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D))))). " +
				"    u∈«QF».terms(m) ⇒ «V»(0,m,«towerUnit»(m,u))=«towerUnit»(m,«S»(m,u))"},
			{Name: "tower action", Text: "λk:num. λW:A. «restrict»(k,«inverseComponent»(W))"},
			{Name: "term action is restriction", Text: "λk:num. " +
				"∀W:A. " +
				"∀s:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). " +
				"    W∈C.objects ∧ s∈«terms»(k,W).carrier ⇒ " +
				"    «tower action»(k,W,s)=«restrict»(k,«inverseComponent»(W),s)"},
			{Name: "cycle action is restriction", Text: "λk:num. " +
				"∀W:A. " +
				"∀s:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). " +
				"    W∈C.objects ∧ s∈«cycleSheaf»(k,W).carrier ⇒ " +
				"    «tower action»(k,W,s)=«restrict»(k,«inverseComponent»(W),s)"},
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
		Ψ *Expr[category.FunctorOps[A, M, A, M]],
		ψ *Arrow2[A, D, D],
		η *Arrow[A, M],
		β *Arrow[I, I],
		μ *Expr[Fun3[I, A, Z, Z]],
		U *Expr[A],
		given Fact,
	) {
		h := b.Conjuncts(
			given,
			"the coverage",
			"the conservative points",
			"the reference module sheaf",
			"the object",
			"the reference site transport",
			"the point transport",
			"η is a natural isomorphism from the identity",
			"coefficient compatibility",
			"the component at this object is the identity")
		eachPoint := site_points.ConservativePointsArePoints.Read(h[1]).AsFact()
		cov := h[0]
		pre := b.Have(
			"the reference coefficients are a module presheaf",
			"module_site_presheaf(R,C,F,res)",
			By(b.Unfolded(h[2], site.ModuleSiteSheafDef)))
		fixedAt := b.Conjuncts(
			GroupPremises(
				h[4],
				h[6],
				pre,
				h[7],
				h[3],
				h[8],
				At(siteTransportSectionIdentityAt, R, C, J, F, res, Ψ, ψ, η, U)),
			"the automorphism fixes U",
			"the inverse component at U is the identity",
			"ψ is the identity over U")
		fixed := fixedAt[0]
		refAction := b.Have(
			"the reference action agrees with inverse restriction",
			"∀W:A. ∀s:D. W∈C.objects ∧ s∈F(W).carrier ⇒ ψ(W,s)=res(«inverseComponent»(W),s)",
			By(h[4], h[6], pre, h[7], At(siteTransportReferenceCoefficient, R, C, J, F, res, Ψ, ψ, η)))
		data := b.Conjuncts(
			GroupPremises(
				cov,
				h[1],
				h[2],
				h[4],
				h[6],
				At(godementAutomorphismTowerData, R, C, J, X, P, a, F, res, Ψ, ψ, η)),
			"each kernel row has its canonical coefficient transports",
			"the augmentation row is short exact")
		towerAt := func(c *Argument, k *Expr[Nat]) []Fact {
			return c.Conjuncts(
				data[0].At(k),
				"the short exact row",
				"the middle module presheaf",
				"the kernel module presheaf",
				"the middle site transport",
				"the kernel site transport")
		}
		original := b.Have(
			"the reference cochain transport carries the augmentation",
			"cochain_map(R,«QF»,«QF Image»,«S») ∧ (∀s:D. s∈F(U).carrier ⇒ «S»(0,«Faug»(s))=«Faug Image»(s))",
			By(
				h[4],
				h[5],
				h[3],
				cov,
				eachPoint,
				pre,
				godementTransportForwardResolution.At(
					R, C, J, X, P, a, F, res, C, J, X, P, a, F, res, Ψ, ψ, β, μ, U)))
		kernel := b.Have(
			"the cycle transports carry their augmentations",
			"∀k:num. "+
				"    cochain_map(R,«QZ»(k),«QZ Image»(k),«T»(k)) ∧ "+
				"    (∀s:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). "+
				"        s∈«cycleSheaf»(k,U).carrier ⇒ «T»(k,0,«Zaug»(k,s))=«Zaug Image»(k,s))",
			Derive(func(c *Argument) {
				k := c.FixAs[Nat]("k")
				row := towerAt(c, k)
				K, r, tr :=
					c.TermAs[Fun[A, ModuleOps[B, treeClass]]]("«cycleSheaf»(k)"),
					c.TermAs[Fun2[M, treeClass, treeClass]]("«restrict»(k)"),
					c.TermAs[Fun2[A, treeClass, treeClass]]("«tower action»(k)")
				c.Show(
					"apply forward transport to the kernel coefficient presheaf",
					By(
						row[4],
						h[5],
						h[3],
						cov,
						eachPoint,
						row[2],
						godementTransportForwardResolution.At(
							R, C, J, X, P, a, K, r, C, J, X, P, a, K, r, Ψ, tr, β, μ, U)))
			}))
		middle := b.Have(
			"the middle terms have their cochain transports",
			"∀k:num. cochain_map(R,«QG»(k),«QG Image»(k),«V»(k))",
			Derive(func(c *Argument) {
				k := c.FixAs[Nat]("k")
				row := towerAt(c, k)
				L, r, tr :=
					c.TermAs[Fun[A, ModuleOps[B, treeClass]]]("«terms»(k)"),
					c.TermAs[Fun2[M, treeClass, treeClass]]("«restrict»(k)"),
					c.TermAs[Fun2[A, treeClass, treeClass]]("«tower action»(k)")
				c.Show(
					"apply forward transport to the middle coefficient presheaf",
					By(
						row[3],
						h[5],
						h[3],
						cov,
						eachPoint,
						row[1],
						godementTransportForwardResolution.At(
							R, C, J, X, P, a, L, r, C, J, X, P, a, L, r, Ψ, tr, β, μ, U)))
			}))
		cycleRestriction := b.Have(
			"each cycle action is by the corresponding inverse restriction",
			"∀k:num. «cycle action is restriction»(k)",
			StripQuant(),
			StripImp(),
			Basic())
		termRestriction := b.Have(
			"each term action is by the corresponding inverse restriction",
			"∀k:num. «term action is restriction»(k)",
			StripQuant(),
			StripImp(),
			Basic())
		include := b.Have(
			"transport commutes with the kernel inclusions",
			"∀k:num. «kernel Transport Square»(k)",
			Derive(func(c *Argument) {
				k := c.FixAs[Nat]("k")
				row := towerAt(c, k)
				inc := c.Have(
					"the kernel inclusion is a map of the coefficient sheaves",
					"site_sheaf_map(R,C,«cycleSheaf»(k),«restrict»(k),«terms»(k),«restrict»(k),«include»)",
					By(c.Unfolded(row[0], site.SiteShortExactDef)))
				K, L, r, tr :=
					c.TermAs[Fun[A, ModuleOps[B, treeClass]]]("«cycleSheaf»(k)"),
					c.TermAs[Fun[A, ModuleOps[B, treeClass]]]("«terms»(k)"),
					c.TermAs[Fun2[M, treeClass, treeClass]]("«restrict»(k)"),
					c.TermAs[Fun2[A, treeClass, treeClass]]("«tower action»(k)")
				c.Show(
					"apply the coefficient square to the kernel inclusion",
					By(
						cov,
						eachPoint,
						row[2],
						row[1],
						row[4],
						row[3],
						h[5],
						h[6],
						inc,
						cycleRestriction.At(k),
						termRestriction.At(k),
						h[3],
						fixed,
						godementAutomorphismMappedCoefficientSquare.Inst(
							TypeBinder.BindB[B](),
							TypeBinder.BindA[A](),
							TypeBinder.BindM[M](),
							TypeBinder.BindI[I](),
							TypeBinder.BindZ[Z](),
							TypeBinder.BindD[treeClass](),
							TypeBinder.BindE[treeClass]()).At(
							R, C, J, X, P, a, K, r, Ψ, tr, η, β, μ, L, r, tr, c.TermAs[Fun2[A, treeClass, treeClass]](
								"«include»"), U)))
			}))
		project := b.Have(
			"transport commutes with the differential projections",
			"∀k:num. «quotient Transport Square»(k)",
			Derive(func(c *Argument) {
				k := c.FixAs[Nat]("k")
				next := c.TermAs[Nat]("k+1")
				row, successor := towerAt(c, k), towerAt(c, next)
				d := c.Have(
					"the differential is a map into the next kernel sheaf",
					"site_sheaf_map(R,C,«terms»(k),«restrict»(k),«cycleSheaf»(k+1),«restrict»(k+1),«d»(k))",
					By(c.Unfolded(row[0], site.SiteShortExactDef)))
				L, K, r, rNext :=
					c.TermAs[Fun[A, ModuleOps[B, treeClass]]]("«terms»(k)"),
					c.TermAs[Fun[A, ModuleOps[B, treeClass]]]("«cycleSheaf»(k+1)"),
					c.TermAs[Fun2[M, treeClass, treeClass]]("«restrict»(k)"),
					c.TermAs[Fun2[M, treeClass, treeClass]]("«restrict»(k+1)")
				c.Show(
					"apply the coefficient square to the differential",
					By(
						cov,
						eachPoint,
						row[1],
						successor[2],
						row[3],
						successor[4],
						h[5],
						h[6],
						d,
						termRestriction.At(k),
						cycleRestriction.At(next),
						h[3],
						fixed,
						godementAutomorphismMappedCoefficientSquare.Inst(
							TypeBinder.BindB[B](),
							TypeBinder.BindA[A](),
							TypeBinder.BindM[M](),
							TypeBinder.BindI[I](),
							TypeBinder.BindZ[Z](),
							TypeBinder.BindD[treeClass](),
							TypeBinder.BindE[treeClass]()).At(
							R,
							C,
							J,
							X,
							P,
							a,
							L,
							r,
							Ψ,
							c.TermAs[Fun2[A, treeClass, treeClass]]("«tower action»(k)"),
							η,
							β,
							μ,
							K,
							rNext,
							c.TermAs[Fun2[A, treeClass, treeClass]]("«tower action»(k+1)"),
							c.TermAs[Fun2[A, treeClass, treeClass]]("«d»(k)"),
							U)))
			}))
		zero := b.Ctx().Nat(0)
		rowZero := towerAt(b, zero)
		unit := b.Have(
			"the augmentation is a morphism to the first term",
			"site_sheaf_map(R,C,F,res,«terms»(0),«restrict»(0),«unit»)",
			By(b.Unfolded(data[1], site.SiteShortExactDef)))
		unitSquare := b.Have(
			"transport commutes with the augmentation",
			"«unit Transport Square»",
			By(
				cov,
				eachPoint,
				pre,
				rowZero[1],
				h[4],
				rowZero[3],
				h[5],
				h[6],
				unit,
				refAction,
				termRestriction.At(zero),
				h[3],
				fixed,
				godementAutomorphismMappedCoefficientSquare.Inst(
					TypeBinder.BindB[B](),
					TypeBinder.BindA[A](),
					TypeBinder.BindM[M](),
					TypeBinder.BindI[I](),
					TypeBinder.BindZ[Z](),
					TypeBinder.BindD[D](),
					TypeBinder.BindE[treeClass]()).At(
					R,
					C,
					J,
					X,
					P,
					a,
					F,
					res,
					Ψ,
					ψ,
					η,
					β,
					μ,
					b.TermAs[Fun[A, ModuleOps[B, treeClass]]]("«terms»(0)"),
					b.TermAs[Fun2[M, treeClass, treeClass]]("«restrict»(0)"),
					b.TermAs[Fun2[A, treeClass, treeClass]]("«tower action»(0)"),
					b.TermAs[Fun2[A, D, treeClass]]("«unit»"),
					U)))
		b.Show(
			"the transports are cochain maps commuting with the maps of the tower",
			By(original, kernel, middle, include, project, unitSquare))
	}),
})}

// godementAutomorphismTransportIdentity — for an automorphism Ψ of the
// site with a natural isomorphism η from the identity that is the identity
// at U, the transport of F along (Ψ, ψ) fixes every cohomology class at U:
// it is the identity on sections over U, hence on the classes of degree
// zero, and dimension shifting along the tower of kernels of the Godement
// resolution carries that to every degree (cohomology_long_exact.CohomologyTowerIdentity).
var godementAutomorphismTransportIdentity = godementAutomorphismTransportIdentityThm{family.Add(registry.ProofEntry{
	Name: "godementAutomorphismTransportIdentity",
	Key:  "prop_2d31e0b0e4c2b608",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A,M). " +
			"∀J:(A→set(set(M))). " +
			"∀X:set(I). " +
			"∀P:(I→A→set(Z)). " +
			"∀a:(I→M→Z→Z). " +
			"∀F:(A→module_ops(B,D)). " +
			"∀res:(M→D→D). " +
			"∀Ψ:functor_ops(A,M,A,M). " +
			"∀ψ:(A→D→D). " +
			"∀η:(A→M). " +
			"∀β:(I→I). " +
			"∀μ:(I → A → Z → Z). " +
			"∀U:A. " +
			"∀n:num. " +
			"∀κ:set(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))).",
		Hypotheses: []string{
			"coverage(C,J)",
			"conservative_points(C,J,X,P,a)",
			"module_site_sheaf(R,C,J,F,res)",
			"U∈C.objects",
			"site_transport(R,C,J,F,res,C,J,F,res,Ψ,ψ)",
			"site_points_transport(C,X,P,a,X,P,a,Ψ,β,μ)",
			"natural_isomorphism(C,C,identity_functor(C),Ψ,η)",
			"∀W:A. ∀s:D. W∈C.objects ∧ s∈F(W).carrier ⇒ res(η(W),ψ(W,s))=s",
			"η(U)=C.identity(U)",
			"κ ∈ «original»(n).carrier",
		},
		Conclusion: "cohomology_map(«QF Image», «S», n, κ) = κ",
		Abbrev: Abbrev{
			{Name: "terms", Text: "godement_module(R, C, X, P, a, F, res)"},
			{Name: "restrict", Text: "godement_restriction(R, C, X, P, a, F, res)"},
			{Name: "d", Text: "godement_differential(R, C, X, P, a, F, res)"},
			{Name: "cycles", Text: "λn:num. λU:A. " +
				"    group_kernel(«terms»(n + 1, U).zero, «terms»(n, U).carrier, «d»(n, U))"},
			{Name: "cycleSheaf", Text: "λn:num. λU:A. restrict_module(«terms»(n, U), «cycles»(n, U))"},
			{Name: "include", Text: "λV:A. λs:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). s"},
			{Name: "unit", Text: "godement_unit(R,C,X,P,a,F,res)"},
			{Name: "QF", Text: "godement_complex(R,C,X,P,a,F,res,U)"},
			{Name: "QG", Text: "λk:num. godement_complex(R,C,X,P,a,«terms»(k),«restrict»(k),U)"},
			{Name: "QZ", Text: "λk:num. godement_complex(R,C,X,P,a,«cycleSheaf»(k),«restrict»(k),U)"},
			{Name: "towerInclusion", Text: "λk:num. λm:num. " +
				"    godement_complex_map(R,C,X,P,a,«terms»(k),«restrict»(k),U,«include»)"},
			{Name: "towerProjection", Text: "λk:num. λm:num. " +
				"    godement_complex_map(R,C,X,P,a,«cycleSheaf»(k+1),«restrict»(k+1),U,«d»(k))"},
			{Name: "towerUnit", Text: "λm:num. " +
				"    godement_complex_map(R,C,X,P,a,«terms»(0),«restrict»(0),U,«unit»)"},
			{Name: "original", Text: "sheaf_cohomology(R,C,X,P,a,F,res,U)"},
			{Name: "Faug", Text: "λs:D. λm:num. COND(m=0,«unit»(U,s),«terms»(m,U).zero)"},
			{Name: "Zaug", Text: "λk:num. λs:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). λm:num. " +
				"    COND(m=0,godement_unit(R,C,X,P,a,«cycleSheaf»(k),«restrict»(k),U,s),godement_module( " +
				"            R,C,X,P,a,«cycleSheaf»(k),«restrict»(k),m,U).zero)"},
			{Name: "T", Text: "λk:num. λm:num. " +
				"    godement_complex_transport( " +
				"        R,C,X,P,a,«cycleSheaf»(k),«restrict»(k),X,P,Ψ,λW:A. «restrict»(k,«inverseComponent»(W)),β,μ,U)"},
			{Name: "V", Text: "λk:num. λm:num. " +
				"    godement_complex_transport( " +
				"        R,C,X,P,a,«terms»(k),«restrict»(k),X,P,Ψ,λW:A. «restrict»(k,«inverseComponent»(W)),β,μ,U)"},
			{Name: "S", Text: "λm:num. godement_complex_transport(R,C,X,P,a,F,res,X,P,Ψ,ψ,β,μ,U)"},
			{Name: "QF Image", Text: "godement_complex(R,C,X,P,a,F,res,Ψ.obj(U))"},
			{Name: "QZ Image", Text: "λk:num. " +
				"    godement_complex(R,C,X,P,a,«cycleSheaf»(k),«restrict»(k),Ψ.obj(U))"},
			{Name: "Zaug Image", Text: "λk:num. " +
				"λs:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). " +
				"λm:num. " +
				"    COND( " +
				"        m=0,godement_unit(R,C,X,P,a,«cycleSheaf»(k),«restrict»(k),Ψ.obj(U),«restrict»(k,«inverseComponent»(U),s)),godement_module( " +
				"            R,C,X,P,a,«cycleSheaf»(k),«restrict»(k),m,Ψ.obj(U)).zero)"},
			{Name: "tower action", Text: "λk:num. λW:A. «restrict»(k,«inverseComponent»(W))"},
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
		Ψ *Expr[category.FunctorOps[A, M, A, M]],
		ψ *Arrow2[A, D, D],
		η *Arrow[A, M],
		β *Arrow[I, I],
		μ *Expr[Fun3[I, A, Z, Z]],
		U *Expr[A],
		n *Expr[Nat],
		κ *Expr[Set[cochainTreeFamily]],
		given Fact,
	) {
		h := b.Conjuncts(
			given,
			"the coverage",
			"the conservative points",
			"the reference module sheaf",
			"the object",
			"the reference site transport",
			"the point transport",
			"η is a natural isomorphism from the identity",
			"coefficient compatibility",
			"the component at this object is the identity",
			"κ is a class of degree n")
		cov := h[0]
		pre := b.Have(
			"the reference coefficients are a module presheaf",
			"module_site_presheaf(R,C,F,res)",
			By(b.Unfolded(h[2], site.ModuleSiteSheafDef)))
		fixedAt := b.Conjuncts(
			GroupPremises(
				h[4],
				h[6],
				pre,
				h[7],
				h[3],
				h[8],
				At(siteTransportSectionIdentityAt, R, C, J, F, res, Ψ, ψ, η, U)),
			"the automorphism fixes U",
			"the inverse component at U is the identity",
			"ψ is the identity over U")
		fixed := fixedAt[0]
		data := b.Conjuncts(
			GroupPremises(
				cov,
				h[1],
				h[2],
				h[4],
				h[6],
				At(godementAutomorphismTowerData, R, C, J, X, P, a, F, res, Ψ, ψ, η)),
			"each kernel row has its canonical coefficient transports",
			"the augmentation row is short exact")
		towerAt := func(c *Argument, k *Expr[Nat]) []Fact {
			return c.Conjuncts(
				data[0].At(k),
				"the short exact row",
				"the middle module presheaf",
				"the kernel module presheaf",
				"the middle site transport",
				"the kernel site transport")
		}
		maps := b.Conjuncts(
			GroupPremises(
				h[0],
				h[1],
				h[2],
				h[3],
				h[4],
				h[5],
				h[6],
				h[7],
				h[8],
				At(godementAutomorphismTowerMaps, R, C, J, X, P, a, F, res, Ψ, ψ, η, β, μ, U)),
			"the transport of F is a cochain map",
			"it carries the augmentation of a section to that of its image",
			"the transports of the kernel sheaves are cochain maps carrying their augmentations",
			"the transports of the terms are cochain maps",
			"they commute with the inclusions of the kernels",
			"they commute with the differentials onto the next kernels",
			"they commute with the augmentation")
		kernel, middle, include, project, unitSquare := maps[2], maps[3], maps[4], maps[5], maps[6]
		cochains := b.Have(
			"each kernel transport is a cochain map",
			"∀k:num. cochain_map(R,«QZ»(k),«QZ Image»(k),«T»(k))",
			By(kernel))
		augments := b.Have(
			"each kernel transport preserves its packed augmentation",
			Statement{
				Binders: "∀k:num. ∀s:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))).",
				Hypotheses: []string{
					"s ∈ «cycleSheaf»(k, U).carrier",
				},
				Conclusion: "«T»(k, 0, «Zaug»(k, s)) = «Zaug Image»(k, s)",
			},
			By(kernel))
		zero := b.Ctx().Nat(0)
		first := b.Have(
			"the successor of zero is one",
			"0+1=1",
			ByArith())
		sourceMap := []Fact{b.Simplified(maps[0], Fwd(fixed)), b.Simplified(maps[1], Fwd(fixed))}
		cycleMaps := b.Simplified(cochains, Fwd(fixed))
		termMaps := b.Simplified(middle, Fwd(fixed))
		cycleAugmentations := b.Simplified(augments, Fwd(fixed))
		sourceAugmentation := b.Have(
			"the transport of F fixes the augmented sections over U",
			"∀s:D. s∈F(U).carrier ⇒ «S»(0,«Faug»(s))=«Faug»(s)",
			Derive(func(c *Argument) {
				s := c.FixAs[D]("s")
				in := c.Assume()
				c.Show(
					"ψ is the identity over U",
					By(in, fixedAt[2].At(s), sourceMap[1].At(s)))
			}))
		QF := b.TermAs[chain_complex.ComplexOps[B, cochainTreeFamily]]("«QF»")
		sourceZeroClasses := b.Have(
			"the transport of F is the identity on its cohomology of degree zero",
			Statement{
				Binders: "∀κ:set(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))).",
				Hypotheses: []string{
					"κ ∈ sheaf_cohomology(R, C, X, P, a, F, res, U, 0).carrier",
				},
				Conclusion: "cohomology_map(«QF», «S», 0, κ) = κ",
			},
			By(
				cov,
				h[1],
				h[2],
				h[3],
				sourceMap[0],
				sourceAugmentation,
				At(godementTransportDegreeZeroIdentity, R, C, J, X, P, a, F, res, U, b.Term("«S»"))))
		sourceZero := b.Have(
			"the transport of F is the identity on the classes of degree zero",
			Statement{
				Binders: "∀t:set(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))).",
				Hypotheses: []string{
					"t ∈ cohomology(«QF», 0)",
				},
				Conclusion: "cohomology_map(«QF», «S», 0, t) = t",
			},
			Derive(func(c *Argument) {
				t := c.FixAs[Set[cochainTreeFamily]]("t")
				class := c.Have(
					"t is a class of degree zero of the cohomology of F",
					"t∈sheaf_cohomology(R,C,X,P,a,F,res,U,0).carrier",
					Simp(Fwd(sheaf_cohomology.SheafCohomologyDef)),
					By(c.Assume(), cochain_complex.CohomologyClassCarrier.At(QF, zero)))
				c.Show(
					"so the transport fixes it",
					By(class, sourceZeroClasses.At(t)))
			}))
		cycleZero := b.Have(
			"each transport of a kernel sheaf is the identity on the classes of degree zero",
			Statement{
				Binders: "∀k:num. " +
					"∀t:set(num → " +
					"        set(prod(num, num → prod(I, Z)) → " +
					"            prod(A, prod(Z, set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))))))).",
				Hypotheses: []string{
					"t ∈ cohomology(«QZ»(k), 0)",
				},
				Conclusion: "cohomology_map(«QZ»(k), «T»(k), 0, t) = t",
			},
			Derive(func(c *Argument) {
				k := c.FixAs[Nat]("k")
				row := towerAt(c, k)
				kernelSheaf := c.Have(
					"the kernel sheaf is a sheaf of modules",
					"module_site_sheaf(R,C,J,«cycleSheaf»(k),«restrict»(k))",
					By(c.Unfolded(row[0], site.SiteShortExactDef)))
				restrictions := c.Conjuncts(
					c.Unfolded(site.ModulePresheafSets.Read(row[2]), site.SitePresheafDef),
					"the category",
					"restriction keeps sections",
					"the identity restricts to the identity",
					"restrictions compose")
				unchanged := c.Have(
					"restriction along the identity of U fixes the kernel sections",
					Statement{
						Binders: "∀s:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))).",
						Hypotheses: []string{
							"s ∈ «cycleSheaf»(k, U).carrier",
						},
						Conclusion: "«T»(k, 0, «Zaug»(k, s)) = «Zaug»(k, s)",
					},
					Derive(func(d *Argument) {
						s := d.FixAs[treeClass]("s")
						in := d.Assume()
						d.Show(
							"the inverse component at U is the identity",
							By(in, h[3], fixedAt[1], restrictions[2].At(U, s), cycleAugmentations.At(k, s)))
					}))
				zeroClasses := c.Have(
					"the transport of the kernel sheaf is the identity on its cohomology of degree zero",
					Statement{
						Binders: "∀κ:set(num → " +
							"        set(prod(num, num → prod(I, Z)) → " +
							"            prod(A, prod(Z, set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))))))).",
						Hypotheses: []string{
							"κ ∈ sheaf_cohomology(R, C, X, P, a, «cycleSheaf»(k), «restrict»(k), U, 0).carrier",
						},
						Conclusion: "cohomology_map(«QZ»(k), «T»(k), 0, κ) = κ",
					},
					By(
						cov,
						h[1],
						kernelSheaf,
						h[3],
						cycleMaps.At(k),
						unchanged,
						At(
							godementTransportDegreeZeroIdentity,
							R,
							C,
							J,
							X,
							P,
							a,
							c.Term("«cycleSheaf»(k)"),
							c.Term("«restrict»(k)"),
							U,
							c.Term("«T»(k)"))))
				t := c.FixAs[towerCohomologyClass]("t")
				class := c.Have(
					"t is a class of degree zero of the cohomology of the kernel sheaf",
					"t∈sheaf_cohomology(R,C,X,P,a,«cycleSheaf»(k),«restrict»(k),U,0).carrier",
					Simp(Fwd(sheaf_cohomology.SheafCohomologyDef)),
					By(
						c.Assume(),
						cochain_complex.CohomologyClassCarrier.At(
							c.TermAs[chain_complex.ComplexOps[B, Fun[Nat, towerTreeClass]]]("«QZ»(k)"), zero)))
				c.Show(
					"so the transport fixes it",
					By(class, zeroClasses.At(t)))
			}))
		tower := b.Conjuncts(
			GroupPremises(
				cov, h[1], h[2], h[3], At(godement_acyclic.GodementCohomologyTower, R, C, J, X, P, a, F, res, U)),
			"the rows of the tower are short exact",
			"its foot is short exact",
			"the complexes of the terms are exact in positive degrees")
		class := b.Have(
			"κ is a class of degree n of the complex at U",
			"κ∈cohomology(«QF»,n)",
			By(
				b.Simplified(h[9], Fwd(sheaf_cohomology.SheafCohomologyDef)),
				cochain_complex.CohomologyClassCarrier.At(QF, n)))
		transports := b.Have(
			"the transports of the kernels and of the terms are cochain maps",
			"∀k:num. cochain_map(R,«QZ»(k),«QZ»(k),«T»(k)) ∧ cochain_map(R,«QG»(k),«QG»(k),«V»(k))",
			By(cycleMaps, termMaps))
		shifted := b.Simplified(GroupPremises(
			tower[0],
			tower[1],
			tower[2],
			sourceMap[0],
			transports,
			include,
			project,
			unitSquare,
			b.Simplified(project.At(zero), Fwd(first)),
			sourceZero,
			cycleZero,
			class,
			At(
				cohomology_long_exact.CohomologyTowerIdentity,
				R,
				b.Term("«QF»"),
				b.Term("«QZ»"),
				b.Term("«QG»"),
				b.Term("«towerInclusion»"),
				b.Term("«towerProjection»"),
				b.Term("«towerUnit»"),
				b.Term("«towerProjection»(0)"),
				b.Term("«S»"),
				b.Term("«T»"),
				b.Term("«V»"),
				n,
				κ)))
		b.Show(
			"by dimension shifting along the tower the transport fixes κ",
			Simp(Fwd(fixed)),
			By(shifted))

	}),
})}
