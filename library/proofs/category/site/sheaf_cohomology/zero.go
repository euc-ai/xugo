// Degree zero: a class of degree 0 killed by the differential is the unit
// of a section glued from its local representatives, and the cohomology in
// degree zero is the sections (SheafCohomologyZero).

package sheaf_cohomology

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/chain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/cartesian/carrier"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_coefficients"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_complex"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_terms"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_trees"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/category/site/site_points"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// SheafCohomologyZero — for a conservative family of points, the sections of
// a sheaf of modules over an object are, through the unit, the 0-cocycles of
// its complex of sections; and the identification is natural: a map of
// presheaves carries the unit of a section to the unit of its image, placed
// in degree zero.
var SheafCohomologyZero = sheafCohomologyZeroThm{family.Add(registry.ProofEntry{
	Name: "SheafCohomologyZero",
	Key:  "prop_cdf82c6475bb9f1",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀J:(A → set(set(M))). " +
			"∀X:set(I). " +
			"∀P:(I → A → set(Z)). " +
			"∀a:(I → M → Z → Z). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀U:A.",
		Hypotheses: []string{
			"coverage(C, J)",
			"conservative_points(C, J, X, P, a)",
			"module_site_sheaf(R, C, J, F, res)",
			"U ∈ C.objects",
		},
		Conclusion: "module_isomorphism(R, " +
			"    F(U), " +
			"    restrict_module(complex_module(«complex», 0), cocycles(«complex», 0)), " +
			"    «augmentation») ∧ " +
			"(∀K:(A → module_ops(B, E)). ∀r:(M → E → E). ∀φ:(A → D → E). " +
			"    module_site_presheaf(R, C, K, r) ∧ site_sheaf_map(R, C, F, res, K, r, φ) ⇒ " +
			"    (∀s:D. " +
			"        s ∈ F(U).carrier ⇒ " +
			"        godement_complex_map(R, C, X, P, a, K, r, U, φ, «augmentation»(s)) = " +
			"        (λm:num. " +
			"            COND(m = 0, " +
			"                godement_unit(R, C, X, P, a, K, r, U, φ(U, s)), " +
			"                godement_module(R, C, X, P, a, K, r, m, U).zero))))",
		Abbrev: Abbrev{
			{Name: "complex", Text: "godement_complex(R, C, X, P, a, F, res, U)"},
			// A section as a cochain of degree 0: the class of the family of its germs, and the zero classes elsewhere.
			{Name: "augmentation", Text: "λs:D. λm:num. " +
				"    COND(m = 0, " +
				"        godement_unit(R, C, X, P, a, F, res, U, s), " +
				"        godement_module(R, C, X, P, a, F, res, m, U).zero)"},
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
		given Fact,
	) {
		h := b.Conjuncts(
			given,
			"the coverage",
			"the conservative points",
			"the coefficient sheaf",
			"the object")
		eachPoint := site_points.ConservativePointsArePoints.Read(h[1]).AsFact()
		presheaf := b.Have(
			"the coefficient sheaf is a module presheaf",
			"module_site_presheaf(R,C,F,res)",
			By(given, site.ModuleSiteSheafDef.At(R, C, J, F, res)))
		b.Show(
			"the augmentation is an isomorphism onto zero cocycles and commutes with coefficient maps",
			SplitConj(
				Case(
					"sections identify with zero cocycles",
					By(given, GodementZeroAugmentation.At(R, C, J, X, P, a, F, res, U))),
				Case(
					"coefficient maps commute with the augmentation",
					Derive(func(c *Argument) {
						K := c.FixAs[Fun[A, ModuleOps[B, E]]]("K")
						r := c.FixAs[Fun2[M, E, E]]("r")
						φ := c.FixAs[Fun2[A, D, E]]("φ")
						mapLaws := c.Assume()
						s := c.FixAs[D]("s")
						c.Show(
							"the coefficient map takes the supported unit to the new supported unit",
							By(
								h[0],
								eachPoint,
								presheaf,
								mapLaws,
								h[3],
								c.Assume(),
								GodementZeroAugmentationMap.At(R, C, J, X, P, a, F, res, K, r, φ, U, s)))
					})),
			))
	}),
})}

// godementUnitGluing — for a conservative family of points, a class of degree
// 0 whose germs come from sections of the sheaf at every point is the unit of
// a section.
var godementUnitGluing = godementUnitGluingThm{family.Add(registry.ProofEntry{
	Name: "godementUnitGluing",
	Key:  "prop_229828f1a138174d",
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
			"∀γ:set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D)))).",
		Hypotheses: []string{
			"coverage(C,J)",
			"conservative_points(C,J,X,P,a)",
			"module_site_sheaf(R,C,J,F,res)",
			"U∈C.objects",
			"γ∈«termZero».carrier",
			"∀i:I. ∀x:Z. " +
				"    i∈X ∧ x∈P(i,U) ⇒ " +
				"    ∃σ:set(prod(A,prod(Z,D))). " +
				"        σ∈site_stalk(C,P(i),a(i),F,res).carrier ∧ «zeroStalkMap»(i,σ)=«zeroGerm»(i,U,x,γ)",
		},
		Conclusion: "∃s:D. s∈F(U).carrier ∧ «unit»(s)=γ",
		Abbrev: Abbrev{
			{Name: "unit", Text: "godement_unit(R,C,X,P,a,F,res,U)"},
			{Name: "termZero", Text: "godement_module(R,C,X,P,a,F,res,0,U)"},
			{Name: "units", Text: "godement_unit(R,C,X,P,a,F,res)"},
			{Name: "zeroTerms", Text: "godement_module(R,C,X,P,a,F,res,0)"},
			{Name: "zeroRestriction", Text: "godement_restriction(R,C,X,P,a,F,res,0)"},
			{Name: "zeroGerm", Text: "λi:I. " +
				"    site_germ(C,P(i),a(i),λW:A. «zeroTerms»(W).carrier,«zeroRestriction»)"},
			{Name: "zeroStalkMap", Text: "λi:I. " +
				"    site_stalk_map(C,P(i),a(i),λW:A. «zeroTerms»(W).carrier,«zeroRestriction»,«units»)"},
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
		γ *Expr[treeClass],
		given Fact,
	) {
		G := b.TermAs[Fun[A, ModuleOps[B, treeClass]]]("«zeroTerms»")
		restrictions := b.TermAs[Fun2[M, treeClass, treeClass]]("«zeroRestriction»")
		unit := b.TermAs[Fun2[A, D, treeClass]]("«units»")
		facts := b.Conjuncts(
			given,
			"the coverage",
			"the conservative points",
			"the coefficient sheaf",
			"the object",
			"the class",
			"every germ of the class lifts")
		eachPoint := site_points.ConservativePointsArePoints.Read(facts[1]).AsFact()
		source := b.Have(
			"the source is a module presheaf",
			"module_site_presheaf(R,C,F,res)",
			By(given, site.ModuleSiteSheafDef.At(R, C, J, F, res)))
		target := b.Have(
			"degree zero is a module sheaf",
			"module_site_sheaf(R,C,J,«zeroTerms»,«zeroRestriction»)",
			By(
				facts[0],
				eachPoint,
				source,
				godement_terms.GodementLevelsSheaves.At(R, C, J, X, P, a, F, res, b.TermAs[Nat]("0"))))
		targetPresheaf := b.Have(
			"degree zero is a module presheaf",
			"module_site_presheaf(R,C,«zeroTerms»,«zeroRestriction»)",
			By(target, site.ModuleSiteSheafDef.At(R, C, J, G, restrictions)))
		morphism := b.Have(
			"the unit is a sheaf map",
			"site_sheaf_map(R,C,F,res,«zeroTerms»,«zeroRestriction»,«units»)",
			By(facts[0], eachPoint, source, godement_terms.GodementUnitSheafMap.At(R, C, J, X, P, a, F, res)))
		injective := b.Have(
			"the unit is injective over every object",
			"∀W:A. W∈C.objects ⇒ injective_on(F(W).carrier,«units»(W))",
			Derive(func(c *Argument) {
				W := c.FixAs[A]("W")
				c.Show(
					"use conservativity for the sectionwise unit",
					By(given, c.Assume(), godement_terms.GodementUnitInjective.At(R, C, J, X, P, a, F, res, W)))
			}))
		T, cover := b.ObtainAs[Set[M]](
			"choose a cover on which the section lifts",
			"∃T:set(M). "+
				"    T∈J(U) ∧ "+
				"    (∀f:M. f∈T ⇒ ∃s:D. s∈F(C.source(f)).carrier ∧ «units»(C.source(f),s)=«zeroRestriction»(f,γ))",
			By(
				given,
				source,
				targetPresheaf,
				morphism,
				At(site_points.SectionLocallyInImage, R, C, J, X, P, a, F, res, G, restrictions, unit, U, γ)))
		b.Show(
			"the local lifts glue to a section",
			By(
				given,
				target,
				morphism,
				injective,
				cover,
				At(site.GlueSectionPreimages, R, C, J, F, res, G, restrictions, unit, U, γ, T)))
	}),
})}

// GodementZeroAugmentation — for a conservative family of points, the sections
// of a sheaf are, through the unit, the 0-cocycles of its complex of sections.
var GodementZeroAugmentation = godementZeroAugmentationThm{family.Add(registry.ProofEntry{
	Name: "GodementZeroAugmentation",
	Key:  "prop_aa9e0a3a6903ed6",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A,M). " +
			"∀J:(A→set(set(M))). " +
			"∀X:set(I). " +
			"∀P:(I→A→set(Z)). " +
			"∀a:(I→M→Z→Z). " +
			"∀F:(A→module_ops(B,D)). " +
			"∀res:(M→D→D). " +
			"∀U:A.",
		Hypotheses: []string{
			"coverage(C,J)",
			"conservative_points(C,J,X,P,a)",
			"module_site_sheaf(R,C,J,F,res)",
			"U∈C.objects",
		},
		Conclusion: "module_isomorphism(R,F(U),«cycle module»,«augmentation»)",
		Abbrev: Abbrev{
			{Name: "unit", Text: "godement_unit(R,C,X,P,a,F,res,U)"},
			{Name: "termZero", Text: "godement_module(R,C,X,P,a,F,res,0,U)"},
			{Name: "termLevel", Text: "λk:num. godement_module(R,C,X,P,a,F,res,k,U)"},
			{Name: "termComplex", Text: "godement_complex(R,C,X,P,a,F,res,U)"},
			{Name: "cycles", Text: "cocycles(«termComplex»,0)"},
			{Name: "cochainZeroModule", Text: "complex_module(«termComplex»,0)"},
			{Name: "cycle module", Text: "restrict_module(«cochainZeroModule»,«cycles»)"},
			{Name: "insert", Text: "λγ:set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D)))). λm:num. " +
				"    COND(m=0,γ,«termLevel»(m).zero)"},
			{Name: "augmentation", Text: "λs:D. «insert»(«unit»(s))"},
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
		given Fact,
	) {
		zero := b.Ctx().Nat(0)
		facts := b.Conjuncts(
			given,
			"the coverage",
			"the conservative points",
			"the coefficient sheaf",
			"the object")
		eachPoint := site_points.ConservativePointsArePoints.Read(facts[1]).AsFact()
		presheaf := b.Have(
			"the sheaf is a module presheaf",
			"module_site_presheaf(R,C,F,res)",
			By(given, site.ModuleSiteSheafDef.At(R, C, J, F, res)))
		complex := b.Have(
			"the Godement terms form a cochain complex",
			"cochain_complex(R,«termComplex»)",
			By(
				facts[0],
				eachPoint,
				presheaf,
				facts[3],
				godement_complex.GodementComplexes.At(R, C, J, X, P, a, F, res, U)))
		unit := b.Have(
			"the unit is linear into the zero term",
			"module_homomorphism(R,F(U),«termZero»,«unit»)",
			By(
				facts[0],
				eachPoint,
				presheaf,
				facts[3],
				godement_terms.GodementUnitLinear.At(R, C, J, X, P, a, F, res, U)))
		pad := b.Have(
			"padding the zero term is linear into the cochain module",
			"module_homomorphism(R,«termZero»,«cochainZeroModule»,«insert»)",
			By(
				complex,
				module_homomorphism.HomTarget.Read(unit),
				godement_complex.GodementDegreeEvaluation.At(R, C, X, P, a, F, res, zero, U)))
		cochain := b.TermAs[ModuleOps[B, cochainTreeFamily]]("«cochainZeroModule»")
		term := b.TermAs[ModuleOps[B, treeClass]]("«termZero»")
		cycles := b.TermAs[Set[cochainTreeFamily]]("«cycles»")
		aug := b.TermAs[Fun[D, cochainTreeFamily]]("«augmentation»")
		insert := b.TermAs[Fun[treeClass, cochainTreeFamily]]("«insert»")
		u := b.TermAs[Fun[D, treeClass]]("«unit»")
		fCarrier := b.TermAs[Set[D]]("F(U).carrier")
		linear := b.Have(
			"the padded unit is a linear map to cochains",
			"module_homomorphism(R,F(U),«cochainZeroModule»,«augmentation»)",
			By(
				unit,
				pad,
				module_homomorphism.HomCompose.At(R, F.Apply(U), term, cochain, u, insert),
				functions.ComposeApply.At(insert, u)))
		cycleSubmodule := b.Have(
			"zero cocycles are a submodule of zero cochains",
			"submodule(R,«cochainZeroModule»,«cycles»)",
			By(cochain_complex.CocyclesSubmodule.Read(complex).AsFact().At(zero)))
		carrier := b.Have(
			"the zero-cycle module has the cocycles as carrier",
			"«cycle module».carrier=«cycles»",
			Simp(Fwd(module_record.RestrictModuleDef), Fwd(module_record.ModCarrierDef)),
			Basic())
		terms := b.Have(
			"the cochain module carrier is the zero term of the complex",
			"«cochainZeroModule».carrier=«termComplex».terms(0)",
			Simp(Fwd(chain_complex.ComplexModuleDef), Fwd(module_record.ModCarrierDef)),
			Basic())
		into := b.Have(
			"each unit section is a padded zero cocycle",
			"∀s:D. s∈F(U).carrier ⇒ «augmentation»(s)∈«cycles»",
			Derive(func(c *Argument) {
				s := c.FixAs[D]("s")
				in := c.Assume()
				section := c.TermAs[treeClass]("«unit»(s)")
				input := c.TermAs[cochainTreeFamily]("«augmentation»(s)")
				inUnit := c.Have(
					"the unit class belongs to the term",
					"«unit»(s)∈«termZero».carrier",
					By(in, module_homomorphism.HomIn.Read(unit).AsFact().At(s)))
				zeroDiff := c.Have(
					"the class differential is zero on the unit",
					"godement_differential(R,C,X,P,a,F,res,0,U,«unit»(s))=«termLevel»(1).zero",
					By(inUnit, given, in, GodementZeroClassKernel.At(R, C, J, X, P, a, F, res, U, section)))
				c.Show(
					"padding a closed degree-zero class gives a cocycle",
					By(
						in,
						terms,
						zeroDiff,
						module_homomorphism.HomIn.Read(linear).AsFact().At(s),
						godementSupportedZeroCycle.At(R, C, X, P, a, F, res, U, input)))
			}))
		morphism := b.Have(
			"the unit is linear as a map to zero cocycles",
			"module_homomorphism(R,F(U),«cycle module»,«augmentation»)",
			By(
				linear,
				cycleSubmodule,
				into,
				module_homomorphism.HomCorestrict.At(R, F.Apply(U), cochain, aug, cycles)))
		injective := b.Have(
			"the augmentation is injective on sections",
			"injective_on(F(U).carrier,«augmentation»)",
			Simp(Fwd(functions.InjectiveOnDef)),
			Derive(func(c *Argument) {
				c.FixAs[D]("s")
				c.FixAs[D]("t")
				h := c.Assume()
				eq := c.Have(
					"the padded classes are equal",
					"«augmentation»(s)=«augmentation»(t)",
					By(h))
				at := c.Have(
					"their degree-zero classes are equal",
					"«augmentation»(s,0)=«augmentation»(t,0)",
					eq.CongrArg(c.Term("λx:(num→set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D))))). x(0)")),
					Basic())
				c.Show(
					"the unit is injective on sections",
					By(
						given,
						h,
						at,
						godement_terms.GodementUnitInjective.At(R, C, J, X, P, a, F, res, U),
						functions.InjectiveOnDef.At(fCarrier, u)))
			}))
		onto := b.Have(
			"every zero cocycle arises from a section",
			Statement{
				Binders: "∀γ:(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))).",
				Hypotheses: []string{
					"γ ∈ «cycles»",
				},
				Conclusion: "∃s:D. s ∈ F(U).carrier ∧ «augmentation»(s) = γ",
			},
			Derive(func(c *Argument) {
				gamma := c.FixAs[cochainTreeFamily]("γ")
				in := c.Assume()
				active := c.TermAs[treeClass]("γ(0)")
				cochain := c.Have(
					"the zero cocycle is a zero cochain",
					"γ∈«termComplex».terms(0)",
					By(in, godementSupportedZeroCycle.At(R, C, X, P, a, F, res, U, gamma)))
				support := c.Have(
					"the zero cocycle is supported in degree zero",
					"γ(0)∈«termZero».carrier ∧ (∀k:num. k≠0 ⇒ γ(k)=«termLevel»(k).zero)",
					By(cochain, godement_complex.GodementCochainCoordinates.At(R, C, X, P, a, F, res, U, zero, gamma)))
				s, section := c.ObtainAs[D](
					"choose the source section of the closed class",
					"∃s:D. s∈F(U).carrier ∧ «unit»(s)=γ(0)",
					By(
						in,
						given,
						support,
						godementSupportedZeroCycle.At(R, C, X, P, a, F, res, U, gamma),
						GodementZeroClassKernel.At(R, C, J, X, P, a, F, res, U, active)))
				equal := c.Have(
					"padding the section reproduces the cocycle",
					"«augmentation»(s)=γ",
					Funext(),
					Derive(func(d *Argument) {
						d.FixAs[Nat]("k")
						d.Cases(d.Term("k=0"))
						d.When(
							"degree zero",
							func(e *Argument, at Fact) {
								e.Show(
									"read the unit class",
									By(section, at))
							})
						d.Otherwise(
							"off degree zero",
							func(e *Argument, off Fact) {
								e.Show(
									"both families evaluate to zero",
									By(support, off))
							})
					}))
				c.Take(s)
				c.Show(
					"this section maps to the cocycle",
					By(section, equal))
			}))
		image := b.Have(
			"the augmentation maps onto the cocycle carrier",
			"image(«augmentation»,F(U).carrier)=«cycles»",
			Simp(Fwd(set_basic.Extension)),
			Derive(func(c *Argument) {
				gamma := c.FixAs[cochainTreeFamily]("γ")
				c.Show(
					"the image consists exactly of zero cocycles",
					By(into, onto.At(gamma), set_basic.InImage.At(aug, fCarrier, gamma)))
			}))
		b.Show(
			"the augmentation is a bijective linear map to zero cocycles",
			By(
				morphism,
				injective,
				image,
				carrier,
				module_homomorphism.ModuleIsomorphismDef.At(R, F.Apply(U),
					b.TermAs[ModuleOps[B, cochainTreeFamily]]("«cycle module»"), aug)))
	}),
})}

// GodementZeroAugmentationMap — a map of presheaves carries the augmented unit
// of a section to the augmented unit of its image.
var GodementZeroAugmentationMap = godementZeroAugmentationMapThm{family.Add(registry.ProofEntry{
	Name: "GodementZeroAugmentationMap",
	Key:  "prop_e99ce43b6d732fb",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A,M). " +
			"∀J:(A→set(set(M))). " +
			"∀X:set(I). " +
			"∀P:(I→A→set(Z)). " +
			"∀a:(I→M→Z→Z). " +
			"∀F:(A→module_ops(B,D)). " +
			"∀res:(M→D→D). " +
			"∀K:(A→module_ops(B,E)). " +
			"∀r:(M→E→E). " +
			"∀φ:(A→D→E). " +
			"∀U:A. " +
			"∀s:D.",
		Hypotheses: []string{
			"coverage(C,J)",
			"«sitePoints»",
			"module_site_presheaf(R,C,F,res)",
			"module_site_presheaf(R,C,K,r)",
			"site_sheaf_map(R,C,F,res,K,r,φ)",
			"U∈C.objects",
			"s∈F(U).carrier",
		},
		Conclusion: "«map»(«augmentation»(s))=«paddedImageUnit»",
		Abbrev: Abbrev{
			{Name: "zeroTrees", Text: "godement_trees(C,X,P,F,0,U)"},
			{Name: "unit", Text: "godement_unit(R,C,X,P,a,F,res,U)"},
			{Name: "unitTree", Text: "λs:D. λc:prod(num,num→prod(I,Z)). (U,snd(snd(c,0)),s)"},
			{Name: "termZero", Text: "godement_module(R,C,X,P,a,F,res,0,U)"},
			{Name: "termLevel", Text: "λk:num. godement_module(R,C,X,P,a,F,res,k,U)"},
			{Name: "termComplex", Text: "godement_complex(R,C,X,P,a,F,res,U)"},
			{Name: "insert", Text: "λγ:set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D)))). λm:num. " +
				"    COND(m=0,γ,«termLevel»(m).zero)"},
			{Name: "augmentation", Text: "λs:D. «insert»(«unit»(s))"},
			{Name: "map", Text: "godement_complex_map(R,C,X,P,a,K,r,U,φ)"},
			{Name: "imageLevel", Text: "λm:num. godement_module(R,C,X,P,a,K,r,m,U)"},
			{Name: "imageComplex", Text: "godement_complex(R,C,X,P,a,K,r,U)"},
			{Name: "imageUnit", Text: "godement_unit(R,C,X,P,a,K,r,U,φ(U,s))"},
			{Name: "paddedImageUnit", Text: "λm:num. COND(m=0,«imageUnit»,«imageLevel»(m).zero)"},
			{Name: "pushTree", Text: "λτ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"λc:prod(num,num→prod(I,Z)). " +
				"    (fst(τ(c)),fst(snd(τ(c))),φ(fst(τ(c)),snd(snd(τ(c)))))"},
			{Name: "imageUnitTree", Text: "λc:prod(num,num→prod(I,Z)). (U,snd(snd(c,0)),φ(U,s))"},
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
		K *Arrow[A, ModuleOps[B, E]],
		r *Arrow2[M, E, E],
		φ *Arrow2[A, D, E],
		U *Expr[A],
		s *Expr[D],
		given Fact,
	) {
		zero := b.Ctx().Nat(0)
		unit := b.TermAs[treeClass]("«unit»(s)")
		unitTree := b.TermAs[germTree]("«unitTree»(s)")
		input := b.TermAs[cochainTreeFamily]("«augmentation»(s)")
		output := b.TermAs[targetCochainTreeFamily]("«map»(«augmentation»(s))")
		Q := b.TermAs[chain_complex.ComplexOps[B, cochainTreeFamily]]("«termComplex»")
		T := b.TermAs[chain_complex.ComplexOps[B, targetCochainTreeFamily]]("«imageComplex»")
		coefficientMap := b.TermAs[Fun2[Nat, cochainTreeFamily, targetCochainTreeFamily]]("λm:num. «map»")
		h := b.Conjuncts(
			given,
			"the coverage",
			"each index is a point",
			"the source presheaf",
			"the target presheaf",
			"the coefficient map",
			"the base object",
			"the source section")
		cochain := b.Have(
			"the coefficient map is a map of Godement section complexes",
			"cochain_map(R,«termComplex»,«imageComplex»,λm:num. «map»)",
			By(
				h[0],
				h[1],
				h[2],
				h[3],
				h[4],
				h[5],
				godement_coefficients.GodementCoefficientMap.At(R, C, J, X, P, a, F, res, K, r, φ, U)))
		hom := b.Have(
			"the coefficient map is linear in degree zero",
			"module_homomorphism(R,complex_module(«termComplex»,0),complex_module(«imageComplex»,0),«map»)",
			By(cochain, cochain_complex.CochainMapHom.At(R, Q, T, coefficientMap, zero)))
		source := b.Have(
			"the unit belongs to the degree-zero class carrier",
			"«unit»(s)∈«termZero».carrier",
			By(given, godement_terms.GodementUnitValues.At(R, C, J, X, P, a, F, res, U, s)))
		in := b.Have(
			"the padded unit is supported at degree zero",
			"«augmentation»(s)∈complex_module(«termComplex»,0).carrier",
			By(source, godement_complex.GodementCochainCoordinates.At(R, C, X, P, a, F, res, U, zero, input)))
		image := b.Have(
			"the image cochain has degree-zero support",
			"«map»(«augmentation»(s),0)∈«imageLevel»(0).carrier ∧ "+
				"(∀m:num. m≠0 ⇒ «map»(«augmentation»(s),m)=«imageLevel»(m).zero)",
			By(
				in,
				module_homomorphism.HomIn.Read(hom).AsFact().At(input),
				godement_complex.GodementCochainCoordinates.At(R, C, X, P, a, K, r, U, zero, output)))
		targetPresheaf := b.Have(
			"the degree-zero image level is a module presheaf",
			"module_site_presheaf(R,C,godement_module(R,C,X,P,a,K,r,0),godement_restriction(R,C,X,P,a,K,r,0))",
			By(
				given,
				At(godement_terms.GodementLevels, R, C, J, X, P, a, K, r),
				site.ModuleSiteSheafDef.At(R, C, J,
					b.TermAs[Fun[A, ModuleOps[B, targetTreeClass]]]("godement_module(R,C,X,P,a,K,r,0)"),
					b.TermAs[Fun2[M, targetTreeClass, targetTreeClass]]("godement_restriction(R,C,X,P,a,K,r,0)"))))
		targetOn := b.Have(
			"degree zero of the image over U is a module",
			"module_on(R,«imageLevel»(0))",
			By(
				given,
				targetPresheaf,
				site.ModuleSitePresheafDef.At(R, C,
					b.TermAs[Fun[A, ModuleOps[B, targetTreeClass]]]("godement_module(R,C,X,P,a,K,r,0)"),
					b.TermAs[Fun2[M, targetTreeClass, targetTreeClass]]("godement_restriction(R,C,X,P,a,K,r,0)"))))
		valid := b.Have(
			"the canonical unit tree is valid",
			"«unitTree»(s)∈«zeroTrees»",
			By(given, godement_terms.GodementUnitTree.At(C, X, P, F, U, s)))
		rep := b.Have(
			"the canonical unit tree belongs to the unit class",
			"«unitTree»(s)∈«unit»(s)",
			By(
				given,
				valid,
				godement_terms.GodementUnitDef.At(R, C, X, P, a, F, res, U, s),
				godement_trees.GodementTreeOwnClass.At(R, C, J, X, P, a, F, res, zero, U, unitTree)))
		read := b.Have(
			"the image cochain's active class is the class of the image tree",
			"«map»(«augmentation»(s),0)=godement_class(R,C,X,P,a,K,r,0,U,«pushTree»(«unitTree»(s)))",
			By(
				given,
				source,
				image,
				targetOn,
				rep,
				godement_coefficients.GodementCoefficientClass.At(
					R, C, X, P, a, F, res, K, r, φ, zero, U, unit, unitTree)))
		mappedTree := b.Have(
			"mapping the canonical tree gives the canonical target tree",
			"«pushTree»(«unitTree»(s))=«imageUnitTree»",
			Simp(Fwd(pairs.Fst), Fwd(pairs.Snd)),
			Basic())
		active := b.Have(
			"the active image class is the target unit",
			"«map»(«augmentation»(s),0)=«imageUnit»",
			By(
				read,
				mappedTree,
				godement_terms.GodementUnitDef.At(R, C, X, P, a, K, r, U, b.TermAs[E]("φ(U,s)"))))
		b.Show(
			"the image is the padded unit of the mapped section",
			Funext(),
			Derive(func(c *Argument) {
				c.FixAs[Nat]("m")
				c.Cases(c.Term("m=0"))
				c.When(
					"the active degree",
					func(d *Argument, inside Fact) {
						d.Show(
							"read the target unit",
							By(active, inside))
					})
				c.Otherwise(
					"outside degree zero",
					func(d *Argument, outside Fact) {
						d.Show(
							"read the target zero",
							By(outside, image))
					})
			}))
	}),
})}

// GodementZeroClassKernel — for a conservative family of points, a class of
// degree 0 is killed by the differential exactly when it is the unit of a
// section.
var GodementZeroClassKernel = godementZeroClassKernelThm{family.Add(registry.ProofEntry{
	Name: "GodementZeroClassKernel",
	Key:  "prop_a86a98cab7c37085",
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
			"∀γ:set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D)))).",
		Hypotheses: []string{
			"coverage(C,J)",
			"conservative_points(C,J,X,P,a)",
			"module_site_sheaf(R,C,J,F,res)",
			"U∈C.objects",
			"γ∈«termZero».carrier",
		},
		Conclusion: "«diff»=«zeroDiff» ⇔ ∃s:D. s∈F(U).carrier ∧ «unit»(s)=γ",
		Abbrev: Abbrev{
			{Name: "zeroTrees", Text: "godement_trees(C,X,P,F,0,U)"},
			{Name: "unit", Text: "godement_unit(R,C,X,P,a,F,res,U)"},
			{Name: "unitTree", Text: "λs:D. λc:prod(num,num→prod(I,Z)). (U,snd(snd(c,0)),s)"},
			{Name: "termZero", Text: "godement_module(R,C,X,P,a,F,res,0,U)"},
			{Name: "units", Text: "godement_unit(R,C,X,P,a,F,res)"},
			{Name: "zeroTerms", Text: "godement_module(R,C,X,P,a,F,res,0)"},
			{Name: "zeroRestriction", Text: "godement_restriction(R,C,X,P,a,F,res,0)"},
			{Name: "zeroGerm", Text: "λi:I. " +
				"    site_germ(C,P(i),a(i),λW:A. «zeroTerms»(W).carrier,«zeroRestriction»)"},
			{Name: "rootObject", Text: "λq:prod(I,Z). fst(τ(«singlePath»(q)))"},
			{Name: "rootLift", Text: "λq:prod(I,Z). fst(snd(τ(«singlePath»(q))))"},
			{Name: "rootSection", Text: "λq:prod(I,Z). snd(snd(τ(«singlePath»(q))))"},
			{Name: "unitGerm", Text: "λq:prod(I,Z). " +
				"    «zeroGerm»(fst(q),«rootObject»(q),«rootLift»(q),«units»(«rootObject»(q),«rootSection»(q)))"},
			{Name: "classGerm", Text: "λq:prod(I,Z). «zeroGerm»(fst(q),U,snd(q),γ)"},
			{Name: "diff", Text: "godement_differential(R,C,X,P,a,F,res,0,U,γ)"},
			{Name: "zeroDiff", Text: "godement_module(R,C,X,P,a,F,res,1,U).zero"},
			{Name: "zeroTreeClass", Text: "godement_class(R,C,X,P,a,F,res,0,U)"},
			{Name: "canonicalGerm", Text: "λs:D. λq:prod(I,Z). " +
				"    «zeroGerm»(fst(q),fst(«unitTree»(s,«singlePath»(q))),fst( " +
				"            snd(«unitTree»(s,«singlePath»(q)))), " +
				"        «units»(fst(«unitTree»(s,«singlePath»(q))),snd(snd(«unitTree»(s,«singlePath»(q))))))"},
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
		γ *Expr[treeClass],
		given Fact,
	) {
		hyps := b.Conjuncts(
			given,
			"the coverage",
			"the conservative points",
			"the coefficient sheaf",
			"the object",
			"the class")
		eachPoint := site_points.ConservativePointsArePoints.Read(hyps[1]).AsFact()
		zero := b.Ctx().Nat(0)
		presheaf := b.Have(
			"the coefficient sheaf is a module presheaf",
			"module_site_presheaf(R,C,F,res)",
			By(given, site.ModuleSiteSheafDef.At(R, C, J, F, res)))
		b.Iff()
		b.Forward(
			"a closed class is the unit of a section",
			func(c *Argument, killed Fact) {
				tau, rep := c.ObtainAs[germTree](
					"choose a representative of the class",
					"∃τ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). τ∈«zeroTrees» ∧ «zeroTreeClass»(τ)=γ",
					By(given, godement_trees.GodementClassCarrier.At(R, C, X, P, a, F, res, zero, U, γ)))
				own := c.Have(
					"the representative belongs to its class",
					"τ∈γ",
					By(
						Normalized,
						given,
						eachPoint,
						presheaf,
						rep,
						godement_trees.GodementTreeOwnClass.At(R, C, J, X, P, a, F, res, zero, U, tau)))
				germs := c.Have(
					"each class germ agrees with the germ of the unit of its leaf",
					"∀q:prod(I,Z). q∈godement_lifts(X,P,U) ⇒ «classGerm»(q)=«unitGerm»(q)",
					By(
						given,
						eachPoint,
						killed,
						presheaf,
						rep,
						own,
						godementZeroCofaceGermEquality.At(R, C, J, X, P, a, F, res, U, γ, tau)))
				c.Show(
					"descend the local preimages along the unit",
					By(given, rep, germs, godementZeroGermDescent.At(R, C, J, X, P, a, F, res, U, γ, tau)))
			})
		b.Backward(
			"a canonical unit representative has equal coface germs",
			func(c *Argument, in Fact) {
				s, section := c.UnpackAs[D](in, "s")
				tau := c.TermAs[germTree]("«unitTree»(s)")
				valid := c.Have(
					"the canonical representative is a valid zero tree",
					"«unitTree»(s)∈«zeroTrees»",
					By(given, section, godement_terms.GodementUnitTree.At(C, X, P, F, U, s)))
				class := c.Have(
					"the canonical representative gives the original class",
					"«zeroTreeClass»(«unitTree»(s))=γ",
					By(section, godement_terms.GodementUnitDef.At(R, C, X, P, a, F, res, U, s)))
				own := c.Have(
					"the canonical tree belongs to its class",
					"«unitTree»(s)∈γ",
					By(
						class,
						valid,
						given,
						eachPoint,
						presheaf,
						godement_trees.GodementTreeOwnClass.At(R, C, J, X, P, a, F, res, zero, U, tau)))
				germs := c.Have(
					"each local unit germ is the germ of the original class",
					"∀q:prod(I,Z). q∈godement_lifts(X,P,U) ⇒ «classGerm»(q)=«canonicalGerm»(s,q)",
					Derive(func(d *Argument) {
						d.FixAs[pointLift]("q")
						d.Assume()
						d.Show(
							"the leaf is the original section at the specified lift",
							Simp(Fwd(pairs.Fst), Fwd(pairs.Snd), Fwd(carrier.SingleEntry)),
							By(section))
					}))
				c.Show(
					"the equal germ families have zero difference",
					By(
						given,
						eachPoint,
						presheaf,
						class,
						valid,
						own,
						germs,
						godementZeroCofaceGermEquality.At(R, C, J, X, P, a, F, res, U, γ, tau)))
			})
	}),
})}

// godementZeroCofaceGermEquality — the differential kills a class of degree 0
// exactly when, at every lift, the germ of the class is the germ of the unit
// of its leaf section.
var godementZeroCofaceGermEquality = godementZeroCofaceGermEqualityThm{family.Add(registry.ProofEntry{
	Name: "godementZeroCofaceGermEquality",
	Key:  "prop_d9fec649cb7fa713",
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
			"∀γ:set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D)))). " +
			"∀τ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))).",
		Hypotheses: []string{
			"coverage(C,J)",
			"«sitePoints»",
			"module_site_presheaf(R,C,F,res)",
			"U∈C.objects",
			"γ∈«termLevel»(0).carrier",
			"τ∈γ",
			"τ∈godement_trees(C,X,P,F,0,U)",
			"γ=«classZero»",
		},
		Conclusion: "«differentialZero»=«termOne».zero ⇔ " +
			"(∀q:prod(I,Z). q∈godement_lifts(X,P,U) ⇒ «classGerm»(q)=«unitGerm»(q))",
		Abbrev: Abbrev{
			{Name: "lowerModule", Text: "godement_module(R,C,X,P,a,F,res,0)"},
			{Name: "lowerClass", Text: "godement_class(R,C,X,P,a,F,res,0)"},
			{Name: "flattenAtZero", Text: "λt:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"λc:prod(num,num→prod(I,Z)). " +
				"    (fst(t(c)),fst(snd(t(c))),«lowerClass»(fst(t(c)),«subtree»(t,snd(c,0))))"},
			{Name: "lowerRes", Text: "godement_restriction(R,C,X,P,a,F,res,0)"},
			{Name: "lowerStalk", Text: "λq:prod(I,Z). " +
				"    site_stalk(C,P(fst(q)),a(fst(q)),«lowerModule»,«lowerRes»)"},
			{Name: "classLeafGerm", Text: "λr:(prod(num,num→prod(I,Z))→prod(A,prod(Z,set( " +
				"                    (prod(num,num→prod(I,Z))→prod(A,prod(Z,D))))))). " +
				"λq:prod(I,Z). " +
				"    site_germ( " +
				"        C,P(fst(q)),a(fst(q)),λW:A. «lowerModule»(W).carrier,«lowerRes»,fst(r(«singlePath»(q))),fst(snd(r(«singlePath»(q)))),snd(snd(r(«singlePath»(q)))))"},
			{Name: "classLeafFamily", Text: "λV:A. " +
				"λr:(prod(num,num→prod(I,Z))→prod(A,prod(Z,set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D))))))). " +
				"λq:prod(I,Z). " +
				"    COND(q∈godement_lifts(X,P,V),«classLeafGerm»(r,q),«lowerStalk»(q).zero)"},
			{Name: "subtreeGerms", Text: "λV:A. λt:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"    «classLeafFamily»(V,«flattenAtZero»(t))"},
			{Name: "termLevel", Text: "λk:num. godement_module(R,C,X,P,a,F,res,k,U)"},
			{Name: "termOne", Text: "«termLevel»(1)"},
			{Name: "differentialZero", Text: "godement_differential(R,C,X,P,a,F,res,0,U,γ)"},
			{Name: "rootObject", Text: "λq:prod(I,Z). fst(τ(«singlePath»(q)))"},
			{Name: "rootLift", Text: "λq:prod(I,Z). fst(snd(τ(«singlePath»(q))))"},
			{Name: "rootSection", Text: "λq:prod(I,Z). snd(snd(τ(«singlePath»(q))))"},
			{Name: "lowerGerm", Text: "λq:prod(I,Z). " +
				"    site_germ( " +
				"        C,P(fst(q)),a(fst(q)),λW:A. «lowerModule»(W).carrier,«lowerRes»,U,snd(q),«lowerClass»(U,τ))"},
			{Name: "classZero", Text: "godement_class(R,C,X,P,a,F,res,0,U,τ)"},
			{Name: "classGerm", Text: "λq:prod(I,Z). " +
				"    site_germ(C,P(fst(q)),a(fst(q)),λW:A. «lowerModule»(W).carrier,«lowerRes»,U,snd(q),γ)"},
			{Name: "unitGerm", Text: "λq:prod(I,Z). " +
				"    site_germ(C,P(fst(q)),a(fst(q)),λW:A. «lowerModule»(W).carrier,«lowerRes», " +
				"        «rootObject»(q),«rootLift»(q),godement_unit( " +
				"            R,C,X,P,a,F,res,«rootObject»(q),«rootSection»(q)))"},
			{Name: "classGermFamily", Text: "λq:prod(I,Z). " +
				"    COND(q∈godement_lifts(X,P,U),«classGerm»(q),«lowerStalk»(q).zero)"},
			{Name: "unitGermFamily", Text: "λq:prod(I,Z). " +
				"    COND(q∈godement_lifts(X,P,U),«unitGerm»(q),«lowerStalk»(q).zero)"},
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
		γ *Expr[treeClass],
		τ *Expr[germTree],
		given Fact,
	) {
		zero, one := b.Ctx().Nat(0), b.Ctx().Nat(1)
		succ := b.Have(
			"the successor of zero is one and is in range",
			"0+1=1 ∧ 1≤0+1",
			ByArith())
		valid := b.Have(
			"the second coface is a valid degree-one tree",
			"godement_coface(U,1,τ)∈godement_trees(C,X,P,F,1,U)",
			By(given, succ, godement_trees.GodementCofaceTrees.At(C, X, P, F, U, zero, one, τ)))
		class := b.Have(
			"the class of the chosen tree is the given class",
			"«lowerClass»(U,τ)=γ",
			By(given))
		first := b.Have(
			"the first coface gives the germs of the original representative class",
			"«subtreeGerms»(U,godement_coface(U,0,τ))=( "+
				"    λq:prod(I,Z). COND(q∈godement_lifts(X,P,U),«lowerGerm»(q),«lowerStalk»(q).zero))",
			By(given, godement_complex.GodementFirstCofaceGerms.At(R, C, X, P, a, F, res, zero, U, τ)))
		readFirst := b.Have(
			"the first coface reads the germs of the given class",
			"«subtreeGerms»(U,godement_coface(U,0,τ))=«classGermFamily»",
			By(first, class))
		readSecond := b.Have(
			"the second coface reads the germs of the local units",
			"«subtreeGerms»(U,godement_coface(U,1,τ))=«unitGermFamily»",
			By(
				given,
				valid,
				godement_complex.GodementSecondZeroCofaceGerms.At(R, C, J, X, P, a, F, res, zero, U, τ)))
		kernel := b.Have(
			"zero differential is equality of the two germ families",
			"«differentialZero»=«termOne».zero ⇔ «classGermFamily»=«unitGermFamily»",
			By(given, readFirst, readSecond, godementZeroCofaceKernel.At(R, C, J, X, P, a, F, res, U, γ, τ)))
		b.Iff()
		b.Forward(
			"read equal families at each active lift",
			func(c *Argument, killed Fact) {
				eq := c.Have(
					"the coface families agree",
					"«classGermFamily»=«unitGermFamily»",
					By(killed, kernel))
				c.FixAs[pointLift]("q")
				active := c.Assume()
				at := c.Have(
					"both families evaluate equally at q",
					"«classGermFamily»(q)=«unitGermFamily»(q)",
					eq.CongrArg(c.Term(
						"λs:(prod(I,Z)→set(prod(A,prod(Z,set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D)))))))). s(q)")),
					Basic())
				c.Show(
					"at an active lift the families read their germs",
					By(active, at))
			})
		b.Backward(
			"the active germs determine the normalized families",
			func(c *Argument, at Fact) {
				eq := c.Have(
					"the coface families agree",
					"«classGermFamily»=«unitGermFamily»",
					Funext(),
					Derive(func(d *Argument) {
						q := d.FixAs[pointLift]("q")
						d.Cases(d.Term("q∈godement_lifts(X,P,U)"))
						d.When(
							"an active lift",
							func(e *Argument, inside Fact) {
								e.Show(
									"the two germs agree",
									By(inside, at.At(q)))
							})
						d.Otherwise(
							"an inactive lift",
							func(e *Argument, outside Fact) {
								e.Show(
									"both families default to zero",
									By(outside))
							})
					}))
				c.Show(
					"the equal cofaces have zero difference",
					By(eq, kernel))
			})
	}),
})}

// godementZeroCofaceKernel — the differential kills a class of degree 0
// exactly when its two cofaces have the same families of subtree germs.
var godementZeroCofaceKernel = godementZeroCofaceKernelThm{family.Add(registry.ProofEntry{
	Name: "godementZeroCofaceKernel",
	Key:  "prop_241b299c828d7bc3",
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
			"∀γ:set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D)))). " +
			"∀τ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))).",
		Hypotheses: []string{
			"coverage(C,J)",
			"«sitePoints»",
			"module_site_presheaf(R,C,F,res)",
			"U∈C.objects",
			"γ∈«termLevel»(0).carrier",
			"τ∈γ",
			"τ∈godement_trees(C,X,P,F,0,U)",
		},
		Conclusion: "«differentialZero»=«termOne».zero ⇔ " +
			"«subtreeGerms»(U,godement_coface(U,0,τ))=«subtreeGerms»(U,godement_coface(U,1,τ))",
		Abbrev: Abbrev{
			{Name: "lowerModule", Text: "godement_module(R,C,X,P,a,F,res,0)"},
			{Name: "lowerClass", Text: "godement_class(R,C,X,P,a,F,res,0)"},
			{Name: "flattenAtZero", Text: "λt:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"λc:prod(num,num→prod(I,Z)). " +
				"    (fst(t(c)),fst(snd(t(c))),«lowerClass»(fst(t(c)),«subtree»(t,snd(c,0))))"},
			{Name: "lowerRes", Text: "godement_restriction(R,C,X,P,a,F,res,0)"},
			{Name: "lowerStalk", Text: "λq:prod(I,Z). " +
				"    site_stalk(C,P(fst(q)),a(fst(q)),«lowerModule»,«lowerRes»)"},
			{Name: "classLeafGerm", Text: "λr:(prod(num,num→prod(I,Z))→prod(A,prod(Z,set( " +
				"                    (prod(num,num→prod(I,Z))→prod(A,prod(Z,D))))))). " +
				"λq:prod(I,Z). " +
				"    site_germ( " +
				"        C,P(fst(q)),a(fst(q)),λW:A. «lowerModule»(W).carrier,«lowerRes»,fst(r(«singlePath»(q))),fst(snd(r(«singlePath»(q)))),snd(snd(r(«singlePath»(q)))))"},
			{Name: "classLeafFamily", Text: "λV:A. " +
				"λr:(prod(num,num→prod(I,Z))→prod(A,prod(Z,set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D))))))). " +
				"λq:prod(I,Z). " +
				"    COND(q∈godement_lifts(X,P,V),«classLeafGerm»(r,q),«lowerStalk»(q).zero)"},
			{Name: "subtreeGerms", Text: "λV:A. λt:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"    «classLeafFamily»(V,«flattenAtZero»(t))"},
			{Name: "subtreeGermModule", Text: "godement_sheaf(C,X,P,a,«lowerModule»,«lowerRes»)"},
			{Name: "readSubtrees", Text: "λV:A. " +
				"λγ:set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D)))). " +
				"λq:prod(I,Z). " +
				"    COND( " +
				"        q∈godement_lifts(X,P,V),⋃{«classLeafGerm»(«flattenAtZero»(t),q):set(prod(A,prod(Z,set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D))))))) | t:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))) | t∈γ},«lowerStalk»( " +
				"            q).zero)"},
			{Name: "levelAt", Text: "godement_module(R,C,X,P,a,F,res)"},
			{Name: "restrictAt", Text: "godement_restriction(R,C,X,P,a,F,res)"},
			{Name: "classAt", Text: "godement_class(R,C,X,P,a,F,res)"},
			{Name: "treesAt", Text: "godement_trees(C,X,P,F)"},
			{Name: "lawRestrict", Text: "λk:num. ∀f:M. ∀t:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"    f∈C.morphisms ∧ t∈«treesAt»(k,C.target(f)) ⇒ " +
				"    «restrictAt»(k,f,«classAt»(k,C.target(f),t))=«classAt»(k,C.source(f),godement_tree_pull( " +
				"            a,f,t))"},
			{Name: "lawCombine", Text: "λk:num. " +
				"∀V:A. " +
				"∀u v:B. " +
				"∀σ τ ρ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"    V∈C.objects ∧ " +
				"    u∈R.carrier ∧ " +
				"    v∈R.carrier ∧ " +
				"    σ∈«treesAt»(k,V) ∧ " +
				"    τ∈«treesAt»(k,V) ∧ " +
				"    ρ∈«treesAt»(k,V) ⇒ " +
				"    (godement_combination(C,X,P,a,F,res,k,V,u,σ,v,τ,ρ) ⇔ " +
				"        «classAt»(k,V,ρ)=«levelAt»(k,V).add(«levelAt»(k,V).smul(u,«classAt»(k,V,σ)),«levelAt»( " +
				"                k,V).smul(v,«classAt»(k,V,τ))))"},
			{Name: "levelLaw", Text: "λk:num. " +
				"    module_site_sheaf(R,C,J,«levelAt»(k),«restrictAt»(k)) ∧ «lawRestrict»(k) ∧ «lawCombine»(k)"},
			{Name: "termLevel", Text: "λk:num. godement_module(R,C,X,P,a,F,res,k,U)"},
			{Name: "termComplex", Text: "godement_complex(R,C,X,P,a,F,res,U)"},
			{Name: "termOne", Text: "«termLevel»(1)"},
			{Name: "cofaceClasses", Text: "λj:num. godement_class(R,C,X,P,a,F,res,1,U,godement_coface(U,j,τ))"},
			{Name: "differentialZero", Text: "godement_differential(R,C,X,P,a,F,res,0,U,γ)"},
			{Name: "successorRead", Text: "«readSubtrees»(U)"},
			{Name: "signed", Text: "λj:num. " +
				"    «termOne».smul(alternating_sign(R.one,R.neg,j),«cofaceClasses»(j))"},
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
		γ *Expr[treeClass],
		τ *Expr[germTree],
		given Fact,
	) {
		zero, one := b.Ctx().Nat(0), b.Ctx().Nat(1)
		onePlus := b.Have(
			"the successor of zero is one",
			"0+1=1",
			ByArith())
		next := b.TermAs[ModuleOps[B, treeClass]]("«termOne»")
		complex := b.Have(
			"the section complex is a cochain complex",
			"cochain_complex(R,«termComplex»)",
			By(given, godement_complex.GodementComplexes.At(R, C, J, X, P, a, F, res, U)))
		levels := b.Have(
			"each Godement degree is a module sheaf",
			"∀k:num. «levelLaw»(k)",
			By(given, At(godement_terms.GodementLevels, R, C, J, X, P, a, F, res)))
		termOne := b.TermAs[Fun[A, ModuleOps[B, treeClass]]]("godement_module(R,C,X,P,a,F,res,1)")
		restrictionOne := b.TermAs[Fun2[M, treeClass, treeClass]]("godement_restriction(R,C,X,P,a,F,res,1)")
		onNext := b.Have(
			"the term of degree one is a module",
			"module_on(R,«termLevel»(1))",
			By(
				given,
				levels.At(one),
				site.ModuleSiteSheafDef.At(R, C, J, termOne, restrictionOne),
				site.ModuleSitePresheafDef.At(R, C, termOne, restrictionOne)))
		inDiff := b.Have(
			"the class differential lies in the degree-one module",
			"«differentialZero»∈«termOne».carrier",
			By(
				given,
				complex,
				onePlus,
				godement_complex.GodementDifferentialClassIn.At(R, C, X, P, a, F, res, zero, U, γ)))
		cofaces := b.Have(
			"each coface represents a class in degree one",
			"∀j:num. j∈0 .. 1 ⇒ «cofaceClasses»(j)∈«termOne».carrier",
			Derive(func(c *Argument) {
				j := c.FixAs[Nat]("j")
				in := c.Assume()
				t := c.TermAs[germTree]("godement_coface(U,j,τ)")
				fits := c.Have(
					"the chosen coface is within the successor degree",
					"j≤0+1",
					BySets(in, onePlus))
				valid := c.Have(
					"the coface tree is valid at degree one",
					"godement_coface(U,j,τ)∈godement_trees(C,X,P,F,1,U)",
					By(given, fits, onePlus, godement_trees.GodementCofaceTrees.At(C, X, P, F, U, zero, j, τ)))
				rep := c.Have(
					"the coface class is represented by the coface tree",
					"∃k:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). "+
						"    k∈godement_trees(C,X,P,F,1,U) ∧ godement_class(R,C,X,P,a,F,res,1,U,k)=«cofaceClasses»(j)",
					Derive(func(d *Argument) {
						d.Take(t)
						d.Show(
							"use the valid tree",
							By(valid))
					}))
				c.Show(
					"the class of a valid tree lies in the term",
					By(
						rep,
						godement_trees.GodementClassCarrier.At(R, C, X, P, a, F, res, one, U,
							c.TermAs[treeClass]("«cofaceClasses»(j)"))))
			}))
		contained := b.Have(
			"inclusion between classes of the same term is equality",
			Statement{
				Binders: "∀s t:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))).",
				Hypotheses: []string{
					"s ∈ «termOne».carrier",
					"t ∈ «termOne».carrier",
					"s ⊆ t",
				},
				Conclusion: "s = t",
			},
			Derive(func(c *Argument) {
				s, t := c.FixAs[treeClass]("s"), c.FixAs[treeClass]("t")
				c.Show(
					"use the class containment law",
					By(
						onNext,
						c.Assume(),
						godement_trees.GodementClassInclusion.At(R, C, X, P, a, F, res, one, U, s, t)))
			}))
		sum := b.Have(
			"the class differential is the sum of its two signed faces",
			"«differentialZero»=module_sum(«termOne».add,«termOne».zero,0 .. 1,«signed»)",
			By(
				given,
				onePlus,
				onNext,
				inDiff,
				cofaces,
				contained,
				godement_complex.GodementDifferentialRepresentative.At(R, C, J, X, P, a, F, res, zero, U, γ, τ)))
		endpoints := b.Have(
			"zero and one satisfy the endpoint bounds",
			"0≤0 ∧ 0≤1 ∧ 1≤1",
			ByArith())
		inRange := b.Have(
			"zero and one belong to the two coface indices",
			"0∈0 .. 1 ∧ 1∈0 .. 1",
			BySets(endpoints))
		faceIn := b.Have(
			"both coface classes belong to degree one",
			"«cofaceClasses»(0)∈«termOne».carrier ∧ «cofaceClasses»(1)∈«termOne».carrier",
			By(inRange, cofaces.At(zero), cofaces.At(one)))
		faces := b.Have(
			"zero differential is equality of the two coface classes",
			"«differentialZero»=«termOne».zero ⇔ «cofaceClasses»(0)=«cofaceClasses»(1)",
			By(
				sum,
				onNext,
				faceIn,
				At(module.AlternatingPairSumZero, R, next, b.TermAs[Fun[Nat, treeClass]]("«cofaceClasses»"))))
		lower := b.Have(
			"the lower degree is a module sheaf",
			"module_site_sheaf(R,C,J,«lowerModule»,«lowerRes»)",
			By(levels.At(zero)))
		lowPresheaf := b.Have(
			"the lower degree is a module presheaf",
			"module_site_presheaf(R,C,«lowerModule»,«lowerRes»)",
			By(
				lower,
				site.ModuleSiteSheafDef.At(R, C, J, b.TermAs[Fun[A, ModuleOps[B, treeClass]]]("«lowerModule»"),
					b.TermAs[Fun2[M, treeClass, treeClass]]("«lowerRes»"))))
		readIso := b.Have(
			"the first degree class identifies with its subtree germ family",
			"module_isomorphism(R,«termOne»,«subtreeGermModule»(U),«successorRead»)",
			By(
				given,
				onePlus,
				levels.At(zero),
				lowPresheaf,
				godement_terms.GodementSuccessorIdentification.At(R, C, J, X, P, a, F, res, zero, U)))
		read := b.TermAs[Fun[treeClass, subtreeFamily]]("«successorRead»")
		mapped := b.Have(
			"the readout is injective on the first degree carrier",
			"injective_on(«termOne».carrier,«successorRead»)",
			By(
				readIso,
				module_homomorphism.ModuleIsomorphismDef.At(
					R, next, b.TermAs[ModuleOps[B, subtreeFamily]]("«subtreeGermModule»(U)"), read)))
		readFaces := b.Have(
			"read the subtree germ families in the two coface classes",
			"«successorRead»(«cofaceClasses»(0))=«subtreeGerms»(U,godement_coface(U,0,τ)) ∧ "+
				"«successorRead»(«cofaceClasses»(1))=«subtreeGerms»(U,godement_coface(U,1,τ))",
			By(
				given,
				onePlus,
				levels.At(zero),
				godementZeroSuccessorReadValues.At(R, C, J, X, P, a, F, res, U, τ)))
		b.Iff()
		b.Forward(
			"equal coface classes have equal readouts",
			func(c *Argument, vanishes Fact) {
				eq := c.Have(
					"the two coface classes agree",
					"«cofaceClasses»(0)=«cofaceClasses»(1)",
					By(vanishes, faces))
				values := c.Have(
					"their readouts are equal",
					"«successorRead»(«cofaceClasses»(0))=«successorRead»(«cofaceClasses»(1))",
					eq.CongrArg(read),
					Basic())
				c.Show(
					"the readouts are the two subtree germ families",
					By(values, readFaces))
			})
		b.Backward(
			"equal readouts identify the coface classes",
			func(c *Argument, values Fact) {
				eq := c.Have(
					"the two coface classes are equal",
					"«cofaceClasses»(0)=«cofaceClasses»(1)",
					By(
						values,
						faceIn,
						readFaces,
						c.Unfolded(mapped, functions.InjectiveOnDef).At(
							c.TermAs[treeClass]("«cofaceClasses»(0)"), c.TermAs[treeClass]("«cofaceClasses»(1)"))))
				c.Show(
					"their class difference vanishes",
					By(eq, faces))
			})
	}),
})}

// godementZeroGermDescent — for a conservative family of points, a class of
// degree 0 whose germs are those of the units of its leaf sections is the unit
// of a section, glued from the leaves.
var godementZeroGermDescent = godementZeroGermDescentThm{family.Add(registry.ProofEntry{
	Name: "godementZeroGermDescent",
	Key:  "prop_359ad5bd9cb9b89f",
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
			"∀γ:set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D)))). " +
			"∀τ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))).",
		Hypotheses: []string{
			"coverage(C,J)",
			"conservative_points(C,J,X,P,a)",
			"module_site_sheaf(R,C,J,F,res)",
			"U∈C.objects",
			"γ∈«termZero».carrier",
			"τ∈«zeroTrees»",
			"∀q:prod(I,Z). q∈godement_lifts(X,P,U) ⇒ «classGerm»(q)=«unitGerm»(q)",
		},
		Conclusion: "∃s:D. s∈F(U).carrier ∧ «units»(U,s)=γ",
		Abbrev: Abbrev{
			{Name: "zeroTrees", Text: "godement_trees(C,X,P,F,0,U)"},
			{Name: "termZero", Text: "godement_module(R,C,X,P,a,F,res,0,U)"},
			{Name: "units", Text: "godement_unit(R,C,X,P,a,F,res)"},
			{Name: "zeroTerms", Text: "godement_module(R,C,X,P,a,F,res,0)"},
			{Name: "zeroRestriction", Text: "godement_restriction(R,C,X,P,a,F,res,0)"},
			{Name: "zeroGerm", Text: "λi:I. " +
				"    site_germ(C,P(i),a(i),λW:A. «zeroTerms»(W).carrier,«zeroRestriction»)"},
			{Name: "zeroStalkMap", Text: "λi:I. " +
				"    site_stalk_map(C,P(i),a(i),λW:A. «zeroTerms»(W).carrier,«zeroRestriction»,«units»)"},
			{Name: "rootObject", Text: "λq:prod(I,Z). fst(τ(«singlePath»(q)))"},
			{Name: "rootLift", Text: "λq:prod(I,Z). fst(snd(τ(«singlePath»(q))))"},
			{Name: "rootSection", Text: "λq:prod(I,Z). snd(snd(τ(«singlePath»(q))))"},
			{Name: "unitGerm", Text: "λq:prod(I,Z). " +
				"    «zeroGerm»(fst(q),«rootObject»(q),«rootLift»(q),«units»(«rootObject»(q),«rootSection»(q)))"},
			{Name: "classGerm", Text: "λq:prod(I,Z). «zeroGerm»(fst(q),U,snd(q),γ)"},
			{Name: "originalGerm", Text: "λi:I. site_germ(C,P(i),a(i),λW:A. F(W).carrier,res)"},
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
		γ *Expr[treeClass],
		τ *Expr[germTree],
		given Fact,
	) {
		h := b.Conjuncts(
			given,
			"the coverage",
			"the conservative points",
			"the sheaf",
			"the object",
			"the degree-zero class",
			"the representative tree",
			"the two cofaces give equal germs")
		eachPoint := site_points.ConservativePointsArePoints.Read(h[1]).AsFact()
		G := b.TermAs[Fun[A, ModuleOps[B, treeClass]]]("«zeroTerms»")
		restrictions := b.TermAs[Fun2[M, treeClass, treeClass]]("«zeroRestriction»")
		unit := b.TermAs[Fun2[A, D, treeClass]]("«units»")
		source := b.Have(
			"the source is a module presheaf",
			"module_site_presheaf(R,C,F,res)",
			By(h[2], site.ModuleSiteSheafDef.At(R, C, J, F, res)))
		target := b.Have(
			"the degree-zero term is a module sheaf",
			"module_site_sheaf(R,C,J,«zeroTerms»,«zeroRestriction»)",
			By(
				h[0],
				eachPoint,
				source,
				godement_terms.GodementLevelsSheaves.At(R, C, J, X, P, a, F, res, b.TermAs[Nat]("0"))))
		presheaf := b.Have(
			"the degree-zero term is a module presheaf",
			"module_site_presheaf(R,C,«zeroTerms»,«zeroRestriction»)",
			By(target, site.ModuleSiteSheafDef.At(R, C, J, G, restrictions)))
		morphism := b.Have(
			"the unit is a sheaf map",
			"site_sheaf_map(R,C,F,res,«zeroTerms»,«zeroRestriction»,«units»)",
			By(h[0], eachPoint, source, godement_terms.GodementUnitSheafMap.At(R, C, J, X, P, a, F, res)))
		lifts := b.Have(
			"each germ of the class lifts to the stalk of the original sheaf",
			Statement{
				Binders: "∀i:I. ∀x:Z.",
				Hypotheses: []string{
					"i ∈ X",
					"x ∈ P(i, U)",
				},
				Conclusion: "∃σ:set(prod(A, prod(Z, D))). " +
					"    σ ∈ site_stalk(C, P(i), a(i), F, res).carrier ∧ «zeroStalkMap»(i, σ) = «zeroGerm»(i, U, x, γ)",
			},
			Derive(func(c *Argument) {
				i, x := c.FixAs[I]("i"), c.FixAs[Z]("x")
				in := c.Assume()
				q := c.TermAs[pointLift]("(i,x)")
				point := c.Have(
					"the index defines a site point",
					"site_point(C,J,P(i),a(i))",
					By(h[1], in, site_points.ConservativePointsArePoints.At(C, J, X, P, a, i)))
				active := c.Have(
					"the lift gives a coordinate of U",
					"(i,x)∈godement_lifts(X,P,U)",
					BySets(in, godement_trees.GodementLiftsDef.At(X, P, U), pairs.Fst.At(i, x), pairs.Snd.At(i, x)))
				V := c.TermAs[A]("«rootObject»((i,x))")
				y := c.TermAs[Z]("«rootLift»((i,x))")
				s := c.TermAs[D]("«rootSection»((i,x))")
				pi, ai := c.TermAs[Fun[A, Set[Z]]]("P(i)"), c.TermAs[Fun2[M, Z, Z]]("a(i)")
				leaf := c.Have(
					"the leaf is a pointed object with a section",
					"«rootObject»((i,x))∈C.objects ∧ "+
						"«rootLift»((i,x))∈P(i,«rootObject»((i,x))) ∧ "+
						"«rootSection»((i,x))∈F(«rootObject»((i,x))).carrier",
					By(h[5], active, godement_trees.GodementDegreeZeroTrees.At(C, X, P, F, U, τ), pairs.Fst.At(i, x)))
				σ := c.TermAs[Set[Prod[A, Prod[Z, D]]]](
					"«originalGerm»(i,«rootObject»((i,x)),«rootLift»((i,x)),«rootSection»((i,x)))")
				σIn := c.Have(
					"the representative section gives a stalk element",
					"«originalGerm»(i,«rootObject»((i,x)),«rootLift»((i,x)),«rootSection»((i,x)))∈site_stalk( "+
						"    C,P(i),a(i),F,res).carrier",
					By(leaf, site_points.InSiteStalk.At(C, pi, ai, F, res, σ)))
				values := c.Have(
					"the induced map reads the units of representative sections",
					Statement{
						Binders: "∀W:A. ∀z:Z. ∀t:D.",
						Hypotheses: []string{
							"W ∈ C.objects",
							"z ∈ P(i, W)",
							"t ∈ F(W).carrier",
						},
						Conclusion: "«zeroStalkMap»(i, «originalGerm»(i, W, z, t)) = «zeroGerm»(i, W, z, «units»(W, t))",
					},
					By(
						source,
						presheaf,
						morphism,
						site_points.SitePointFiltering.Read(point),
						At(site_points.StalkMapLinear, R, C, pi, ai, F, res, G, restrictions, unit)))
				stalkValue := c.Have(
					"the original germ maps to the germ of the unit of its representative",
					"«zeroStalkMap»(i,«originalGerm»(i,«rootObject»((i,x)),«rootLift»((i,x)),«rootSection»((i,x))))=«zeroGerm»( "+
						"    i,«rootObject»((i,x)),«rootLift»((i,x)),«units»(«rootObject»((i,x)),«rootSection»((i,x))))",
					By(leaf, values.At(V, y, s)))
				c.Take(σ)
				c.Show(
					"the germ of the unit is the germ of the original class at this lift",
					By(σIn, stalkValue, active, h[6].At(q), pairs.Fst.At(i, x), pairs.Snd.At(i, x)))
			}))
		b.Show(
			"stalkwise lifting and injectivity give a unique glued unit representative",
			By(given, lifts, godementUnitGluing.At(R, C, J, X, P, a, F, res, U, γ)))
	}),
})}

// godementZeroSuccessorReadValues — reading the subtree germs of the classes
// of the two cofaces of a tree of degree 0 gives the families of subtree germs
// of the cofaces.
var godementZeroSuccessorReadValues = godementZeroSuccessorReadValuesThm{family.Add(registry.ProofEntry{
	Name: "godementZeroSuccessorReadValues",
	Key:  "prop_b5ce43734da3740f",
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
			"∀τ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))).",
		Hypotheses: []string{
			"coverage(C,J)",
			"«sitePoints»",
			"module_site_presheaf(R,C,F,res)",
			"U∈C.objects",
			"τ∈godement_trees(C,X,P,F,0,U)",
		},
		Conclusion: "«successorRead»(«cofaceClasses»(0))=«subtreeGerms»(U,godement_coface(U,0,τ)) ∧ " +
			"«successorRead»(«cofaceClasses»(1))=«subtreeGerms»(U,godement_coface(U,1,τ))",
		Abbrev: Abbrev{
			{Name: "lowerModule", Text: "godement_module(R,C,X,P,a,F,res,0)"},
			{Name: "lowerClass", Text: "godement_class(R,C,X,P,a,F,res,0)"},
			{Name: "flattenAtZero", Text: "λt:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"λc:prod(num,num→prod(I,Z)). " +
				"    (fst(t(c)),fst(snd(t(c))),«lowerClass»(fst(t(c)),«subtree»(t,snd(c,0))))"},
			{Name: "lowerRes", Text: "godement_restriction(R,C,X,P,a,F,res,0)"},
			{Name: "lowerStalk", Text: "λq:prod(I,Z). " +
				"    site_stalk(C,P(fst(q)),a(fst(q)),«lowerModule»,«lowerRes»)"},
			{Name: "classLeafGerm", Text: "λr:(prod(num,num→prod(I,Z))→prod(A,prod(Z,set( " +
				"                    (prod(num,num→prod(I,Z))→prod(A,prod(Z,D))))))). " +
				"λq:prod(I,Z). " +
				"    site_germ( " +
				"        C,P(fst(q)),a(fst(q)),λW:A. «lowerModule»(W).carrier,«lowerRes»,fst(r(«singlePath»(q))),fst(snd(r(«singlePath»(q)))),snd(snd(r(«singlePath»(q)))))"},
			{Name: "classLeafFamily", Text: "λV:A. " +
				"λr:(prod(num,num→prod(I,Z))→prod(A,prod(Z,set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D))))))). " +
				"λq:prod(I,Z). " +
				"    COND(q∈godement_lifts(X,P,V),«classLeafGerm»(r,q),«lowerStalk»(q).zero)"},
			{Name: "subtreeGerms", Text: "λV:A. λt:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"    «classLeafFamily»(V,«flattenAtZero»(t))"},
			{Name: "readSubtrees", Text: "λV:A. " +
				"λγ:set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D)))). " +
				"λq:prod(I,Z). " +
				"    COND( " +
				"        q∈godement_lifts(X,P,V),⋃{«classLeafGerm»(«flattenAtZero»(t),q):set(prod(A,prod(Z,set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D))))))) | t:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))) | t∈γ},«lowerStalk»( " +
				"            q).zero)"},
			{Name: "levelAt", Text: "godement_module(R,C,X,P,a,F,res)"},
			{Name: "restrictAt", Text: "godement_restriction(R,C,X,P,a,F,res)"},
			{Name: "classAt", Text: "godement_class(R,C,X,P,a,F,res)"},
			{Name: "treesAt", Text: "godement_trees(C,X,P,F)"},
			{Name: "lawRestrict", Text: "λk:num. ∀f:M. ∀t:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"    f∈C.morphisms ∧ t∈«treesAt»(k,C.target(f)) ⇒ " +
				"    «restrictAt»(k,f,«classAt»(k,C.target(f),t))=«classAt»(k,C.source(f),godement_tree_pull( " +
				"            a,f,t))"},
			{Name: "lawCombine", Text: "λk:num. " +
				"∀V:A. " +
				"∀u v:B. " +
				"∀σ τ ρ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"    V∈C.objects ∧ " +
				"    u∈R.carrier ∧ " +
				"    v∈R.carrier ∧ " +
				"    σ∈«treesAt»(k,V) ∧ " +
				"    τ∈«treesAt»(k,V) ∧ " +
				"    ρ∈«treesAt»(k,V) ⇒ " +
				"    (godement_combination(C,X,P,a,F,res,k,V,u,σ,v,τ,ρ) ⇔ " +
				"        «classAt»(k,V,ρ)=«levelAt»(k,V).add(«levelAt»(k,V).smul(u,«classAt»(k,V,σ)),«levelAt»( " +
				"                k,V).smul(v,«classAt»(k,V,τ))))"},
			{Name: "cofaceClasses", Text: "λj:num. godement_class(R,C,X,P,a,F,res,1,U,godement_coface(U,j,τ))"},
			{Name: "successorRead", Text: "«readSubtrees»(U)"},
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
		τ *Expr[germTree],
		given Fact,
	) {
		zero, one := b.Ctx().Nat(0), b.Ctx().Nat(1)
		degree := b.Have(
			"the next degree is one",
			"0+1=1",
			ByArith())
		levelLaws := b.Have(
			"degree zero is a sheaf with the representative laws",
			"module_site_sheaf(R,C,J,«lowerModule»,«lowerRes») ∧ «lawRestrict»(0) ∧ «lawCombine»(0)",
			By(given, At(godement_terms.GodementLevels, R, C, J, X, P, a, F, res)))
		presheaf := b.Have(
			"the degree-zero sheaf is a module presheaf",
			"module_site_presheaf(R,C,«lowerModule»,«lowerRes»)",
			By(
				levelLaws,
				site.ModuleSiteSheafDef.At(R, C, J, b.TermAs[Fun[A, ModuleOps[B, treeClass]]]("«lowerModule»"),
					b.TermAs[Fun2[M, treeClass, treeClass]]("«lowerRes»"))))
		reading := b.Have(
			"the successor readout on a class reads its representative tree",
			Statement{
				Binders: "∀t:(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))).",
				Hypotheses: []string{
					"t ∈ godement_trees(C, X, P, F, 0 + 1, U)",
				},
				Conclusion: "«successorRead»(godement_class(R, C, X, P, a, F, res, 0 + 1, U, t)) = " +
					"«subtreeGerms»(U, t)",
			},
			By(
				given,
				levelLaws,
				presheaf,
				godement_terms.GodementSuccessorIdentification.At(R, C, J, X, P, a, F, res, zero, U)))
		lo := b.TermAs[germTree]("godement_coface(U,0,τ)")
		hi := b.TermAs[germTree]("godement_coface(U,1,τ)")
		lower := b.Have(
			"zero and one are within the coface range",
			"0≤0+1 ∧ 1≤0+1",
			ByArith())
		valid := b.Have(
			"both coface trees are valid in degree one",
			"godement_coface(U,0,τ)∈godement_trees(C,X,P,F,0+1,U) ∧ "+
				"godement_coface(U,1,τ)∈godement_trees(C,X,P,F,0+1,U)",
			By(
				lower,
				given,
				godement_trees.GodementCofaceTrees.At(C, X, P, F, U, zero, zero, τ),
				godement_trees.GodementCofaceTrees.At(C, X, P, F, U, zero, one, τ)))
		b.Show(
			"apply the successor readout to both coface representatives",
			By(degree, valid, reading.At(lo), reading.At(hi)))
	}),
})}

// godementSupportedZeroCycle — a 0-cochain of the complex of sections is a
// cocycle exactly when it is a cochain whose class of degree 0 the
// differential kills.
var godementSupportedZeroCycle = godementSupportedZeroCycleThm{family.Add(registry.ProofEntry{
	Name: "godementSupportedZeroCycle",
	Key:  "prop_e6faf754376810d",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A,M). " +
			"∀X:set(I). " +
			"∀P:(I→A→set(Z)). " +
			"∀a:(I→M→Z→Z). " +
			"∀F:(A→module_ops(B,D)). " +
			"∀res:(M→D→D). " +
			"∀U:A. " +
			"∀γ:(num→set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D))))).",
		Conclusion: "γ∈cocycles(«termComplex»,0) ⇔ " +
			"γ∈«termComplex».terms(0) ∧ godement_differential(R,C,X,P,a,F,res,0,U,γ(0))=«termLevel»(1).zero",
		Abbrev: Abbrev{
			{Name: "termLevel", Text: "λk:num. godement_module(R,C,X,P,a,F,res,k,U)"},
			{Name: "termComplex", Text: "godement_complex(R,C,X,P,a,F,res,U)"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		X *Expr[Set[I]],
		P *Expr[Fun3[I, A, Z, Bool]],
		a *Expr[Fun3[I, M, Z, Z]],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		U *Expr[A],
		γ *Expr[cochainTreeFamily],
	) {
		zero := b.Ctx().Nat(0)
		comp := b.TermAs[chain_complex.ComplexOps[B, cochainTreeFamily]]("«termComplex»")
		succ := b.Have(
			"the successor of zero is one",
			"0+1=1",
			ByArith())
		active := b.Have(
			"the differential component at one is the class differential",
			"«termComplex».d(0,γ,1)=godement_differential(R,C,X,P,a,F,res,0,U,γ(0))",
			Simp(
				Fwd(godement_complex.GodementComplexDef),
				Fwd(chain_complex.ComplexDifferentialDef),
				Fwd(succ)),
			Basic())
		zeroAt := b.Have(
			"the cochain zero at one is the zero class",
			"«termComplex».zero(1)=«termLevel»(1).zero",
			Simp(Fwd(godement_complex.GodementComplexDef), Fwd(chain_complex.ComplexZeroDef)),
			Basic())
		membership := b.Have(
			"a zero cocycle is a zero cochain killed by the differential",
			"γ∈cocycles(«termComplex»,0) ⇔ γ∈«termComplex».terms(0) ∧ «termComplex».d(0,γ)=«termComplex».zero",
			BySets(cochain_complex.CocyclesDef.At(comp, zero)))
		b.Iff()
		b.Forward(
			"the differential vanishes at the active component",
			func(c *Argument, isCycle Fact) {
				killed := c.Have(
					"the cochain differential is zero",
					"«termComplex».d(0,γ)=«termComplex».zero",
					By(isCycle, membership))
				component := c.Have(
					"its component at one is zero",
					"«termComplex».d(0,γ,1)=«termComplex».zero(1)",
					killed.CongrArg(c.Term("λs:(num→set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D))))). s(1)")),
					Basic())
				c.Show(
					"the class differential vanishes",
					By(active, zeroAt, component, membership, isCycle))
			})
		b.Backward(
			"vanishing at one gives a zero differential everywhere",
			func(c *Argument, at Fact) {
				killed := c.Have(
					"the cochain differential is zero",
					"«termComplex».d(0,γ)=«termComplex».zero",
					Funext(),
					Derive(func(d *Argument) {
						d.FixAs[Nat]("k")
						d.Cases(d.Term("k=1"))
						d.When(
							"the active component",
							func(e *Argument, inside Fact) {
								e.Show(
									"use the class differential",
									By(at, inside, active, zeroAt))
							})
						d.Otherwise(
							"outside degree one",
							func(e *Argument, outside Fact) {
								e.Show(
									"both cochains have the zero class",
									Simp(
										Fwd(godement_complex.GodementComplexDef),
										Fwd(chain_complex.ComplexDifferentialDef),
										Fwd(chain_complex.ComplexZeroDef),
										Fwd(succ),
										Fwd(outside)),
									Basic())
							})
					}))
				c.Show(
					"the zero cochain is killed by the differential",
					By(at, killed, membership))
			})
	}),
})}
