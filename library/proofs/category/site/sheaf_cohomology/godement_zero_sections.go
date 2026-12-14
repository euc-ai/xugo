package sheaf_cohomology

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/chain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/category/category"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_coefficients"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_complex"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_terms"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/category/site/site_points"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/registry"
)

// GodementSectionClassDef — The class in degree-0 Godement cohomology of a
// section: the class of the cochain its germs make in degree 0.
var GodementSectionClassDef = godementSectionClassDefThm{family.Define(registry.DefEntry{
	Name:  "GodementSectionClassDef",
	Key:   "prop_bdd973c2e8e89111",
	Const: "godement_section_class",
	Type: "ring_ops(B) → " +
		"category_ops(A, M) → " +
		"set(I) → " +
		"(I → A → set(Z)) → " +
		"(I → M → Z → Z) → " +
		"(A → module_ops(B, D)) → " +
		"(M → D → D) → " +
		"A → " +
		"D → " +
		"set(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))))",
	Abbrev: Abbrev{
		{Name: "Q", Text: "godement_complex(R, C, X, P, a, F, res, U)"},
	},
	Equations: []string{
		"∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀X:set(I). " +
			"∀P:(I → A → set(Z)). " +
			"∀a:(I → M → Z → Z). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀U:A. " +
			"    godement_section_class(R, C, X, P, a, F, res, U) = " +
			"    coset_map(«Q».add, coboundaries(«Q», 0)) ∘ " +
			"    (λs:D. λm:num. " +
			"        COND(m = 0, " +
			"            godement_unit(R, C, X, P, a, F, res, U, s), " +
			"            godement_module(R, C, X, P, a, F, res, m, U).zero))",
	},
	Reading: "A section goes to the Godement cochain that is the family of its germs in degree " +
		"0 and zero in every other degree, and that cochain to its coset modulo the coboundaries of " +
		"degree 0. For a sheaf over an object of a site with conservative points the cochain is a " +
		"cocycle and the map identifies the sections with the Godement cohomology of degree 0.",
})}

// GodementZeroSections — the degree-zero Godement cohomology of a sheaf over U
// is its module of sections over U, by the class of a section: the
// augmentation identifies the sections with the zero cocycles
// (SheafCohomologyZero), and a zero cocycle is identified with its class.
var GodementZeroSections = godementZeroSectionsThm{family.Add(registry.ProofEntry{
	Name: "GodementZeroSections", Key: "prop_e22250be82fd4f59",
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
			"    cohomology_module(«Q», 0), " +
			"    godement_section_class(R, C, X, P, a, F, res, U))",
		Abbrev: Abbrev{
			{Name: "Q", Text: "godement_complex(R, C, X, P, a, F, res, U)"},
			{Name: "unit", Text: "λs:D. λm:num. " +
				"    COND(m = 0, " +
				"        godement_unit(R, C, X, P, a, F, res, U, s), " +
				"        godement_module(R, C, X, P, a, F, res, m, U).zero)"},
			{Name: "classes", Text: "coset_map(«Q».add, coboundaries(«Q», 0))"},
			{Name: "cycles", Text: "restrict_module(complex_module(«Q», 0), cocycles(«Q», 0))"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[category.CategoryOps[A, M]],
		J *Arrow2[A, Set[M], Bool],
		X *Expr[Set[I]],
		P *Expr[Fun3[I, A, Z, Bool]],
		a *Expr[Fun3[I, M, Z, Z]],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		U *Expr[A],
		coverage, points, sheaf, obj Fact,
	) {
		eachPoint := site_points.ConservativePointsArePoints.Read(points).AsFact()
		type Cochain = Fun[Nat, Set[Fun[Prod[Nat, Fun[Nat, Prod[I, Z]]], Prod[A, Prod[Z, D]]]]]
		Q := b.TermAs[chain_complex.ComplexOps[B, Cochain]]("«Q»")
		source := b.TermAs[ModuleOps[B, D]]("F(U)")
		cycles := b.TermAs[ModuleOps[B, Cochain]]("«cycles»")
		target := b.TermAs[ModuleOps[B, Set[Cochain]]]("cohomology_module(«Q», 0)")
		unit := b.TermAs[Fun[D, Cochain]]("«unit»")
		classes := b.TermAs[Fun[Cochain, Set[Cochain]]]("«classes»")
		presheaf := site.ModuleSheafPresheaf.Read(sheaf)
		complex := b.Have(
			"the Godement sections form a cochain complex",
			"cochain_complex(R, «Q»)",
			By(
				coverage,
				eachPoint,
				presheaf,
				obj,
				At(godement_complex.GodementComplexes, R, C, J, X, P, a, F, res, U)))
		aug := b.Have(
			"the augmentation identifies sections with Godement zero cocycles",
			"module_isomorphism(R, F(U), «cycles», «unit»)",
			By(coverage, points, sheaf, obj, At(SheafCohomologyZero, R, C, J, X, P, a, F, res, U)))
		iso := b.Have(
			"the map to classes identifies zero cocycles with cohomology",
			"module_isomorphism(R, «cycles», cohomology_module(«Q», 0), «classes»)",
			By(complex, At(cochain_complex.CohomologyZeroCocycles, R, Q)))
		b.Show(
			"the class of a section is the class of its augmentation",
			Unfold(GodementSectionClassDef),
			By(aug, iso, At(module_homomorphism.IsomorphismCompose, R, source, cycles, target, unit, classes)))
	}),
})}

// GodementZeroSectionsNaturality — the identification of degree-zero Godement
// cohomology with sections is natural: a map of sheaves f carries the class of
// a section s to the class of f(U, s).
var GodementZeroSectionsNaturality = godementZeroSectionsNaturalityThm{family.Add(registry.ProofEntry{
	Name: "GodementZeroSectionsNaturality", Key: "prop_3f286918e6c38f6c",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀J:(A → set(set(M))). " +
			"∀X:set(I). " +
			"∀P:(I → A → set(Z)). " +
			"∀a:(I → M → Z → Z). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀G:(A → module_ops(B, E)). " +
			"∀rest:(M → E → E). " +
			"∀f:(A → D → E). " +
			"∀U:A. " +
			"∀s:D.",
		Hypotheses: []string{
			"coverage(C, J)",
			"conservative_points(C, J, X, P, a)",
			"module_site_sheaf(R, C, J, F, res)",
			"module_site_sheaf(R, C, J, G, rest)",
			"site_sheaf_map(R, C, F, res, G, rest, f)",
			"U ∈ C.objects",
			"s ∈ F(U).carrier",
		},
		Conclusion: "cohomology_map(«targetQ», " +
			"    «maps», " +
			"    0, " +
			"    godement_section_class(R, C, X, P, a, F, res, U, s)) = " +
			"godement_section_class(R, C, X, P, a, G, rest, U, f(U, s))",
		Abbrev: Abbrev{
			{Name: "Q", Text: "godement_complex(R, C, X, P, a, F, res, U)"},
			{Name: "unit", Text: "λs:D. λm:num. " +
				"    COND(m = 0, " +
				"        godement_unit(R, C, X, P, a, F, res, U, s), " +
				"        godement_module(R, C, X, P, a, F, res, m, U).zero)"},
			{Name: "classes", Text: "coset_map(«Q».add, coboundaries(«Q», 0))"},
			{Name: "cycles", Text: "restrict_module(complex_module(«Q», 0), cocycles(«Q», 0))"},
			{Name: "targetQ", Text: "godement_complex(R, C, X, P, a, G, rest, U)"},
			{Name: "targetUnit", Text: "λt:E. λm:num. " +
				"    COND(m = 0, " +
				"        godement_unit(R, C, X, P, a, G, rest, U, t), " +
				"        godement_module(R, C, X, P, a, G, rest, m, U).zero)"},
			{Name: "targetClasses", Text: "coset_map(«targetQ».add, coboundaries(«targetQ», 0))"},
			{Name: "maps", Text: "λn:num. godement_complex_map(R, C, X, P, a, G, rest, U, f)"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[category.CategoryOps[A, M]],
		J *Arrow2[A, Set[M], Bool],
		X *Expr[Set[I]],
		P *Expr[Fun3[I, A, Z, Bool]],
		a *Expr[Fun3[I, M, Z, Z]],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		G *Arrow[A, ModuleOps[B, E]],
		rest *Arrow2[M, E, E],
		f *Arrow2[A, D, E],
		U *Expr[A],
		s *Expr[D],
		coverage, points, source, target, maps, obj, carrier Fact,
	) {
		eachPoint := site_points.ConservativePointsArePoints.Read(points).AsFact()
		type Qcochain = Fun[Nat, Set[Fun[Prod[Nat, Fun[Nat, Prod[I, Z]]], Prod[A, Prod[Z, D]]]]]
		type Pcochain = Fun[Nat, Set[Fun[Prod[Nat, Fun[Nat, Prod[I, Z]]], Prod[A, Prod[Z, E]]]]]
		Q := b.TermAs[chain_complex.ComplexOps[B, Qcochain]]("«Q»")
		T := b.TermAs[chain_complex.ComplexOps[B, Pcochain]]("«targetQ»")
		mapsQ := b.TermAs[Fun2[Nat, Qcochain, Pcochain]]("«maps»")
		from := site.ModuleSheafPresheaf.Read(source)
		to := site.ModuleSheafPresheaf.Read(target)
		sourceComplex := b.Have(
			"source sections form a Godement complex",
			"cochain_complex(R, «Q»)",
			By(
				coverage,
				eachPoint,
				from,
				obj,
				At(godement_complex.GodementComplexes, R, C, J, X, P, a, F, res, U)))
		targetComplex := b.Have(
			"target sections form a Godement complex",
			"cochain_complex(R, «targetQ»)",
			By(
				coverage,
				eachPoint,
				to,
				obj,
				At(godement_complex.GodementComplexes, R, C, J, X, P, a, G, rest, U)))
		cochainMap := b.Have(
			"the induced Godement maps form a cochain map",
			"cochain_map(R, «Q», «targetQ», «maps»)",
			By(
				coverage,
				eachPoint,
				from,
				to,
				maps,
				obj,
				At(godement_coefficients.GodementCoefficientMap, R, C, J, X, P, a, F, res, G, rest, f, U)))
		parts := b.Conjuncts(
			GroupPremises(
				coverage,
				points,
				source,
				obj,
				SheafCohomologyZero.Inst(
					TypeBinder.BindB[B](),
					TypeBinder.BindA[A](),
					TypeBinder.BindM[M](),
					TypeBinder.BindI[I](),
					TypeBinder.BindZ[Z](),
					TypeBinder.BindD[D](),
					TypeBinder.BindE[E]()).At(R, C, J, X, P, a, F, res, U)),
			"the augmentation identifies sections and zero cocycles",
			"the augmentations commute with the cochain map")
		natural := b.Have(
			"augmentation commutes with this natural map of presheaves",
			"∀s:D. s∈F(U).carrier ⇒ «maps»(0,«unit»(s))=«targetUnit»(f(U,s))",
			By(to, maps, parts[1].At(G, rest, f)))
		augmentation := b.Have(
			"the augmentation is linear into the cocycle module",
			"module_homomorphism(R, F(U), «cycles», «unit»)",
			By(parts[0], module_homomorphism.ModuleIsomorphismDef))
		cycleCarrier := b.Have(
			"the carrier of the restricted module is the cocycle set",
			"«cycles».carrier=cocycles(«Q»,0)",
			Simp(Fwd(module_record.RestrictModuleDef), Fwd(module_record.ModCarrierDef)),
			Basic())
		isCycle := b.Have(
			"the augmented section is a zero cocycle",
			"«unit»(s) ∈ cocycles(«Q», 0)",
			By(carrier, cycleCarrier, module_homomorphism.HomIn.Read(augmentation).AsFact().At(s)))
		class := b.Have(
			"mapping the class of an augmentation gives the class of its image",
			"cohomology_map(«targetQ», «maps», 0, «classes»(«unit»(s))) = "+
				"«targetClasses»(«maps»(0, «unit»(s)))",
			By(
				sourceComplex,
				targetComplex,
				cochainMap,
				isCycle,
				cochain_complex.DegreeZeroClassImage.At(R, Q, T, mapsQ, b.TermAs[Qcochain]("«unit»(s)"))))
		b.Show(
			"naturality of the augmentations gives the desired equality",
			Simp(Fwd(GodementSectionClassDef), Fwd(functions.ComposeApply)),
			By(carrier, class, natural.At(s)))
	}),
})}

// GodementSectionClassRestriction takes the class of a section to the
// class of its restriction.
var GodementSectionClassRestriction = godementSectionClassRestrictionThm{family.Add(registry.ProofEntry{
	Name: "GodementSectionClassRestriction",
	Key:  "prop_15a9d4b74b9769d0",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀J:(A → set(set(M))). " +
			"∀X:set(I). " +
			"∀P:(I → A → Z → bool). " +
			"∀a:(I → M → Z → Z). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀g:M. " +
			"∀s:D.",
		Hypotheses: []string{
			"coverage(C, J)",
			"conservative_points(C, J, X, P, a)",
			"module_site_sheaf(R, C, J, F, res)",
			"g ∈ C.morphisms",
			"s ∈ F(C.target(g)).carrier",
		},
		Conclusion: "cohomology_map(«Godement»(C.source(g)), " +
			"    λm:num. «restrictCochain», " +
			"    0, " +
			"    «sectionAt»(C.target(g), s)) = " +
			"«sectionAt»(C.source(g), res(g, s))",
		Abbrev: Abbrev{
			{Name: "Godement", Text: "godement_complex(R, C, X, P, a, F, res)"},
			{Name: "restrictCochain", Text: "λγ:(num → " +
				"        set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). " +
				"λm:num. " +
				"    «godementRestriction»(m, g, γ(m))"},
			{Name: "unitCochain", Text: "λW:A. λt:D. λm:num. " +
				"    COND(m = 0, godement_unit(R, C, X, P, a, F, res, W, t), «godementTerm»(m, W).zero)"},
			{Name: "sectionAt", Text: "godement_section_class(R, C, X, P, a, F, res)"},
			{Name: "restrictedUnit", Text: "«restrictCochain»(«unitCochain»(C.target(g), s))"},
			{Name: "sourceCycles", Text: "restrict_module(complex_module(«Godement»(C.target(g)), 0), " +
				"    cocycles(«Godement»(C.target(g)), 0))"},
			{Name: "cochainClass", Text: "λW:A. coset_map(«Godement»(W).add, coboundaries(«Godement»(W), 0))"},
		},
	},
		func(
			b *Argument,
			R *Expr[RingOps[B]], C *Expr[CategoryOps[A, M]], J *Arrow2[A, Set[M], Bool],
			X *Expr[Set[I]], P *Expr[Fun3[I, A, Z, Bool]], a *Expr[Fun3[I, M, Z, Z]],
			F *Arrow[A, ModuleOps[B, D]], res *Arrow2[M, D, D], g *Expr[M], s *Expr[D],
			cover, conservative, sheaf, arrow, section Fact,
		) {
			type cochain = cochainTreeFamily
			U, V := b.TermAs[A]("C.target(g)"), b.TermAs[A]("C.source(g)")
			Q := b.TermAs[ComplexOps[B, cochain]]("«Godement»(C.target(g))")
			T := b.TermAs[ComplexOps[B, cochain]]("«Godement»(C.source(g))")
			ρ := b.TermAs[Fun2[Nat, cochain, cochain]]("λj:num. «restrictCochain»")
			zero := b.TermAs[Nat]("0")
			presheaf := site.ModuleSheafPresheaf.Read(sheaf)
			points := site_points.ConservativePointsArePoints.Read(conservative)
			ends := b.Have(
				"the ends of the morphism are objects",
				"C.source(g) ∈ C.objects ∧ C.target(g) ∈ C.objects",
				By(arrow, category.MorphismEnds.Read(site.CoverageCategory.Read(cover)).AsFact().At(g)))
			source := b.Have(
				"the Godement sections over the target form a complex",
				"cochain_complex(R, «Godement»(C.target(g)))",
				By(
					cover,
					points,
					presheaf,
					ends,
					godement_complex.GodementComplexes.At(R, C, J, X, P, a, F, res, U)))
			target := b.Have(
				"the Godement sections over the source form a complex",
				"cochain_complex(R, «Godement»(C.source(g)))",
				By(
					cover,
					points,
					presheaf,
					ends,
					godement_complex.GodementComplexes.At(R, C, J, X, P, a, F, res, V)))
			restrict := b.Have(
				"the coordinatewise restriction gives the cochain map",
				"cochain_map(R, «Godement»(C.target(g)), «Godement»(C.source(g)), λj:num. «restrictCochain»)",
				By(
					cover,
					points,
					presheaf,
					arrow,
					godement_complex.GodementRestrictionCochainMap.At(R, C, J, X, P, a, F, res, g)))
			lin := b.Have(
				"the augmentation is linear into the zero cocycles",
				"module_homomorphism(R, F(C.target(g)), «sourceCycles», «unitCochain»(C.target(g)))",
				By(
					cover,
					conservative,
					sheaf,
					ends,
					GodementZeroAugmentation.At(R, C, J, X, P, a, F, res, U),
					module_homomorphism.ModuleIsomorphismDef.At(R, F.Apply(U),
						b.TermAs[ModuleOps[B, cochain]]("«sourceCycles»"),
						b.TermAs[Fun[D, cochain]]("«unitCochain»(C.target(g))"))))
			unit := b.TermAs[cochain]("«unitCochain»(C.target(g), s)")
			mapped := b.TermAs[cochain]("«restrictedUnit»")
			unitCycle := b.Have(
				"the augmentation represents a zero cocycle",
				"«unitCochain»(C.target(g), s) ∈ cocycles(«Godement»(C.target(g)), 0)",
				By(
					section,
					module_homomorphism.HomIn.Read(lin).AsFact().At(s),
					module_record.RestrictModuleFields.At(
						b.TermAs[ModuleOps[B, cochain]]("complex_module(«Godement»(C.target(g)), 0)"),
						b.TermAs[Set[cochain]]("cocycles(«Godement»(C.target(g)), 0)"))))
			mappedCycle := b.Have(
				"its restriction remains a zero cocycle",
				"«restrictedUnit» ∈ cocycles(«Godement»(C.source(g)), 0)",
				By(unitCycle, restrict, target, cochain_complex.CochainMapCocycles.Read(source).At(T, ρ, zero)))
			mappedTerm := b.Have(
				"the restricted cocycle is supported in degree zero",
				"«restrictedUnit» ∈ «Godement»(C.source(g)).terms(0)",
				By(
					mappedCycle,
					cochain_complex.CocyclesKernel.At(T, zero),
					group_homomorphism.InKernel.At(
						b.TermAs[cochain]("«Godement»(C.source(g)).zero"),
						b.TermAs[Set[cochain]]("«Godement»(C.source(g)).terms(0)"),
						b.TermAs[Fun[cochain, cochain]]("«Godement»(C.source(g)).d(0)"), mapped)))
			supported := b.Have(
				"the restricted cochain is recovered from its single active coordinate",
				"(λm:num. COND(m = 0, «restrictedUnit»(0), «godementTerm»(m, C.source(g)).zero)) = "+
					"«restrictedUnit»",
				By(mappedTerm, godement_complex.GodementSupportedFamily.At(R, C, X, P, a, F, res, zero, V, mapped)))
			active := b.Have(
				"the active coordinate is the Godement unit of the restricted section",
				"«restrictedUnit»(0) = godement_unit(R, C, X, P, a, F, res, C.source(g), res(g, s))",
				By(
					cover,
					points,
					presheaf,
					arrow,
					section,
					godement_terms.GodementUnitRestriction.At(R, C, J, X, P, a, F, res, g, s)))
			same := b.Have(
				"restricting the augmented cochain gives the augmentation of the restricted section",
				"«restrictedUnit» = «unitCochain»(C.source(g), res(g, s))",
				By(active, supported))
			image := b.Have(
				"the cohomology map sends the class to the class of the restricted cochain",
				"cohomology_map(«Godement»(C.source(g)), "+
					"    λj:num. «restrictCochain», "+
					"    0, "+
					"    «cochainClass»(C.target(g), «unitCochain»(C.target(g), s))) = "+
					"«cochainClass»(C.source(g), «restrictedUnit»)",
				By(source, target, unitCycle, restrict, cochain_complex.DegreeZeroClassImage.At(R, Q, T, ρ, unit)))
			b.Show(
				"the section classes agree by restriction of the augmentations",
				Simp(Fwd(GodementSectionClassDef), Fwd(functions.ComposeApply)),
				By(image, same))
		}),
})}
