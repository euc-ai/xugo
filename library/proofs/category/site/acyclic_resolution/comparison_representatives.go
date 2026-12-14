package acyclic_resolution

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/chain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cohomology_long_exact"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/category/site/sheaf_cohomology"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/category/site/site_points"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// ResolutionZeroClassSection lifts a degree-zero class through the augmentation.
var ResolutionZeroClassSection = resolutionZeroClassSectionThm{family.Add(registry.ProofEntry{
	Name: "ResolutionZeroClassSection",
	Key:  "prop_43a43f15fc4d41fe",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀J:(A → set(set(M))). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀E:(A → complex_ops(B, H)). " +
			"∀r:(num → M → H → H). " +
			"∀ε:(A → D → H). " +
			"∀U:A. " +
			"∀c:set(H).",
		Hypotheses: []string{
			"site_resolution(R, C, J, F, res, E, r, ε)",
			"U ∈ C.objects",
			"c ∈ cohomology(E(U), 0)",
		},
		Conclusion: "∃s:D. s ∈ F(U).carrier ∧ ε(U, s) ∈ c",
	},
		func(
			a *Argument,
			R *Expr[RingOps[B]], C *Expr[CategoryOps[A, M]], J *Arrow2[A, Set[M], Bool],
			F *Arrow[A, ModuleOps[B, D]], res *Arrow2[M, D, D],
			E *Arrow[A, ComplexOps[B, H]], r *Expr[Fun3[Nat, M, H, H]], ε *Arrow2[A, D, H],
			U *Expr[A], c *Expr[Set[H]], resolution, object, class Fact,
		) {
			complex := a.Have(
				"the sections of the resolution form a cochain complex",
				"cochain_complex(R, E(U))",
				By(
					object,
					site.SheafComplexCochainComplex.Read(site.ResolutionComplex.Read(resolution)).AsFact().At(U)))
			augmentation := a.Have(
				"the augmentation identifies F with the zero cocycles",
				"site_sheaf_isomorphism(R, C, F, res, «resCycles»(0), r(0), ε)",
				By(site.ResolutionAugmentation.Read(resolution)))
			augAtU := a.Have(
				"the augmentation is an isomorphism over U",
				"module_isomorphism(R, F(U), «resCycles»(0, U), ε(U))",
				By(object, site.SheafIsomorphismComponent.Read(augmentation).AsFact().At(U)))
			zero := a.TermAs[Nat]("0")
			image := a.Have(
				"every zero cocycle lies in the augmentation image",
				"image(ε(U), F(U).carrier) = cocycles(E(U), 0)",
				By(
					augAtU,
					module_homomorphism.ModuleIsomorphismDef.At(R, F.Apply(U),
						a.TermAs[ModuleOps[B, H]]("«resCycles»(0, U)"), a.TermAs[Fun[D, H]]("ε(U)")),
					module_record.RestrictModuleFields.At(
						a.TermAs[ModuleOps[B, H]]("«complexTerm»(0, U)"),
						a.TermAs[Set[H]]("cocycles(E(U), 0)"))))
			u, representative := a.ObtainAs[H](
				"choose a cocycle in the given class",
				"∃u:H. u ∈ c ∧ u ∈ cocycles(E(U), 0)",
				By(class, cochain_complex.CohomologyClassRepresentative.Read(complex).At(zero, c)))
			a.Show(
				"a section augmenting to that cocycle represents the class",
				By(
					Normalized,
					image,
					representative,
					set_basic.InImage.At(a.TermAs[Fun[D, H]]("ε(U)"), a.TermAs[Set[D]]("F(U).carrier"), u)))
		}),
})}

// ResolutionComparisonPositiveValue computes the positive-degree comparison
// on any representative of a class. The first connecting map kills the
// projected boundaries, so the whole tower takes the same value.
var ResolutionComparisonPositiveValue = resolutionComparisonPositiveValueThm{family.Add(registry.ProofEntry{
	Name: "ResolutionComparisonPositiveValue",
	Key:  "prop_9f60d675248db32f",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀J:(A → set(set(M))). " +
			"∀X:set(I). " +
			"∀P:(I → A → Z → bool). " +
			"∀a:(I → M → Z → Z). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀E:(A → complex_ops(B, H)). " +
			"∀r:(num → M → H → H). " +
			"∀ε:(A → D → H). " +
			"∀U:A. " +
			"∀n:num. " +
			"∀c:set(H). " +
			"∀u:H.",
		Hypotheses: []string{
			"coverage(C, J)",
			"conservative_points(C, J, X, P, a)",
			"module_site_sheaf(R, C, J, F, res)",
			"site_resolution(R, C, J, F, res, E, r, ε)",
			"U ∈ C.objects",
			"c ∈ cohomology(E(U), n + 1)",
			"u ∈ c",
		},
		Conclusion: "«comparison»(n + 1, c) = «tower»(n, 0, «cycleClass»(n + 1, u))",
		Abbrev: Abbrev{
			{Name: "tower", Text: "coconnecting_tower(«GF», " +
				"    «GZ», " +
				"    «GE», " +
				"    «resInclusion», " +
				"    «resProjection», " +
				"    «resUnit»)"},
			{Name: "termClass", Text: "λj:num. godement_section_class(R,C,X,P,a,«complexTerm»(j),r(j),U)"},
			{Name: "projectionClasses", Text: "λj:num. cohomology_map(«GZ»(j + 1), «resProjection»(j), 0)"},
			{Name: "topConnecting", Text: "λj:num. " +
				"    coconnecting_hom(«GZ»(j), «GE»(j), «resInclusion»(j), «resProjection»(j), 0)"},
			{Name: "comparison", Text: "sheaf_resolution_comparison(R,C,X,P,a,F,res,E,r,ε,U)"},
		},
	},
		func(
			b *Argument,
			R *Expr[RingOps[B]], C *Expr[CategoryOps[A, M]], J *Arrow2[A, Set[M], Bool],
			X *Expr[Set[I]], P *Expr[Fun3[I, A, Z, Bool]], a *Expr[Fun3[I, M, Z, Z]],
			F *Arrow[A, ModuleOps[B, D]], res *Arrow2[M, D, D],
			E *Arrow[A, ComplexOps[B, H]], r *Expr[Fun3[Nat, M, H, H]], ε *Arrow2[A, D, H],
			U *Expr[A], n *Expr[Nat], c *Expr[Set[H]], u *Expr[H],
			cover, points, sheaf, resolution, object, class, representative Fact,
		) {
			type cochain = resolutionGodementCochain[H]
			Q := E.Apply(U)
			zero := b.TermAs[Nat]("0")
			rank := b.TermAs[Nat]("n + 1")
			sheafComplex := b.Have(
				"the resolution is a sheaf of cochain complexes",
				"site_sheaf_complex(R, C, J, E, r)",
				By(site.ResolutionComplex.Read(resolution)))
			complex := b.Have(
				"the sections over U form a cochain complex",
				"cochain_complex(R, E(U))",
				By(object, site.SheafComplexCochainComplex.Read(sheafComplex).AsFact().At(U)))
			ordinaryRows := b.Conjuncts(
				GroupPremises(cover, sheaf, resolution, At(ResolutionKernelRows, R, C, J, F, res, E, r, ε)),
				"the cocycle sheaves and the terms form short exact rows",
				"the augmentation gives the first short exact row")
			godementRows := b.Conjuncts(
				GroupPremises(cover, site_points.ConservativePointsArePoints.Read(points).AsFact(),
					sheaf, resolution, object, At(ResolutionGodementRows, R, C, J, X, P, a, F, res, E, r, ε, U)),
				"the Godement complexes of the ordinary rows are short exact",
				"the augmented Godement row is short exact")
			row := b.Simplified(ordinaryRows[0].At(n))
			termSheaf := site.ShortExactSheaf.Read(row)
			cycleSheaf := site.ShortExactQuotientSheaf.Read(row)
			projection := site.ShortExactProjection.Read(row)
			Eterm := b.TermAs[Fun[A, ModuleOps[B, H]]]("«complexTerm»(n)")
			Znext := b.TermAs[Fun[A, ModuleOps[B, H]]]("«resCycles»(n + 1)")
			rTerm := b.TermAs[Fun2[M, H, H]]("r(n)")
			rNext := b.TermAs[Fun2[M, H, H]]("r(n + 1)")
			termModule := b.TermAs[ModuleOps[B, H]]("«complexTerm»(n, U)")
			cycleModule := b.TermAs[ModuleOps[B, H]]("«resCycles»(n + 1, U)")
			dSheaf := b.TermAs[Fun2[A, H, H]]("λW:A. E(W).d(n)")
			GEn := b.TermAs[ComplexOps[B, cochain]]("«GE»(n)")
			GZn := b.TermAs[ComplexOps[B, cochain]]("«GZ»(n + 1)")
			α := b.TermAs[Fun[H, Set[cochain]]]("«cycleClass»(n + 1)")
			β := b.TermAs[Fun[H, Set[cochain]]]("«termClass»(n)")
			termClasses := b.TermAs[ModuleOps[B, Set[cochain]]]("cohomology_module(«GE»(n), 0)")
			cycleClasses := b.TermAs[ModuleOps[B, Set[cochain]]]("cohomology_module(«GZ»(n + 1), 0)")
			αLinear := b.Have(
				"the Godement section-class map on cocycles is linear",
				"module_homomorphism(R, "+
					"    «resCycles»(n + 1, U), "+
					"    cohomology_module(«GZ»(n + 1), 0), "+
					"    «cycleClass»(n + 1))",
				By(
					cover,
					points,
					cycleSheaf,
					object,
					sheaf_cohomology.GodementZeroSections.At(R, C, J, X, P, a, Znext, rNext, U),
					module_homomorphism.ModuleIsomorphismDef.At(R, cycleModule, cycleClasses, α)))
			βLinear := b.Have(
				"the Godement section-class map on the preceding term is linear",
				"module_homomorphism(R, «complexTerm»(n, U), cohomology_module(«GE»(n), 0), «termClass»(n))",
				By(
					cover,
					points,
					termSheaf,
					object,
					sheaf_cohomology.GodementZeroSections.At(R, C, J, X, P, a, Eterm, rTerm, U),
					module_homomorphism.ModuleIsomorphismDef.At(R, termModule, termClasses, β)))
			lifts := b.Have(
				"the Godement classes of boundaries come from the preceding term",
				Statement{
					Binders: "∀y:H.", Hypotheses: []string{"y ∈ E(U).terms(n)"},
					Conclusion: "∃t:set(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, H)))). " +
						"    t ∈ cohomology(«GE»(n), 0) ∧ «cycleClass»(n + 1, E(U).d(n, y)) = «projectionClasses»(n, t)",
				},
				Derive(func(d *Argument) {
					y := d.FixAs[H]("y")
					given := d.Assume()
					section := d.Have(
						"y is a section of the preceding term",
						"y ∈ «complexTerm»(n, U).carrier",
						By(given, chain_complex.ComplexModuleDef.At(Q, n), module_record.ModCarrierDef))
					value := d.Have(
						"its Godement section class belongs to the cohomology of that term",
						"«termClass»(n, y) ∈ cohomology(«GE»(n), 0)",
						By(
							section,
							module_homomorphism.HomIn.Read(βLinear).AsFact().At(y),
							cochain_complex.CohomologyClassCarrier.At(GEn, zero)))
					d.Take(d.TermAs[Set[cochain]]("«termClass»(n, y)"))
					d.Show(
						"the section-class identification commutes with the differential",
						By(
							cover,
							points,
							termSheaf,
							cycleSheaf,
							projection,
							object,
							section,
							value,
							sheaf_cohomology.GodementZeroSectionsNaturality.At(
								R, C, J, X, P, a, Eterm, rTerm, Znext, rNext, dSheaf, U, y)))
				}))
			chosenIn := b.Have(
				"the comparison chooses a member of the given class",
				"(εw:H. w ∈ c) ∈ c",
				By(HilbertDenoted, class, cochain_complex.CohomologyClassRepresentative.Read(complex).At(rank, c)))
			v, chosen := b.LetAs[H]("v", "εw:H. w ∈ c")

			positive := b.Have(
				"the degree is positive",
				"n + 1 ≠ 0",
				ByArith())
			predecessor := b.Have(
				"the first connecting map is at row n",
				"(n + 1) - 1 = n",
				ByArith())
			onChosen := b.Have(
				"the definition evaluates the tower on the chosen representative",
				"«comparison»(n + 1, c) = «tower»(n, 0, «cycleClass»(n + 1, v))",
				Simp(Fwd(SheafResolutionComparisonDef), Fwd(predecessor)),
				CondRewrite(),
				By(positive, chosen))
			towerDef := cohomology_long_exact.CoconnectingTowerDef.Inst(
				TypeBinder.BindA[B](),
				TypeBinder.BindE[resolutionGodementCochain[D]](),
				TypeBinder.BindB[cochain]())
			sameValue := b.Have(
				"the two representatives give the same value in the connecting tower",
				"«tower»(n, 0, «cycleClass»(n + 1, v)) = «tower»(n, 0, «cycleClass»(n + 1, u))",
				Derive(func(d *Argument) {
					d.Cases(d.Term("n = 0"))
					d.When(
						"at the foot the tower is a single connecting map",
						func(e *Argument, initial Fact) {
							e.Do(initial.Rw())
							e.Show(
								"the connecting value of the augmented row is independent of the representative",
								Simp(Fwd(towerDef)),
								By(

									complex,
									godementRows[1],
									αLinear,
									lifts,
									class,
									chosenIn,
									representative,
									cohomology_long_exact.ConnectingValueOnCohomologyClass.At(R, Q,
										e.TermAs[ComplexOps[B, resolutionGodementCochain[D]]]("«GF»"),
										e.TermAs[ComplexOps[B, cochain]]("«GE»(0)"),
										e.TermAs[ComplexOps[B, cochain]]("«GZ»(0 + 1)"),
										e.TermAs[Fun2[Nat, resolutionGodementCochain[D], cochain]]("«resUnit»"),
										e.TermAs[Fun2[Nat, cochain, cochain]]("«resProjection»(0)"),
										zero, e.TermAs[Fun[H, Set[cochain]]]("«cycleClass»(0 + 1)"), c, v, u)))
						})
					d.Otherwise(
						"above the foot the first connecting map precedes a shorter tower",
						func(e *Argument, nonzero Fact) {
							rowAtN := e.Simplified(godementRows[0].At(n))
							first := e.Have(
								"the first connecting value is independent of the representative",
								"«topConnecting»(n, «cycleClass»(n + 1, v)) = «topConnecting»(n, «cycleClass»(n + 1, u))",
								By(

									complex,
									rowAtN,
									αLinear,
									lifts,
									class,
									chosenIn,
									representative,
									cohomology_long_exact.ConnectingValueOnCohomologyClass.At(R, Q,
										e.TermAs[ComplexOps[B, cochain]]("«GZ»(n)"), GEn, GZn,
										e.TermAs[Fun2[Nat, cochain, cochain]]("«resInclusion»(n)"),
										e.TermAs[Fun2[Nat, cochain, cochain]]("«resProjection»(n)"), n, α, c, v, u)))
							m, successor := e.ObtainAs[Nat](
								"the top row has a predecessor",
								"∃m:num. n = suc(m)",
								By(nonzero, nat_arith.NonzeroIsSucc.At(n), nat_arith.Add1))
							e.Show(
								"the shorter tower starts with the same input",
								successor.Rw(),
								Simp(Fwd(towerDef)),
								By(first, nat_arith.Add1.At(m)))
						})
				}))
			b.Show(
				"the tower can start from the given representative",
				By(onChosen, sameValue))
		}),
})}
