package acyclic_resolution

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/chain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cohomology_long_exact"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/category/site/sheaf_cohomology"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/category/site/site_points"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/registry"
)

type resolutionGodementCochain[T TypePhantom] = Fun[Nat, Set[Fun[Prod[Nat, Fun[Nat, Prod[I, Z]]], Prod[A, Prod[Z, T]]]]]

// AcyclicResolutionComparison — for a resolution E of a sheaf F whose terms
// have no cohomology in positive degrees over U, the comparison identifies the
// cohomology of E(U) with the cohomology of F over U. In degree zero the
// augmentation identifies the sections of F with zero cocycles. In positive
// degrees the tower of connecting maps presents the target as the quotient of
// the cocycles by the image of the preceding differential.
var AcyclicResolutionComparison = acyclicResolutionComparisonThm{family.Add(registry.ProofEntry{
	Name: "AcyclicResolutionComparison",
	Key:  "prop_2deca8aea352d7a7",
	Build: family.Theorem(Statement{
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
			"∀k:num.",
		Hypotheses: []string{
			"coverage(C, J)",
			"conservative_points(C, J, X, P, a)",
			"module_site_sheaf(R, C, J, F, res)",
			"site_resolution(R, C, J, F, res, E, r, ε)",
			"U ∈ C.objects",
			"∀j m:num. cochain_exact_at(«GE»(j), m + 1)",
		},
		Conclusion: "module_isomorphism(R, " +
			"    cohomology_module(E(U), k), " +
			"    sheaf_cohomology(R, C, X, P, a, F, res, U, k), " +
			"    sheaf_resolution_comparison(R, C, X, P, a, F, res, E, r, ε, U, k))",
		Abbrev: Abbrev{
			{Name: "source", Text: "λj:num. cohomology_module(E(U), j)"},
			{Name: "target", Text: "λj:num. cohomology_module(«GF», j)"},
			{Name: "comparison", Text: "sheaf_resolution_comparison(R, C, X, P, a, F, res, E, r, ε, U)"},
			{Name: "classMap", Text: "coset_map(E(U).add, coboundaries(E(U), 0))"},
			{Name: "fromClass", Text: "inverse_on(cocycles(E(U), 0), «classMap»)"},
			{Name: "augmentationInverse", Text: "inverse_on(F(U).carrier, ε(U))"},
			{Name: "godementClassFromCycle", Text: "«sectionClass» ∘ «augmentationInverse»"},
			{Name: "degreeZeroMap", Text: "«godementClassFromCycle» ∘ «fromClass»"},
			{Name: "tower", Text: "λj:num. " +
				"    coconnecting_tower(«GF», «GZ», «GE», «resInclusion», «resProjection», «resUnit», j, 0)"},
			{Name: "towerOnCycles", Text: "λj:num. «tower»(j) ∘ «cycleClass»(j + 1)"},
			{Name: "projectionClasses", Text: "λj:num. cohomology_map(«GZ»(j + 1), «resProjection»(j), 0)"},
			{Name: "termClass", Text: "λj:num. " +
				"    godement_section_class(R, C, X, P, a, «complexTerm»(j), r(j), U)"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]], C *Expr[CategoryOps[A, M]], J *Arrow2[A, Set[M], Bool],
		X *Expr[Set[I]], P *Expr[Fun3[I, A, Z, Bool]], a *Expr[Fun3[I, M, Z, Z]],
		F *Arrow[A, ModuleOps[B, D]], res *Arrow2[M, D, D],
		E *Arrow[A, ComplexOps[B, H]], r *Expr[Fun3[Nat, M, H, H]], ε *Arrow2[A, D, H],
		U *Expr[A], k *Expr[Nat],
		cover, points, sheaf, resolution, object, acyclic Fact,
	) {
		Q := E.Apply(U)
		complex := b.Have(
			"the sections over U form a cochain complex",
			"cochain_complex(R, E(U))",
			By(
				resolution,
				object,
				site.ResolutionComplex.At(R, C, J, F, res, E, r, ε),
				site.SheafComplexCochainComplex.At(R, C, J, E, r, U)))
		zero := b.TermAs[Nat]("0")
		b.Cases(b.Term("k = 0"))
		b.When(
			"in degree zero the comparison comes from the augmentation",
			func(c *Argument, kZero Fact) {
				cycles := c.TermAs[ModuleOps[B, H]]("«resCycles»(0, U)")
				sections := F.Apply(U)
				source := c.TermAs[ModuleOps[B, Set[H]]]("«source»(0)")
				target := c.TermAs[ModuleOps[B, Set[resolutionGodementCochain[D]]]]("«target»(0)")
				εU := c.TermAs[Fun[D, H]]("ε(U)")
				sectionClass := c.TermAs[Fun[D, Set[resolutionGodementCochain[D]]]]("«sectionClass»")
				classMap := c.TermAs[Fun[H, Set[H]]]("«classMap»")
				fromClass := c.TermAs[Fun[Set[H], H]]("«fromClass»")
				fromAugmentation := c.TermAs[Fun[H, D]]("«augmentationInverse»")
				godementClassFromCycle := c.TermAs[Fun[H, Set[resolutionGodementCochain[D]]]](
					"«godementClassFromCycle»")
				degreeZeroMap := c.TermAs[Fun[Set[H], Set[resolutionGodementCochain[D]]]]("«degreeZeroMap»")
				comparison := c.TermAs[Fun[Set[H], Set[resolutionGodementCochain[D]]]]("«comparison»(0)")
				aug := c.Have(
					"the augmentation identifies F with the sheaf of zero cocycles",
					"site_sheaf_isomorphism(R, C, F, res, «resCycles»(0), r(0), ε)",
					By(resolution, site.ResolutionAugmentation.At(R, C, J, F, res, E, r, ε)))
				augU := c.Have(
					"the augmentation on U identifies sections with zero cocycles",
					"module_isomorphism(R, F(U), «resCycles»(0, U), ε(U))",
					By(object, site.SheafIsomorphismComponent.Read(aug).AsFact().At(U)))
				classIso := c.Have(
					"a zero cocycle is identified with its cohomology class",
					"module_isomorphism(R, «resCycles»(0, U), «source»(0), «classMap»)",
					By(complex, cochain_complex.CohomologyZeroCocycles.At(R, Q)))
				cycleCarrier := module_record.RestrictModuleFields.At(
					c.TermAs[ModuleOps[B, H]]("complex_module(E(U), 0)"),
					c.TermAs[Set[H]]("cocycles(E(U), 0)"))
				classInverse := c.Have(
					"recover the unique zero cocycle from its class",
					"module_isomorphism(R, «source»(0), «resCycles»(0, U), «fromClass»)",
					By(classIso, cycleCarrier, module_homomorphism.IsomorphismInverse.At(R, cycles, source, classMap)))
				augInverse := c.Have(
					"recover the section of F from its zero cocycle",
					"module_isomorphism(R, «resCycles»(0, U), F(U), «augmentationInverse»)",
					By(augU, module_homomorphism.IsomorphismInverse.At(R, sections, cycles, εU)))
				classesOfSections := c.Have(
					"the Godement class identifies sections of F with degree-zero Godement cohomology",
					"module_isomorphism(R, F(U), «target»(0), «sectionClass»)",
					By(
						cover,
						points,
						sheaf,
						object,
						sheaf_cohomology.GodementZeroSections.At(R, C, J, X, P, a, F, res, U)))
				cyclesToGodement := c.Have(
					"a zero cocycle determines the Godement class of its section of F",
					"module_isomorphism(R, «resCycles»(0, U), «target»(0), «godementClassFromCycle»)",
					By(
						augInverse,
						classesOfSections,
						module_homomorphism.IsomorphismCompose.At(
							R, cycles, sections, target, fromAugmentation, sectionClass)))
				composite := c.Have(
					"the three identifications give an isomorphism on degree-zero cohomology",
					"module_isomorphism(R, «source»(0), «target»(0), «degreeZeroMap»)",
					By(
						classInverse,
						cyclesToGodement,
						module_homomorphism.IsomorphismCompose.At(
							R, source, cycles, target, fromClass, godementClassFromCycle)))
				agreement := c.Have(
					"the comparison uses the unique member of a degree-zero class",
					"∀s:set(H). s ∈ «source»(0).carrier ⇒ «comparison»(0, s) = «degreeZeroMap»(s)",
					Derive(func(d *Argument) {
						s := d.FixAs[Set[H]]("s")
						class := d.Assume()
						inCohomology := d.Simplified(class, Fwd(cochain_complex.CohomologyClassCarrier))
						w := d.TermAs[H]("εv:H. v ∈ s")
						inClass := d.Have(
							"the chosen representative belongs to its class",
							"(εv:H. v ∈ s) ∈ s",
							By(complex, inCohomology, cochain_complex.CohomologyClassRepresentative.At(R, Q, zero, s)))
						coset := d.Have(
							"the representative is a cocycle and its coset is the given class",
							"(εv:H. v ∈ s) ∈ cocycles(E(U), 0) ∧ s = «classMap»(εv:H. v ∈ s)",
							By(
								Normalized,
								complex,
								inCohomology,
								inClass,
								group.CosetMapDef,
								cochain_complex.CohomologyClassOfMember.At(R, Q, zero, s, w)))
						unique := d.Have(
							"the inverse of the class map returns the chosen cocycle",
							"«fromClass»(s) = (εv:H. v ∈ s)",
							By(
								classIso,
								coset,
								cycleCarrier,
								module_homomorphism.ModuleIsomorphismDef,
								functions.InverseOnLeft.At(d.TermAs[Set[H]]("cocycles(E(U), 0)"), classMap, w)))
						d.Show(
							"the comparison is the class of the section recovered through the augmentation",
							Simp(Fwd(SheafResolutionComparisonDef), Fwd(functions.ComposeApply)),
							CondRewrite(),
							By(unique))
					}))
				c.Show(
					"the degree-zero comparison is the composite isomorphism on classes",
					Simp(Fwd(kZero), Fwd(sheaf_cohomology.SheafCohomologyDef)),
					By(
						composite,
						agreement,
						module_homomorphism.IsomorphismCongruence.At(R, source, target, degreeZeroMap, comparison)))
			})
		b.Otherwise(
			"in positive degree the comparison is induced by the connecting tower",
			func(c *Argument, kNonzero Fact) {
				type classH = Set[resolutionGodementCochain[H]]
				type classD = Set[resolutionGodementCochain[D]]
				n, degree := c.ObtainAs[Nat](
					"write the positive degree as n + 1",
					"∃n:num. k = n + 1",
					By(kNonzero, nat_arith.NonzeroIsSucc.At(k)))
				next := c.TermAs[Nat]("n + 1")
				source := c.TermAs[ModuleOps[B, Set[H]]]("«source»(n + 1)")
				target := c.TermAs[ModuleOps[B, classD]]("«target»(n + 1)")
				tower := c.TermAs[Fun[classH, classD]]("«tower»(n)")
				cycles := c.TermAs[ModuleOps[B, H]]("«resCycles»(n + 1, U)")
				terms := c.TermAs[ModuleOps[B, H]]("«complexTerm»(n, U)")
				cycleClasses := c.TermAs[ModuleOps[B, classH]]("cohomology_module(«GZ»(n + 1), 0)")
				termClasses := c.TermAs[ModuleOps[B, classH]]("cohomology_module(«GE»(n), 0)")
				α := c.TermAs[Fun[H, classH]]("«cycleClass»(n + 1)")
				β := c.TermAs[Fun[H, classH]]("«termClass»(n)")
				d := c.TermAs[Fun[H, H]]("E(U).d(n)")
				q := c.TermAs[Fun[classH, classH]]("«projectionClasses»(n)")
				onCycles := c.TermAs[Fun[H, classD]]("«towerOnCycles»(n)")
				induced := c.TermAs[Fun[Set[H], classD]]("induced_map(«towerOnCycles»(n))")
				comparison := c.TermAs[Fun[Set[H], classD]]("«comparison»(n + 1)")
				ordinaryRows := c.Conjuncts(
					GroupPremises(cover, sheaf, resolution, At(ResolutionKernelRows, R, C, J, F, res, E, r, ε)),
					"the cocycle sheaves and the terms form short exact rows",
					"the augmentation gives the first short exact row")
				godementRows := c.Conjuncts(
					GroupPremises(
						cover,
						site_points.ConservativePointsArePoints.Read(points).AsFact(),
						sheaf,
						resolution,
						object,
						At(ResolutionGodementRows, R, C, J, X, P, a, F, res, E, r, ε, U)),
					"the Godement rows of consecutive cocycle sheaves are short exact",
					"the augmented Godement row is short exact")
				cokernelOnClasses := c.Have(
					"the Godement cohomology of F is the cokernel of the projection on zero classes",
					"module_homomorphism(R, cohomology_module(«GZ»(n + 1), 0), «target»(n + 1), «tower»(n)) ∧ "+
						"image(«tower»(n), cohomology_module(«GZ»(n + 1), 0).carrier) = «target»(n + 1).carrier ∧ "+
						"group_kernel(«target»(n + 1).zero, cohomology_module(«GZ»(n + 1), 0).carrier, «tower»(n)) = "+
						"image(«projectionClasses»(n), cohomology_module(«GE»(n), 0).carrier)",
					By(
						godementRows[0],
						godementRows[1],
						acyclic,
						cohomology_long_exact.CoconnectingTowerIsomorphism.At(R,
							c.TermAs[ComplexOps[B, resolutionGodementCochain[D]]]("«GF»"),
							c.TermAs[Fun[Nat, ComplexOps[B, resolutionGodementCochain[H]]]]("«GZ»"),
							c.TermAs[Fun[Nat, ComplexOps[B, resolutionGodementCochain[H]]]]("«GE»"),
							c.TermAs[Fun3[Nat, Nat, resolutionGodementCochain[H], resolutionGodementCochain[H]]](
								"«resInclusion»"),
							c.TermAs[Fun3[Nat, Nat, resolutionGodementCochain[H], resolutionGodementCochain[H]]](
								"«resProjection»"),
							c.TermAs[Fun2[Nat, resolutionGodementCochain[D], resolutionGodementCochain[H]]]("«resUnit»"), n)))
				row := c.Simplified(ordinaryRows[0].At(n))
				godementRow := c.Simplified(godementRows[0].At(n))
				termSheaf := site.ShortExactSheaf.Read(row)
				cycleSheaf := site.ShortExactQuotientSheaf.Read(row)
				projection := site.ShortExactProjection.Read(row)
				Eterm := c.TermAs[Fun[A, ModuleOps[B, H]]]("«complexTerm»(n)")
				Znext := c.TermAs[Fun[A, ModuleOps[B, H]]]("«resCycles»(n + 1)")
				rTerm := c.TermAs[Fun2[M, H, H]]("r(n)")
				rNext := c.TermAs[Fun2[M, H, H]]("r(n + 1)")
				dSheaf := c.TermAs[Fun2[A, H, H]]("λW:A. E(W).d(n)")
				dLinear := GroupPremises(object, site.SheafMapLinear.Read(projection).AsFact().At(U))
				qLinear := GroupPremises(
					cohomology_long_exact.ShortExactCochainQuotientComplex.Read(godementRow),
					cohomology_long_exact.ShortExactCochainProjectionMap.Read(godementRow),
					cochain_complex.CohomologyMapHom.Read(
						cohomology_long_exact.ShortExactCochainMiddleComplex.Read(godementRow)).At(
						c.TermAs[ComplexOps[B, resolutionGodementCochain[H]]]("«GZ»(n + 1)"),
						c.TermAs[Fun2[Nat, resolutionGodementCochain[H], resolutionGodementCochain[H]]](
							"«resProjection»(n)"),
						zero))
				αIso := GroupPremises(cover, points, cycleSheaf, object,
					sheaf_cohomology.GodementZeroSections.At(R, C, J, X, P, a, Znext, rNext, U))
				βIso := GroupPremises(cover, points, termSheaf, object,
					sheaf_cohomology.GodementZeroSections.At(R, C, J, X, P, a, Eterm, rTerm, U))
				natural := c.Have(
					"taking zero classes carries the differential to the Godement projection",
					Statement{
						Binders:    "∀y:H.",
						Hypotheses: []string{"y ∈ «complexTerm»(n, U).carrier"},
						Conclusion: "«cycleClass»(n + 1, E(U).d(n, y)) = «projectionClasses»(n, «termClass»(n, y))",
					},
					Derive(func(d *Argument) {
						y := d.FixAs[H]("y")
						section := d.Assume()
						d.Show(
							"the zero-class identification is natural in the differential",
							By(
								cover,
								points,
								termSheaf,
								cycleSheaf,
								projection,
								object,
								section,
								sheaf_cohomology.GodementZeroSectionsNaturality.At(
									R, C, J, X, P, a, Eterm, rTerm, Znext, rNext, dSheaf, U, y)))
					}))
				cokernelOnCycles := c.Have(
					"on the cocycles of E(U) the tower is onto with kernel the image of the differential",
					"module_homomorphism(R, «resCycles»(n + 1, U), «target»(n + 1), «towerOnCycles»(n)) ∧ "+
						"image(«towerOnCycles»(n), «resCycles»(n + 1, U).carrier) = «target»(n + 1).carrier ∧ "+
						"group_kernel(«target»(n + 1).zero, «resCycles»(n + 1, U).carrier, «towerOnCycles»(n)) = "+
						"image(E(U).d(n), «complexTerm»(n, U).carrier)",
					By(
						αIso,
						βIso,
						dLinear,
						qLinear,
						natural,
						cokernelOnClasses,
						module_homomorphism.CokernelAlongIsomorphisms.At(
							R, cycles, cycleClasses, terms, termClasses, target, α, β, d, q, tower)))
				cycleCarrier := module_record.RestrictModuleFields.At(
					c.TermAs[ModuleOps[B, H]]("complex_module(E(U), n + 1)"),
					c.TermAs[Set[H]]("cocycles(E(U), n + 1)"))
				boundaries := c.Have(
					"the image of the differential is the coboundaries in degree n + 1",
					"image(E(U).d(n), «complexTerm»(n, U).carrier) = coboundaries(E(U), n + 1)",
					Simp(Fwd(chain_complex.ComplexModuleDef), Fwd(module_record.ModCarrierDef)),
					By(complex, cochain_complex.CoboundariesSucc.At(R, Q, n)))
				onClasses := c.Have(
					"quotienting by the coboundaries induces an isomorphism computed on any representative",
					"module_isomorphism(R, «source»(n + 1), «target»(n + 1), induced_map(«towerOnCycles»(n))) ∧ "+
						"(∀s:set(H). ∀u:H. "+
						"    s ∈ cohomology(E(U), n + 1) ∧ u ∈ s ⇒ "+
						"    induced_map(«towerOnCycles»(n), s) = «towerOnCycles»(n, u))",
					By(
						complex,
						cokernelOnCycles,
						cycleCarrier,
						boundaries,
						cochain_complex.CohomologyInducedIsomorphism.At(R, Q, next, target, onCycles)))
				inducedFacts := c.Conjuncts(
					onClasses,
					"the induced map is an isomorphism",
					"its value can be computed at any member of a class")
				nonzero := c.Have(
					"the successor is nonzero",
					"n + 1 ≠ 0",
					ByArith())
				predecessor := c.Have(
					"the tower starts with the row at n",
					"(n + 1) - 1 = n",
					ByArith())
				agreement := c.Have(
					"the comparison sends a class to the tower at a chosen representative",
					Statement{
						Binders:    "∀s:set(H).",
						Hypotheses: []string{"s ∈ «source»(n + 1).carrier"},
						Conclusion: "«comparison»(n + 1, s) = induced_map(«towerOnCycles»(n), s)",
					},
					Derive(func(d *Argument) {
						s := d.FixAs[Set[H]]("s")
						class := d.Assume()
						inCohomology := d.Simplified(class, Fwd(cochain_complex.CohomologyClassCarrier))
						w := d.TermAs[H]("εv:H. v ∈ s")
						inClass := d.Have(
							"the chosen representative lies in its class",
							"(εv:H. v ∈ s) ∈ s",
							By(complex, inCohomology, cochain_complex.CohomologyClassRepresentative.At(R, Q, next, s)))
						d.Show(
							"both maps evaluate the tower on the Godement class of that cocycle",
							Simp(Fwd(SheafResolutionComparisonDef), Fwd(predecessor)),
							CondRewrite(),
							By(nonzero, inCohomology, inClass, inducedFacts[1].At(s, w), functions.ComposeApply))
					}))
				c.Show(
					"the positive-degree comparison is the induced isomorphism on classes",
					Simp(Fwd(degree), Fwd(sheaf_cohomology.SheafCohomologyDef)),
					By(
						inducedFacts[0],
						agreement,
						module_homomorphism.IsomorphismCongruence.At(R, source, target, induced, comparison)))
			})
	}),
	Reading: "The resolution is site_resolution's, exact in positive degrees only locally. " +
		"The acyclicity is asked over U only, and only of the terms E^j, not of F; it is read " +
		"only for k ≥ 1. If no point lifts to U, conservative points make the empty family " +
		"cover U, every section module over U is one point and both sides are the zero module.",
})}
