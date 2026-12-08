// units_first_vanishing.go — Hilbert's Theorem 90 on the étale site of a
// field: every Čech 1-cocycle of the units on a covering family is a
// coboundary.

package field_etale_cohomology

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_automorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/galois_cohomology"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/galois_correspondence"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/chain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/group_cohomology"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/inflation_restriction"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/tate_module"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/category/category"
	"github.com/euc-ai/xugo/library/proofs/category/site/cech/cech_complex"
	"github.com/euc-ai/xugo/library/proofs/category/site/cech/cech_refinement"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/field_etale_site"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// FieldUnitsFirstVanishing — Hilbert's Theorem 90 on the étale site of a
// field: on a covering family S of an object E every Čech 1-cocycle of the
// units is a coboundary. A member f of S is refined by a finite Galois
// extension L of E (the inclusion of E in L factors through f), and the first
// Čech cohomology of S injects into that of the cover of E by L
// (CechRefinement). The Čech complex of that cover is the complex of cochains
// of Gal(L/E) with values in the units of L (GaloisCoverCechComplex), whose
// first cohomology vanishes by Hilbert90.
var FieldUnitsFirstVanishing = fieldUnitsFirstVanishingThm{family.Add(registry.ProofEntry{
	Name: "FieldUnitsFirstVanishing",
	Key:  "prop_2a81f2e34b991e3b",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). ∀K E:set(A). ∀S:set(morphism_triple(set(A), A → A)).",
		Hypotheses: []string{
			"algebraically_closed_field(M)",
			"subfield(M, K)",
			"E ∈ field_etale_site(M, K).objects",
			"S ∈ field_etale_coverage(M, K, E)",
		},
		Conclusion: "cocycles(«cech»(S), 1) = coboundaries(«cech»(S), 1)",
		Abbrev: Abbrev{
			// The multiplicative group of an object, as a module over the integers.
			{Name: "units", Text: "λE:set(A). group_integer_module(field_units(restrict_field(M, E)))"},
			// The Čech complex of the units on a family S.
			{Name: "cech", Text: "λS:set(morphism_triple(set(A), A → A)). " +
				"    site_cech_complex(int_ring, " +
				"        field_etale_site(M, K), " +
				"        «units», " +
				"        λg:morphism_triple(set(A), A → A). g.map, " +
				"        S)"},
		},
	}, func(
		a *Argument,
		M field.FieldFact[on.M],
		K, E *Expr[Set[A]],
		S *Expr[Set[fieldEtaleArrow]],
		closed, base, object, covers Fact,
	) {
		type cechCochain = Fun[fieldEtaleOverlap, A]
		ambient := a.TermAs[FieldOps[A]]("M")
		intRing := a.TermAs[RingOps[Int]]("int_ring")
		etale := a.TermAs[category.CategoryOps[Set[A], fieldEtaleArrow]]("field_etale_site(M, K)")
		units := a.TermAs[Fun[Set[A], ModuleOps[Int, A]]]("«units»")
		restriction := a.TermAs[Fun2[fieldEtaleArrow, A, A]]("λg:morphism_triple(set(A), A → A). g.map")
		one := a.TermAs[Nat]("1")
		sheaf := a.Have(
			"the units are a sheaf of modules over the integers",
			"module_site_sheaf(int_ring, "+
				"    field_etale_site(M, K), "+
				"    field_etale_coverage(M, K), "+
				"    «units», "+
				"    λg:morphism_triple(set(A), A → A). g.map)",
			By(M, closed, base, At(FieldUnitsSheaf, ambient, K)))
		presheaf := a.Have(
			"in particular a presheaf",
			"module_site_presheaf(int_ring, "+
				"    field_etale_site(M, K), "+
				"    «units», "+
				"    λg:morphism_triple(set(A), A → A). g.map)",
			By(sheaf, site.ModuleSiteSheafDef))
		covering := a.Have(
			"the families of the site are a coverage",
			"coverage(field_etale_site(M, K), field_etale_coverage(M, K))",
			By(
				closed,
				base,
				field_etale_site.FieldEtaleSite.Read(M).At(K),
				cech_complex.DecomposableCoverageDef))
		nonempty := a.Have(
			"S has a member",
			"∃g:morphism_triple(set(A), A → A). g ∈ S",
			By(covers, field_etale_site.FieldEtaleCoverMembers))
		arrows := a.Have(
			"its members are morphisms into E",
			Statement{
				Binders:    "∀g:morphism_triple(set(A), A → A).",
				Hypotheses: []string{"g ∈ S"},
				Conclusion: "g ∈ field_etale_site(M, K).morphisms ∧ field_etale_site(M, K).target(g) = E",
			},
			By(covers, field_etale_site.FieldEtaleCoverArrow))
		f, inS := a.UnpackAs[fieldEtaleArrow](nonempty, "f")
		arrow := a.Have(
			"f is a morphism into E",
			"f ∈ field_etale_site(M, K).morphisms ∧ f.target = E",
			By(inS, arrows, field_etale_site.FieldEtaleEndpoints.At(ambient, K, f)))
		L, h, refines := a.Unpack2As[Set[A], fieldEtaleArrow](
			GroupPremises(
				closed, base, arrow, field_etale_site.FieldEtaleGaloisArrowRefinement.Read(M).At(K, f)),
			"L",
			"h")
		level := a.Conjuncts(
			refines,
			"L is an object",
			"L contains the target of f",
			"L is Galois over it",
			"h is a morphism",
			"from L",
			"to the source of f",
			"f after h is the inclusion of E in L")
		over := a.Have(
			"L is a Galois extension of E",
			"E ⊆ L ∧ galois_over(M, E, L)",
			By(Normalized, arrow, level[1], level[2]))
		iota := a.TermAs[fieldEtaleArrow]("field_etale_morphism(L, E, λx:A. x)")
		cover := a.TermAs[Set[fieldEtaleArrow]]("{field_etale_morphism(L, E, λx:A. x)}")
		inclusion := a.Have(
			"the inclusion of E in L is a morphism into E",
			"field_etale_morphism(L, E, λx:A. x) ∈ field_etale_site(M, K).morphisms ∧ "+
				"field_etale_site(M, K).source(field_etale_morphism(L, E, λx:A. x)) = L ∧ "+
				"field_etale_site(M, K).target(field_etale_morphism(L, E, λx:A. x)) = E",
			By(object, level[0], over, field_etale_site.FieldEtaleInclusionArrow.Read(M).At(K, E, L)))
		inclusionEnds := a.Conjuncts(
			inclusion,
			"the inclusion is a morphism",
			"it starts at L",
			"it ends at E")
		coverOfE := a.Have(
			"which alone covers E",
			"{field_etale_morphism(L, E, λx:A. x)} ∈ field_etale_coverage(M, K, E)",
			By(inclusion, field_etale_site.FieldEtaleSingletonCover.At(ambient, K, E, iota)))
		rho := a.TermAs[Fun[fieldEtaleArrow, Prod[fieldEtaleArrow, fieldEtaleArrow]]](
			"λg:morphism_triple(set(A), A → A). (f, h)")
		composed := a.Have(
			"so f after h is the inclusion of E in L",
			"field_etale_site(M, K).compose(f, h) = field_etale_morphism(L, E, λx:A. x)",
			By(level[6], arrow))
		factors := a.Have(
			"the one member of the cover factors through f by h",
			Statement{
				Binders:    "∀k:morphism_triple(set(A), A → A).",
				Hypotheses: []string{"k ∈ {field_etale_morphism(L, E, λx:A. x)}"},
				Conclusion: "f ∈ S ∧ " +
					"h ∈ field_etale_site(M, K).morphisms ∧ " +
					"field_etale_site(M, K).source(h) = field_etale_site(M, K).source(k) ∧ " +
					"field_etale_site(M, K).target(h) = field_etale_site(M, K).source(f) ∧ " +
					"field_etale_site(M, K).compose(f, h) = k",
			},
			Derive(func(b *Argument) {
				b.FixAs[fieldEtaleArrow]("k")
				single := b.Have(
					"a member of the cover is the inclusion",
					"k = field_etale_morphism(L, E, λx:A. x)",
					By(b.Assume(), set_basic.InSing))
				b.Show(
					"h runs from L, the source of the inclusion, to the source of f, and f after h is the inclusion",
					single.Rw(),
					SplitConjAll(
						Case(
							"f lies in S",
							By(inS)),
						Case(
							"h is a morphism",
							By(level[3])),
						Case(
							"h starts at L, where the inclusion starts",
							By(level[4], inclusionEnds[1])),
						Case(
							"h ends at the source of f",
							By(
								level[5],
								field_etale_site.FieldEtaleEndpoints.At(ambient, K, h),
								field_etale_site.FieldEtaleEndpoints.At(ambient, K, f))),
						Case(
							"f after h is the inclusion",
							By(composed))))
			}))
		refinement := a.Have(
			"so the cover by L refines S through f",
			"site_refinement(field_etale_site(M, K), "+
				"    S, "+
				"    {field_etale_morphism(L, E, λx:A. x)}, "+
				"    λg:morphism_triple(set(A), A → A). (f, h))",
			By(factors, site.SiteRefinementDef.At(etale, S, cover, rho), pairs.Fst, pairs.Snd))
		within := a.Have(
			"the members of S and the inclusion are morphisms of the site",
			"S ⊆ field_etale_site(M, K).morphisms ∧ "+
				"{field_etale_morphism(L, E, λx:A. x)} ⊆ field_etale_site(M, K).morphisms",
			BySets(arrows, inclusion))
		refined := a.Conjuncts(
			GroupPremises(
				presheaf,
				within,
				refinement,
				At(cech_refinement.CechRefinement, intRing, etale, units, restriction, S, cover, rho)),
			"refinement is a cochain map",
			"any two refinements are homotopic",
			"on a sheaf it is one-to-one on first cohomology")
		injective := a.Have(
			"so the first Čech cohomology of S injects into that of the cover by L",
			"injective_on(cohomology(«cech»(S), 1), "+
				"    cohomology_map(«cech»({field_etale_morphism(L, E, λx:A. x)}), "+
				"        λn:num. "+
				"            site_cech_refinement(field_etale_site(M, K), "+
				"                «units», "+
				"                {field_etale_morphism(L, E, λx:A. x)}, "+
				"                λg:morphism_triple(set(A), A → A). (f, h)), "+
				"        1))",
			By(covering, sheaf, object, arrows, coverOfE, refined[2]))
		galoisCover := a.Conjuncts(
			GroupPremises(
				object,
				level[0],
				over,
				presheaf,
				field_etale_site.GaloisCoverCechComplex.Read(M).At(K, E, L, intRing, units, restriction)),
			"the overlaps of the cover decompose by the Galois group",
			"the units of L are a module over Gal(L/E), acting through the automorphisms of L",
			"the Čech cochains of the cover map to the cochains of Gal(L/E)",
			"isomorphically in every degree")
		subfields := a.Have(
			"E and L are subfields of M",
			"subfield(M, E) ∧ subfield(M, L)",
			By(
				object,
				level[0],
				field_etale_site.FieldEtaleObjectIff.At(ambient, K, E),
				field_etale_site.FieldEtaleObjectIff.At(ambient, K, L)))
		finite := a.Have(
			"L is finite over E",
			"finite_extension(M, E, L)",
			By(over, galois_correspondence.GaloisOverDef.At(ambient, E, L)))
		hilbert := a.Conjuncts(
			GroupPremises(
				subfields,
				over,
				finite,
				galois_cohomology.Hilbert90.Read(M).At(E, L)),
			"the Galois group acts on the units of L",
			"and their first cohomology vanishes")
		galois := a.TermAs[GroupOps[Permutation[A]]]("galois_group(M, E, L)")
		unitsL := a.TermAs[ModuleOps[Int, A]]("«units»(L)")
		permutations := a.TermAs[Fun2[Permutation[A], A, A]]("permutation_map")
		automorphisms := a.TermAs[Fun2[Permutation[A], A, A]](
			"λσ:permutation(A). field_etale_morphism(L, L, permutation_map(σ)).map")
		groupOn := a.Have(
			"the Galois group of L over E is a group",
			"group_on(galois_group(M, E, L))",
			By(field_automorphism.GaloisGroupOn.Read(M).At(E, L)))
		sameGroup := a.Have(
			"the identity of the Galois group is an isomorphism",
			"group_isomorphism(galois_group(M, E, L), galois_group(M, E, L), λσ:permutation(A). σ)",
			Unfold(group_homomorphism.GroupIsomorphismDef),
			BySets(
				a.Simplified(group_homomorphism.IdentityHom.Read(groupOn), Fwd(functions.IdentityApply)),
				functions.InjectiveOnDef,
				group.GroupInvDef))
		sameUnits := a.Have(
			"and so is that of the units of L",
			"module_isomorphism(int_ring, «units»(L), «units»(L), λu:A. u)",
			Unfold(module_homomorphism.ModuleIsomorphismDef),
			BySets(
				a.Simplified(
					GroupPremises(
						a.Have(
							"the units of L are a module",
							"module_on(int_ring, «units»(L))",
							By(level[0], site.ModulePresheafModule.Read(presheaf).AsFact().At(L))),
						module_homomorphism.HomIdentity.At(intRing, unitsL)),
					Fwd(functions.IdentityApply)),
				functions.InjectiveOnDef,
				field.FieldInvDef))
		actions := a.Have(
			"on the units of L an automorphism acts through its morphism as it acts on L",
			Statement{
				Binders:    "∀σ:permutation(A). ∀x:A.",
				Hypotheses: []string{"σ ∈ galois_group(M, E, L).carrier", "x ∈ «units»(L).carrier"},
				Conclusion: "permutation_map(σ, x) = field_etale_morphism(L, L, permutation_map(σ)).map(x)",
			},
			Derive(func(b *Argument) {
				σ := b.FixAs[Permutation[A]]("σ")
				b.FixAs[A]("x")
				given := b.Assume()
				b.Show(
					"the morphism of an automorphism is the automorphism on L",
					BySets(
						given,
						object,
						level[0],
						over,
						field_etale_site.GaloisCoverAutomorphismArrow.Read(M).At(K, E, L, σ),
						tate_module.GroupIntegerModuleDef,
						field.FieldUnitsDef,
						field.RestrictFieldDef))
			}))
		groupExact := a.Have(
			"so the first cohomology of Gal(L/E) with values in the units of L vanishes",
			"cocycles(group_cochain_complex(int_ring, "+
				"        galois_group(M, E, L), "+
				"        «units»(L), "+
				"        λσ:permutation(A). field_etale_morphism(L, L, permutation_map(σ)).map), "+
				"    1) = "+
				"coboundaries(group_cochain_complex(int_ring, "+
				"        galois_group(M, E, L), "+
				"        «units»(L), "+
				"        λσ:permutation(A). field_etale_morphism(L, L, permutation_map(σ)).map), "+
				"    1)",
			By(
				galoisCover[1],
				hilbert[0],
				hilbert[1],
				sameGroup,
				sameUnits,
				actions,
				At(
					inflation_restriction.IsomorphicModulesCohomologyVanishes,
					intRing,
					galois,
					unitsL,
					automorphisms,
					galois,
					unitsL,
					permutations,
					a.TermAs[Fun[Permutation[A], Permutation[A]]]("λσ:permutation(A). σ"),
					a.TermAs[Fun[A, A]]("λu:A. u"),
					a.TermAs[Nat]("0"))))
		groupCochains := a.TermAs[chain_complex.ComplexOps[Int, Fun[galoisTuple, A]]](
			"group_cochain_complex(int_ring, " +
				"    galois_group(M, E, L), " +
				"    «units»(L), " +
				"    λσ:permutation(A). field_etale_morphism(L, L, permutation_map(σ)).map)")
		coverCech := a.TermAs[chain_complex.ComplexOps[Int, cechCochain]](
			"«cech»({field_etale_morphism(L, E, λx:A. x)})")
		coverComplex := a.Have(
			"the Čech cochains of the cover by L form a complex",
			"cochain_complex(int_ring, «cech»({field_etale_morphism(L, E, λx:A. x)}))",
			By(presheaf, within, At(cech_complex.SiteCechComplex, intRing, etale, units, restriction, cover)))
		groupComplex := a.Have(
			"and so do the cochains of the Galois group",
			"cochain_complex(int_ring, "+
				"    group_cochain_complex(int_ring, "+
				"        galois_group(M, E, L), "+
				"        «units»(L), "+
				"        λσ:permutation(A). field_etale_morphism(L, L, permutation_map(σ)).map))",
			By(group_cohomology.GroupCochainComplex.Read(galoisCover[1])))
		coverExact := a.Have(
			"so the first Čech cohomology of the cover by L vanishes",
			"cocycles(«cech»({field_etale_morphism(L, E, λx:A. x)}), 1) = "+
				"coboundaries(«cech»({field_etale_morphism(L, E, λx:A. x)}), 1)",
			By(
				coverComplex,
				groupComplex,
				groupExact,
				module_homomorphism.IsomorphicOfIsomorphism,
				galoisCover[2],
				galoisCover[3],
				cochain_complex.CochainMapCohomologyIsomorphism.Read(coverComplex).At(
					groupCochains,
					a.TermAs[Fun2[Nat, cechCochain, Fun[galoisTuple, A]]](
						"galois_cech_comparison(M, E, L, «units»(L).zero)"),
					one),
				At(cochain_complex.IsomorphicCohomologyExact, intRing, coverCech, groupCochains, one)))
		sCech := a.TermAs[chain_complex.ComplexOps[Int, cechCochain]]("«cech»(S)")
		sComplex := a.Have(
			"the Čech cochains of S form a complex",
			"cochain_complex(int_ring, «cech»(S))",
			By(presheaf, within, At(cech_complex.SiteCechComplex, intRing, etale, units, restriction, S)))
		linear := a.Have(
			"refinement is linear on first cohomology",
			"module_homomorphism(int_ring, "+
				"    cohomology_module(«cech»(S), 1), "+
				"    cohomology_module(«cech»({field_etale_morphism(L, E, λx:A. x)}), 1), "+
				"    cohomology_map(«cech»({field_etale_morphism(L, E, λx:A. x)}), "+
				"        λn:num. "+
				"            site_cech_refinement(field_etale_site(M, K), "+
				"                «units», "+
				"                {field_etale_morphism(L, E, λx:A. x)}, "+
				"                λg:morphism_triple(set(A), A → A). (f, h)), "+
				"        1))",
			By(
				coverComplex,
				refined[0],
				cochain_complex.CohomologyModuleDef,
				cochain_complex.CohomologyMapHom.Read(sComplex).At(
					coverCech,
					a.TermAs[Fun2[Nat, cechCochain, cechCochain]](
						"λn:num. "+
							"    site_cech_refinement(field_etale_site(M, K), "+
							"        «units», "+
							"        {field_etale_morphism(L, E, λx:A. x)}, "+
							"        λg:morphism_triple(set(A), A → A). (f, h))"),
					one)))
		zeroClass := a.Have(
			"the zero class of S is a class",
			"coboundaries(«cech»(S), 1) ∈ cohomology(«cech»(S), 1)",
			By(
				cochain_complex.CohomologyClassCarrier.At(sCech, one),
				group.OneIn.Read(module.AddGroupOn.Read(module_homomorphism.HomSource.Read(linear)))))
		coverClasses := a.Have(
			"the cover by L has the zero class alone in degree one",
			"cohomology(«cech»({field_etale_morphism(L, E, λx:A. x)}), 1) = "+
				"{coboundaries(«cech»({field_etale_morphism(L, E, λx:A. x)}), 1)}",
			By(coverExact, cochain_complex.CohomologyTrivialIffExact.Read(coverComplex).At(one)))
		images := a.Have(
			"so refinement carries every class of S to the zero class of the cover",
			Statement{
				Binders: "∀Y:set( " +
					"        prod(num, num → prod(morphism_triple(set(A), A → A), morphism_triple(set(A), A → A))) → " +
					"        A).",
				Hypotheses: []string{"Y ∈ cohomology(«cech»(S), 1)"},
				Conclusion: "cohomology_map(«cech»({field_etale_morphism(L, E, λx:A. x)}), " +
					"    λn:num. " +
					"        site_cech_refinement(field_etale_site(M, K), " +
					"            «units», " +
					"            {field_etale_morphism(L, E, λx:A. x)}, " +
					"            λg:morphism_triple(set(A), A → A). (f, h)), " +
					"    1, " +
					"    Y) = " +
					"coboundaries(«cech»({field_etale_morphism(L, E, λx:A. x)}), 1)",
			},
			Derive(func(b *Argument) {
				Y := b.FixAs[Set[cechCochain]]("Y")
				member := b.Assume()
				class := b.Have(
					"Y is an element of the first cohomology module of S",
					"Y ∈ cohomology_module(«cech»(S), 1).carrier",
					By(member, cochain_complex.CohomologyClassCarrier.At(sCech, one)))
				image := b.Have(
					"its image is an element of that of the cover, a class of the cover",
					"cohomology_map(«cech»({field_etale_morphism(L, E, λx:A. x)}), "+
						"    λn:num. "+
						"        site_cech_refinement(field_etale_site(M, K), "+
						"            «units», "+
						"            {field_etale_morphism(L, E, λx:A. x)}, "+
						"            λg:morphism_triple(set(A), A → A). (f, h)), "+
						"    1, "+
						"    Y) ∈ "+
						"cohomology(«cech»({field_etale_morphism(L, E, λx:A. x)}), 1)",
					By(
						cochain_complex.CohomologyClassCarrier.At(coverCech, one),
						module_homomorphism.HomIn.Read(linear).At(b.MemberOf[on.Any](Y, class))))
				b.Show(
					"the cover has the zero class alone",
					By(image, coverClasses, set_basic.InSing))
			}))
		oneToOne := a.Simplified(injective, Fwd(functions.InjectiveOnDef))
		zero := a.TermAs[Set[cechCochain]]("coboundaries(«cech»(S), 1)")
		onlyZero := a.Have(
			"a class of S has the image of the zero class, so it is the zero class",
			Statement{
				Binders: "∀Y:set( " +
					"        prod(num, num → prod(morphism_triple(set(A), A → A), morphism_triple(set(A), A → A))) → " +
					"        A).",
				Hypotheses: []string{"Y ∈ cohomology(«cech»(S), 1)"},
				Conclusion: "Y = coboundaries(«cech»(S), 1)",
			},
			Derive(func(b *Argument) {
				Y := b.FixAs[Set[cechCochain]]("Y")
				member := b.Assume()
				b.Show(
					"refinement is one-to-one on the classes of S",
					By(member, zeroClass, images.At(Y), images.At(zero), oneToOne.At(Y, zero)))
			}))
		classes := a.Have(
			"so S has the zero class alone in degree one",
			"cohomology(«cech»(S), 1) = {coboundaries(«cech»(S), 1)}",
			BySets(onlyZero, zeroClass))
		a.Show(
			"one class in degree one means every cocycle is a coboundary",
			By(classes, cochain_complex.CohomologyTrivialIffExact.Read(sComplex).At(one)))
	}),
})}
