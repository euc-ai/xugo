// units_acyclic.go — the units on the étale site of a quasi-algebraically
// closed field have no Čech cohomology in positive degrees.

package field_etale_cohomology

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/galois_cohomology"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/quasi_closed_field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/separable_closure"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/chain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/group_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/category/category"
	"github.com/euc-ai/xugo/library/proofs/category/site/cech/cech_complex"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_complex"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_germ_families"
	"github.com/euc-ai/xugo/library/proofs/category/site/sheaf_cech_comparison"
	"github.com/euc-ai/xugo/library/proofs/category/site/sheaf_cohomology"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/category/site/site_points"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/field_etale_site"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// FieldUnitsAcyclic — over a quasi-algebraically closed field K the units on
// its étale site have no Čech cohomology in positive degrees on any covering
// family. Every object E is finite over K, so quasi-algebraically closed
// (QuasiClosedFiniteExtension), and the units of its separable closure, the
// separable closure of K, have no Galois cohomology over E in positive degrees
// (MultiplicativeGaloisCohomologyVanishes). The stalk of the units is that
// Galois module (FieldUnitsStalk), so it has none either
// (GaloisCohomologyIsomorphism), and neither has the sheaf over E
// (FieldSiteCohomology). The overlaps of a covering family decompose into
// components over objects (the coverage is decomposable), so its Čech
// cohomology is the cohomology of the sheaf (LerayAcyclicCover), which
// vanishes.
var FieldUnitsAcyclic = fieldUnitsAcyclicThm{family.Add(registry.ProofEntry{
	Name: "FieldUnitsAcyclic",
	Key:  "prop_5b052cc962787c71",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). ∀K:set(A).",
		Hypotheses: []string{
			"algebraically_closed_field(M)",
			"subfield(M, K)",
			"quasi_closed_field(restrict_field(M, K))",
		},
		Conclusion: "cech_acyclic(int_ring, " +
			"    field_etale_site(M, K), " +
			"    field_etale_coverage(M, K), " +
			"    «units», " +
			"    λg:morphism_triple(set(A), A → A). g.map)",
		Abbrev: Abbrev{
			// The multiplicative group of an object, as a module over the integers.
			{Name: "units", Text: "λE:set(A). group_integer_module(field_units(restrict_field(M, E)))"},
			// The stalk of the units at the point of the site, and the value of a germ there.
			{Name: "stalk", Text: "site_stalk(field_etale_site(M, K), " +
				"    field_etale_lifts(M, K), " +
				"    field_etale_push, " +
				"    «units», " +
				"    λg:morphism_triple(set(A), A → A). g.map)"},
			{Name: "germValue", Text: "λγ:set(prod(set(A), prod(A → A, A))). " +
				"εu:A. " +
				"∃V:set(A). " +
				"∃y:(A → A). " +
				"∃t:A. " +
				"    (V, y, t) ∈ γ ∧ y(t) = u"},
			// The Galois cochains over E of the stalk, and of the units of the separable closure of E.
			{Name: "stalkCochains", Text: "λE:set(A). " +
				"    galois_cochain_complex(int_ring, M, E, «stalk», site_stalk_action(field_etale_lift_action))"},
			{Name: "unitsCochains", Text: "λE:set(A). " +
				"    galois_cochain_complex(int_ring, M, E, «units»(separable_closure(M, E)), permutation_map)"},
			// The complex of sections over E of the Godement resolution of the units along the point.
			{Name: "godement", Text: "λE:set(A). " +
				"    godement_complex(int_ring, " +
				"        field_etale_site(M, K), " +
				"        {0}, " +
				"        λi:num. field_etale_lifts(M, K), " +
				"        λi:num. field_etale_push, " +
				"        «units», " +
				"        λg:morphism_triple(set(A), A → A). g.map, " +
				"        E)"},
			// The Čech complex of the units on a family S.
			{Name: "cech", Text: "λS:set(morphism_triple(set(A), A → A)). " +
				"    site_cech_complex(int_ring, " +
				"        field_etale_site(M, K), " +
				"        «units», " +
				"        λg:morphism_triple(set(A), A → A). g.map, " +
				"        S)"},
		},
	}, func(a *Argument, M field.FieldFact[on.M], K *Expr[Set[A]], closed, base, quasiClosed Fact) {
		type galoisTuple = Fun[Nat, Permutation[A]]
		type godementTree = Fun[Prod[Nat, Fun[Nat, Prod[Nat, Fun[A, A]]]], unitsGerm]
		ambient := a.TermAs[FieldOps[A]]("M")
		intRing := a.TermAs[RingOps[Int]]("int_ring")
		etale := a.TermAs[category.CategoryOps[Set[A], fieldEtaleArrow]]("field_etale_site(M, K)")
		coverage := a.TermAs[Fun2[Set[A], Set[fieldEtaleArrow], Bool]]("field_etale_coverage(M, K)")
		points := a.TermAs[Set[Nat]]("{0}")
		lifts := a.TermAs[Fun3[Nat, Set[A], Fun[A, A], Bool]]("λi:num. field_etale_lifts(M, K)")
		pushes := a.TermAs[Fun3[Nat, fieldEtaleArrow, Fun[A, A], Fun[A, A]]]("λi:num. field_etale_push")
		units := a.TermAs[Fun[Set[A], ModuleOps[Int, A]]]("«units»")
		restriction := a.TermAs[Fun2[fieldEtaleArrow, A, A]]("λg:morphism_triple(set(A), A → A). g.map")
		stalk := a.TermAs[ModuleOps[Int, Set[unitsGerm]]]("«stalk»")
		action := a.TermAs[Fun2[Permutation[A], Set[unitsGerm], Set[unitsGerm]]](
			"site_stalk_action(field_etale_lift_action)")
		permutations := a.TermAs[Fun2[Permutation[A], A, A]]("permutation_map")
		value := a.TermAs[Fun[Set[unitsGerm], A]]("«germValue»")
		sheaf := a.Have(
			"the units are a sheaf of modules over the integers",
			"module_site_sheaf(int_ring, "+
				"    field_etale_site(M, K), "+
				"    field_etale_coverage(M, K), "+
				"    «units», "+
				"    λg:morphism_triple(set(A), A → A). g.map)",
			By(M, closed, base, At(FieldUnitsSheaf, ambient, K)))
		presheaf := site.ModuleSheafPresheaf.Read(sheaf).AsFact()
		siteParts := a.Conjuncts(
			GroupPremises(closed, base, field_etale_site.FieldEtaleSite.Read(M).At(K)),
			"the coverage decomposes its overlaps",
			"the components of an overlap live over composites",
			"the embeddings into M are a point",
			"any nonempty family of copies of the point is conservative")
		nonempty := a.Have(
			"{0} is not empty",
			"¬({0} = ∅)",
			BySets())
		conservative := a.Have(
			"one copy of the point, indexed by {0}, is conservative",
			"conservative_points(field_etale_site(M, K), "+
				"    field_etale_coverage(M, K), "+
				"    {0}, "+
				"    λi:num. field_etale_lifts(M, K), "+
				"    λi:num. field_etale_push)",
			By(siteParts[2], nonempty, field_etale_site.FieldEtaleConservative.Read(M).At(K, points)))
		covers := cech_complex.DecomposableCoverageCoverage.Read(siteParts[0])
		pointed := a.Have(
			"each copy is a point",
			Statement{
				Binders:    "∀i:num.",
				Hypotheses: []string{"i ∈ {0}"},
				Conclusion: "site_point(field_etale_site(M, K), " +
					"    field_etale_coverage(M, K), " +
					"    field_etale_lifts(M, K), " +
					"    field_etale_push)",
			},
			By(conservative, site_points.ConservativePointsArePoints))
		godementComplexes := a.Have(
			"over every object the Godement cochains form a complex",
			"∀E:set(A). E ∈ field_etale_site(M, K).objects ⇒ cochain_complex(int_ring, «godement»(E))",
			By(covers, pointed, presheaf, godement_complex.GodementComplexes))
		godementExact := a.Have(
			"over every object the Godement complex of the units is exact in positive degrees",
			Statement{
				Binders:    "∀E:set(A). ∀n:num.",
				Hypotheses: []string{"E ∈ field_etale_site(M, K).objects", "0 < n"},
				Conclusion: "cocycles(«godement»(E), n) = coboundaries(«godement»(E), n)",
			},
			Derive(func(b *Argument) {
				E := b.FixAs[Set[A]]("E")
				n := b.FixAs[Nat]("n")
				given := b.Conjuncts(
					b.Assume(),
					"E is an object",
					"n is positive")
				object := b.Conjuncts(
					b.Simplified(given[0], Fwd(field_etale_site.FieldEtaleObjectIff)),
					"E is a subfield of M",
					"E contains K",
					"E is finite over K",
					"E is separable over K")
				closureE := b.TermAs[Set[A]]("separable_closure(M, E)")
				closureUnits := b.TermAs[ModuleOps[Int, A]]("«units»(separable_closure(M, E))")
				stalkQ := b.TermAs[chain_complex.ComplexOps[Int, Fun[galoisTuple, Set[unitsGerm]]]](
					"«stalkCochains»(E)")
				unitsQ := b.TermAs[chain_complex.ComplexOps[Int, Fun[galoisTuple, A]]]("«unitsCochains»(E)")
				godementQ := b.TermAs[chain_complex.ComplexOps[Int, Fun[Nat, Set[godementTree]]]]("«godement»(E)")
				quasi := b.Have(
					"E is quasi-algebraically closed, as a finite extension of K",
					"quasi_closed_field(restrict_field(M, E))",
					By(
						base,
						object[0],
						object[1],
						object[2],
						quasiClosed,
						quasi_closed_field.QuasiClosedFiniteExtension.Read(M).At(K, E)))
				within := b.Have(
					"E lies in the separable closure of K",
					"E ⊆ separable_closure(M, K)",
					BySets(
						object[0],
						object[3],
						field.SubfieldSubset.At(ambient, E),
						separable_closure.SeparableClosureDef.At(ambient, K)))
				sameClosure := b.Have(
					"so E has the separable closure of K",
					"separable_closure(M, E) = separable_closure(M, K)",
					By(
						closed,
						base,
						object[0],
						object[1],
						within,
						separable_closure.SeparableClosureIntermediate.Read(M).At(K, E)))
				unitsExact := b.Have(
					"the units of the separable closure have no Galois cohomology over E in degree n",
					"cocycles(«unitsCochains»(E), n) = coboundaries(«unitsCochains»(E), n)",
					By(
						closed,
						object[0],
						quasi,
						given[1],
						galois_cohomology.MultiplicativeGaloisCohomologyVanishes.Read(M).At(E, n)))
				stalkParts := b.Conjuncts(
					GroupPremises(M, closed, base, At(FieldUnitsStalk, ambient, K)),
					"evaluation is an isomorphism onto the units of the separable closure",
					"and moves with the lifts")
				stalkModule := b.Have(
					"the stalk is a module over the absolute Galois group of E",
					"group_module(int_ring, "+
						"    galois_group(M, E, separable_closure(M, E)), "+
						"    «stalk», "+
						"    site_stalk_action(field_etale_lift_action))",
					By(
						closed,
						base,
						presheaf,
						given[0],
						fieldEtaleStalkGroupModule.Read(M).At(K, intRing, units, restriction, E)))
				closureSubfield := b.Have(
					"the separable closure of E is a subfield of M",
					"subfield(M, separable_closure(M, E))",
					By(closed, object[0], separable_closure.SeparableClosureSubfield.Read(M).At(E)))
				unitsModule := b.Have(
					"so are the units of its separable closure",
					"group_module(int_ring, "+
						"    galois_group(M, E, separable_closure(M, E)), "+
						"    «units»(separable_closure(M, E)), "+
						"    permutation_map)",
					By(closureSubfield, galois_cohomology.UnitsGaloisModule.Read(M).At(E, closureE)))
				isomorphism := b.Have(
					"evaluation is an isomorphism onto the units of the separable closure of E",
					"module_isomorphism(int_ring, «stalk», «units»(separable_closure(M, E)), «germValue»)",
					By(stalkParts[0], sameClosure))
				linear := b.Conjuncts(
					b.Unfolded(isomorphism, module_homomorphism.ModuleIsomorphismDef),
					"evaluation is linear",
					"one-to-one",
					"and onto")[0]
				equivariant := b.Have(
					"evaluation is an isomorphism of modules over the Galois group",
					"group_module_homomorphism(int_ring, "+
						"    galois_group(M, E, separable_closure(M, E)), "+
						"    «stalk», "+
						"    site_stalk_action(field_etale_lift_action), "+
						"    «units»(separable_closure(M, E)), "+
						"    permutation_map, "+
						"    «germValue»)",
					Unfold(group_module.GroupModuleHomomorphismDef),
					By(stalkModule, unitsModule, linear, sameClosure, stalkParts[1]))
				galoisIsomorphic := b.Have(
					"so the stalk and the units have isomorphic Galois cohomology",
					"module_isomorphic(int_ring, "+
						"    cohomology_module(«stalkCochains»(E), n), "+
						"    cohomology_module(«unitsCochains»(E), n))",
					By(
						closed,
						object[0],
						equivariant,
						isomorphism,
						galois_cohomology.GaloisCohomologyDef.At(intRing, ambient, E, stalk, action, n),
						galois_cohomology.GaloisCohomologyDef.At(intRing, ambient, E, closureUnits, permutations, n),
						galois_cohomology.GaloisCohomologyIsomorphism.Read(M).At(
							E, intRing, stalk, action, closureUnits, permutations, value, n),
						module_homomorphism.IsomorphicOfIsomorphism))
				stalkComplex := b.Have(
					"the Galois cochains of the stalk form a complex",
					"cochain_complex(int_ring, «stalkCochains»(E))",
					By(
						closed,
						object[0],
						stalkModule,
						galois_cohomology.GaloisCochainComplex.Read(M).At(E, intRing, stalk, action)))
				unitsComplex := b.Have(
					"and so do those of the units",
					"cochain_complex(int_ring, «unitsCochains»(E))",
					By(
						closed,
						object[0],
						unitsModule,
						galois_cohomology.GaloisCochainComplex.Read(M).At(E, intRing, closureUnits, permutations)))
				stalkExact := b.Have(
					"so the stalk has no Galois cohomology over E in degree n",
					"cocycles(«stalkCochains»(E), n) = coboundaries(«stalkCochains»(E), n)",
					By(
						stalkComplex,
						unitsComplex,
						galoisIsomorphic,
						unitsExact,
						b.Unfolded(
							GroupPremises(
								stalkComplex,
								unitsComplex,
								galoisIsomorphic,
								At(cochain_complex.IsomorphicCohomologyExact, intRing, stalkQ, unitsQ, n)),
							cochain_complex.CochainExactAtDef)))
				siteIsomorphic := b.Conjuncts(
					GroupPremises(
						closed,
						base,
						sheaf,
						nonempty,
						given[0],
						FieldSiteCohomology.Read(M).At(K, intRing, units, restriction, points, E, n)),
					"the stalk is a Galois module",
					"the cohomology of the sheaf over E is the Galois cohomology of the stalk")[1]
				b.Show(
					"hence the sheaf has no cohomology over E in degree n",
					By(
						siteIsomorphic,
						stalkExact,
						stalkComplex,
						given[0],
						godementComplexes,
						sheaf_cohomology.SheafCohomologyDef.At(
							intRing, etale, points, lifts, pushes, units, restriction, E, n),
						galois_cohomology.GaloisCohomologyDef.At(intRing, ambient, E, stalk, action, n),
						At(cochain_complex.IsomorphicCohomologyExact, intRing, godementQ, stalkQ, n),
						cochain_complex.CochainExactAtDef.At(godementQ, n),
						cochain_complex.CochainExactAtDef.At(stalkQ, n)))
			}))
		a.Show(
			"the Čech cohomology of a covering family is that of the sheaf, which vanishes in positive degrees",
			Unfold(godement_germ_families.CechAcyclicDef),
			Derive(func(b *Argument) {
				U := b.FixAs[Set[A]]("U")
				S := b.FixAs[Set[fieldEtaleArrow]]("S")
				n := b.FixAs[Nat]("n")
				given := b.Conjuncts(
					b.Assume(),
					"U is an object",
					"S covers U",
					"n is positive")
				cechQ := b.TermAs[chain_complex.ComplexOps[Int, Fun[fieldEtaleOverlap, A]]]("«cech»(S)")
				godementQ := b.TermAs[chain_complex.ComplexOps[Int, Fun[Nat, Set[godementTree]]]]("«godement»(U)")
				overlaps := b.Have(
					"in each degree the overlaps of S decompose into components "+
						"over which the Godement complex is exact in positive degrees",
					"∀q:num. "+
						"∃N:set(prod(num, num → prod(morphism_triple(set(A), A → A), morphism_triple(set(A), A → A)))). "+
						"    overlap_decomposition(field_etale_site(M, K), S, q, N) ∧ "+
						"    (∀t:prod(num, num → prod(morphism_triple(set(A), A → A), morphism_triple(set(A), A → A))). "+
						"    ∀m:num. "+
						"        t ∈ N ∧ 0 < m ⇒ "+
						"        cocycles(«godement»(overlap_source(field_etale_site(M, K), t)), m) = "+
						"        coboundaries(«godement»(overlap_source(field_etale_site(M, K), t)), m))",
					Derive(func(c *Argument) {
						c.FixAs[Nat]("q")
						N, decomposition := c.ObtainAs[Set[fieldEtaleOverlap]](
							"the overlaps of S of degree q decompose into components, the coverage being decomposable",
							"∃N:set(prod(num, num → prod(morphism_triple(set(A), A → A), morphism_triple(set(A), A → A)))). "+
								"    overlap_decomposition(field_etale_site(M, K), S, q, N)",
							By(siteParts[0], given[0], given[1], cech_complex.DecomposableCoverageDef.At(etale, coverage)))
						within := c.Conjuncts(
							c.Unfolded(decomposition, cech_complex.OverlapDecompositionDef),
							"the components are overlap tuples of degree q",
							"and every overlap tuple factors through exactly one of them")[0]
						c.Take(N)
						c.Show(
							"each component, an overlap tuple, lies over an object, where the Godement complex is exact",
							By(
								decomposition,
								c.Unfolded(within, set_basic.SubsetDef),
								field_etale_site.FieldEtaleCategory.Read(M).At(K),
								godementExact,
								cech_complex.OverlapSourceObject))
					}))
				leray := b.Have(
					"so the Čech cohomology of S is the cohomology of the sheaf over U",
					"module_isomorphic(int_ring, cohomology_module(«cech»(S), n), cohomology_module(«godement»(U), n))",
					By(
						siteParts[0],
						conservative,
						sheaf,
						given[0],
						given[1],
						overlaps,
						sheaf_cohomology.SheafCohomologyDef.At(
							intRing, etale, points, lifts, pushes, units, restriction, U, n),
						module_homomorphism.IsomorphicOfIsomorphism,
						At(
							sheaf_cech_comparison.LerayAcyclicCover,
							intRing,
							etale,
							coverage,
							points,
							lifts,
							pushes,
							units,
							restriction,
							U,
							S,
							n)))
				members := b.Have(
					"the members of S are morphisms of the site",
					"S ⊆ field_etale_site(M, K).morphisms",
					BySets(given[1], At(field_etale_site.FieldEtaleCoverArrow, ambient, K, U, S)))
				cechComplex := b.Have(
					"the Čech cochains of S form a complex",
					"cochain_complex(int_ring, «cech»(S))",
					By(presheaf, members, At(cech_complex.SiteCechComplex, intRing, etale, units, restriction, S)))
				b.Show(
					"the sheaf has no cohomology over U in degree n, so neither has S",
					By(
						cechComplex,
						given[0],
						given[2],
						godementComplexes,
						leray,
						godementExact,
						b.Unfolded(
							At(cochain_complex.IsomorphicCohomologyExact, intRing, cechQ, godementQ, n),
							cochain_complex.CochainExactAtDef)))
			}))
	}),
})}
