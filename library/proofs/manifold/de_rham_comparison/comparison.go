package de_rham_comparison

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/chain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/manifold/de_rham"
	"github.com/euc-ai/xugo/library/proofs/manifold/de_rham_sheaf"
	"github.com/euc-ai/xugo/library/proofs/manifold/singular_sheaf"
	"github.com/euc-ai/xugo/library/proofs/manifold/smooth_manifold"
	"github.com/euc-ai/xugo/library/proofs/manifold/smooth_singular"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/simplicial/simplicial_set"
	"github.com/euc-ai/xugo/library/proofs/simplicial/singular_cohomology"
	"github.com/euc-ai/xugo/library/proofs/simplicial/singular_set"
	"github.com/euc-ai/xugo/library/proofs/topology/topological_space"
	"github.com/euc-ai/xugo/library/registry"
)

// RestrictionCochain — restricting a singular cochain to the smooth singular
// simplices is a cochain map: the smooth singular simplices are a simplicial
// subset of the singular ones (SmoothSingularSet), and restriction to a
// simplicial subset is a cochain map (RestrictionCochainMap).
var RestrictionCochain = restrictionCochainThm{family.Add(registry.ProofEntry{
	Name: "RestrictionCochain",
	Key:  "prop_effa1c55ab28111e",
	Reading: "No manifold hypothesis: where M is no manifold there are no smooth " +
		"simplices, and restriction to the empty simplicial subset is the zero cochain map.",
	Build: family.Theorem(
		Statement{
			Binders: "∀M:manifold_ops(A).",
			Conclusion: "cochain_map(real_ring, " +
				"    singular_cochain_complex(M.topology), " +
				"    singular_cochain_complex_of(smooth_singular_set(M)), " +
				"    singular_cochain_restriction(smooth_singular_set(M)))",
		},
		func(
			a *Argument,
			M *Expr[smooth_manifold.ManifoldOps[A]],
		) {
			a.Show(
				"the smooth singular simplices are a simplicial subset of the "+
					"singular ones, and restriction to a simplicial subset is a cochain map",
				By(
					Normalized,
					smooth_singular.SmoothSingularSet.At(M),
					singular_cohomology.ComplexDef,
					singular_cohomology.RestrictionCochainMap.At(
						a.TermAs[simplicial_set.SimplicialOps[Fun[Fun[Nat, Real], A]]]("singular_set(M.topology)"),
						a.TermAs[simplicial_set.SimplicialOps[Fun[Fun[Nat, Real], A]]]("smooth_singular_set(M)"))))
		}),
})}

// ComparisonHomomorphisms — integration of forms over the smooth singular
// simplices, and restriction of singular cochains to them, induce linear maps
// on cohomology: the de Rham forms, the singular cochains and the smooth
// singular cochains are cochain complexes, the two maps are cochain maps into
// the last, and a cochain map induces a homomorphism of the cohomology
// modules.
var ComparisonHomomorphisms = comparisonHomomorphismsThm{family.Add(registry.ProofEntry{
	Name: "ComparisonHomomorphisms",
	Key:  "prop_e928616c4cb1cff5",
	Build: family.Theorem(
		Statement{
			Binders: "∀M:smooth_manifold_on(A). ∀k:num.",
			Conclusion: "module_homomorphism(real_ring, " +
				"    de_rham_cohomology_module(M, k), " +
				"    smooth_singular_cohomology_module(M, k), " +
				"    de_rham_integration_class(M, k)) ∧ " +
				"module_homomorphism(real_ring, " +
				"    cohomology_module(singular_cochain_complex(M.topology), k), " +
				"    smooth_singular_cohomology_module(M, k), " +
				"    singular_cohomology_restriction(smooth_singular_set(M), k))",
		},
		func(
			a *Argument,
			manifold Fact,
			k *Expr[Nat],
		) {
			M := a.TermAs[smooth_manifold.ManifoldOps[A]]("M")
			singularSet := a.Have(
				"the singular simplices of M.topology form a simplicial set",
				"simplicial_set(singular_set(M.topology))",
				By(singular_set.SingularSimplicialSet))
			forms := a.Have(
				"the de Rham forms of the manifold are a cochain complex",
				"cochain_complex(real_ring, de_rham_complex(M))",
				By(manifold, de_rham.Complex))
			smooth := a.Have(
				"so are the cochains on the smooth singular simplices, a simplicial set",
				"cochain_complex(real_ring, singular_cochain_complex_of(smooth_singular_set(M)))",
				By(smooth_singular.SmoothSingularSimplicial.At(M), singular_cohomology.CochainComplex))
			singular := a.Have(
				"and the singular cochains of M.topology, on the simplicial set of its singular simplices",
				"cochain_complex(real_ring, singular_cochain_complex(M.topology))",
				By(
					singularSet,
					singular_cohomology.CochainComplex.At(
						a.TermAs[simplicial_set.SimplicialOps[Fun[Fun[Nat, Real], A]]]("singular_set(M.topology)")),
					singular_cohomology.ComplexDef))
			type Form = Fun3[Prod[Set[A], Fun2[A, Nat, Real]], Fun[Nat, Real], Fun2[Nat, Nat, Real], Real]
			type Cochain = Fun[Fun[Fun[Nat, Real], A], Real]
			smoothCochains := a.TermAs[chain_complex.ComplexOps[Real, Cochain]](
				"singular_cochain_complex_of(smooth_singular_set(M))")
			integration := a.Have(
				"integration, a cochain map into the smooth singular "+
					"cochains, induces a homomorphism on cohomology",
				"module_homomorphism(real_ring, "+
					"    de_rham_cohomology_module(M, k), "+
					"    smooth_singular_cohomology_module(M, k), "+
					"    de_rham_integration_class(M, k))",
				Simp(
					Fwd(de_rham.CohomologyModuleDef),
					Fwd(smooth_singular.CohomologyModuleDef),
					Fwd(smooth_singular.IntegrationClassDef)),
				By(
					smooth,
					manifold,
					cochain_complex.CohomologyMapHom.Read(forms).At(
						smoothCochains,
						a.TermAs[Fun2[Nat, Form, Cochain]]("de_rham_integration_cochain(M)"),
						k),
					smooth_singular.IntegrationCochain))
			restriction := a.Have(
				"and so does restriction of the singular cochains "+
					"to the smooth simplices, another such cochain map",
				"module_homomorphism(real_ring, "+
					"    cohomology_module(singular_cochain_complex(M.topology), k), "+
					"    smooth_singular_cohomology_module(M, k), "+
					"    singular_cohomology_restriction(smooth_singular_set(M), k))",
				Simp(Fwd(smooth_singular.CohomologyModuleDef), Fwd(singular_cohomology.CohomologyRestrictionDef)),
				By(
					smooth,
					cochain_complex.CohomologyMapHom.Read(singular).At(
						smoothCochains,
						a.TermAs[Fun2[Nat, Cochain, Cochain]](
							"singular_cochain_restriction(smooth_singular_set(M))"),
						k),
					RestrictionCochain))
			a.Show(
				"so both comparison maps are homomorphisms of the cohomology modules",
				By(integration, restriction))
		}),
})}

// DeRhamComparisonIsomorphisms — on a smooth manifold, the integration class I
// is an isomorphism of the de Rham cohomology onto the smooth singular
// cohomology, and the restriction r to the smooth simplices is one of the
// continuous singular cohomology onto it. On the whole space, where the open
// submanifold has the manifold's points, smooth simplices, integration and de
// Rham cohomology, the comparison b_∞ of the smooth singular cohomology with
// the sheaf cohomology of the locally constant functions takes I(c) to α(c)
// and r(s) to β(s), α and β the de Rham and the continuous comparisons; all
// three are isomorphisms, so I and r are isomorphisms through them.
var DeRhamComparisonIsomorphisms = deRhamComparisonIsomorphismsThm{family.Add(registry.ProofEntry{
	Name: "DeRhamComparisonIsomorphisms",
	Key:  "prop_69c0f93d01edd99c",
	Build: family.Theorem(
		Statement{
			Binders: "∀M:smooth_manifold_on(A). ∀k:num.",
			Conclusion: "module_isomorphism(real_ring, " +
				"    de_rham_cohomology_module(M, k), " +
				"    smooth_singular_cohomology_module(M, k), " +
				"    de_rham_integration_class(M, k)) ∧ " +
				"module_isomorphism(real_ring, " +
				"    cohomology_module(singular_cochain_complex(M.topology), k), " +
				"    smooth_singular_cohomology_module(M, k), " +
				"    singular_cohomology_restriction(smooth_singular_set(M), k))",
		},
		func(
			a *Argument,
			manifold Fact,
			k *Expr[Nat],
		) {
			type form = Fun3[Prod[Set[A], Fun2[A, Nat, Real]], Fun[Nat, Real], Fun2[Nat, Nat, Real], Real]
			type cochain = Fun[Fun[Fun[Nat, Real], A], Real]
			type sheafClass = Set[Fun[Nat, Set[Fun[Prod[Nat, Fun[Nat, Prod[A, Bool]]], Prod[Set[A], Prod[Bool, Fun[A, Real]]]]]]]
			M := a.TermAs[smooth_manifold.ManifoldOps[A]]("M")
			T := a.TermAs[Set[Set[A]]]("M.topology")
			whole := a.TermAs[Set[A]]("⋃M.topology")
			unionOpen := a.Have(
				"the whole space is open",
				"⋃M.topology ∈ M.topology",
				By(smooth_manifold.SmoothManifoldTopology.Read(manifold), topological_space.SpaceOpen.At(T)))
			same := a.Conjuncts(
				GroupPremises(manifold, smooth_singular.WholeOpenSubmanifold.At(M)),
				"the open submanifold on ⋃M.topology has the manifold's smooth singular set",
				"and in each degree integrates each form and each de Rham class as the manifold does")
			integrations := a.Conjuncts(
				same[1].At(k),
				"so in degree k it integrates each form of the manifold as the manifold does",
				"and takes each de Rham class to the manifold's integration class")
			deRham := a.Have(
				"and it has the manifold's de Rham cohomology, its de Rham complex, "+
					"the de Rham sheaf over ⋃M.topology, being the manifold's own",
				"«deRham»(⋃M.topology, k) = de_rham_cohomology_module(M, k)",
				By(
					manifold,
					de_rham_sheaf.DifferentialFormSheafComplex.At(M),
					de_rham_sheaf.DeRhamSheafDef,
					de_rham.CohomologyModuleDef))

			αIso := a.Have(
				"the de Rham comparison α is an isomorphism of the de Rham cohomology onto the sheaf cohomology",
				"module_isomorphism(real_ring, "+
					"    de_rham_cohomology_module(M, k), "+
					"    «sheafCohomology»(⋃M.topology, k), "+
					"    «α»(⋃M.topology, k))",
				By(manifold, unionOpen, deRham, de_rham_sheaf.DeRhamSheafTheorem.At(M, whole, k)))
			continuousSet := a.TermAs[simplicial_set.SimplicialOps[Fun[Fun[Nat, Real], A]]](
				"singular_set(M.topology)")
			βIso := a.Have(
				"the continuous comparison β is one of the continuous singular "+
					"cohomology, the space being its own subspace on ⋃M.topology",
				"module_isomorphism(real_ring, "+
					"    cohomology_module(singular_cochain_complex(M.topology), k), "+
					"    «sheafCohomology»(⋃M.topology, k), "+
					"    «β»(⋃M.topology, k))",
				By(
					manifold,
					unionOpen,
					topological_space.SubtopologySelf.At(T),
					singular_cohomology.SubspaceComplex.At(T, whole),
					singular_sheaf.SingularSheafComparison.At(M, continuousSet, whole, k)))
			smoothSet := a.TermAs[simplicial_set.SimplicialOps[Fun[Fun[Nat, Real], A]]](
				"smooth_singular_set(M)")
			bInfinityIso := a.Have(
				"and b_∞ is one of the smooth singular cohomology, restricting the "+
					"smooth simplices, singular ones all, to ⋃M.topology keeping them all",
				"module_isomorphism(real_ring, "+
					"    smooth_singular_cohomology_module(M, k), "+
					"    «sheafCohomology»(⋃M.topology, k), "+
					"    «b_∞»(⋃M.topology, k))",
				By(
					manifold,
					unionOpen,
					smooth_singular.SmoothSimplexSingular,
					singular_cohomology.RestrictedSetWhole.At(T, smoothSet),
					smooth_singular.CohomologyModuleDef,
					singular_sheaf.SingularSheafComparison.At(M, smoothSet, whole, k)))

			triangle := a.Conjuncts(
				GroupPremises(manifold, unionOpen, SheafIntegrationTriangle.At(M, whole, k)),
				"b_∞ takes the open submanifold's integration class of a de Rham class c to α(c)",
				"and the open submanifold's restriction of a continuous class s to β(s)")
			homomorphisms := a.Conjuncts(
				GroupPremises(manifold, ComparisonHomomorphisms.At(M, k)),
				"I is a homomorphism, so carries de Rham classes into the smooth classes",
				"and so is r, carrying continuous classes into them")
			integrationTriangle := a.Have(
				"I carries a de Rham class c into the smooth classes, where b_∞ reads I(c) as α reads c",
				Statement{
					Binders:    "∀c:set(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real).",
					Hypotheses: []string{"c ∈ de_rham_cohomology_module(M, k).carrier"},
					Conclusion: "de_rham_integration_class(M, k, c) ∈ " +
						"smooth_singular_cohomology_module(M, k).carrier ∧ " +
						"singular_sheaf_comparison(M.topology, " +
						"    smooth_singular_set(M), " +
						"    ⋃M.topology, " +
						"    k, " +
						"    de_rham_integration_class(M, k, c)) = " +
						"«α»(⋃M.topology, k, c)",
				},
				Derive(func(b *Argument) {
					c := b.FixAs[Set[form]]("c")
					class := b.Assume()
					onSubmanifold := b.Have(
						"c is a de Rham class of the open submanifold on ⋃M.topology",
						"c ∈ «deRham»(⋃M.topology, k).carrier",
						By(Normalized, deRham, class))
					b.Show(
						"the triangle at c, its integration class the manifold's",
						By(
							class,
							onSubmanifold,
							triangle[0].At(c),
							integrations[1].At(c),
							module_homomorphism.HomIn.Read(homomorphisms[0])))
				}))
			restrictionTriangle := a.Have(
				"r carries a continuous class s into the smooth classes, where b_∞ reads r(s) as β reads s",
				Statement{
					Binders:    "∀s:set(((num → real) → A) → real).",
					Hypotheses: []string{"s ∈ cohomology_module(singular_cochain_complex(M.topology), k).carrier"},
					Conclusion: "singular_cohomology_restriction(smooth_singular_set(M), k, s) ∈ " +
						"smooth_singular_cohomology_module(M, k).carrier ∧ " +
						"singular_sheaf_comparison(M.topology, " +
						"    smooth_singular_set(M), " +
						"    ⋃M.topology, " +
						"    k, " +
						"    singular_cohomology_restriction(smooth_singular_set(M), k, s)) = " +
						"«β»(⋃M.topology, k, s)",
				},
				Derive(func(b *Argument) {
					s := b.FixAs[Set[cochain]]("s")
					class := b.Assume()
					b.Show(
						"the triangle at s, the open submanifold's smooth simplices the manifold's",
						By(
							class,
							topological_space.SubtopologySelf.At(T),
							same[0],
							triangle[1].At(s),
							module_homomorphism.HomIn.Read(homomorphisms[1])))
				}))

			realRing := a.TermAs[module_record.RingOps[Real]]("real_ring")
			deRhamClasses := a.TermAs[module_record.ModuleOps[Real, Set[form]]](
				"de_rham_cohomology_module(M, k)")
			continuousClasses := a.TermAs[module_record.ModuleOps[Real, Set[cochain]]](
				"cohomology_module(singular_cochain_complex(M.topology), k)")
			smoothClasses := a.TermAs[module_record.ModuleOps[Real, Set[cochain]]](
				"smooth_singular_cohomology_module(M, k)")
			sheafClasses := a.TermAs[module_record.ModuleOps[Real, sheafClass]](
				"«sheafCohomology»(⋃M.topology, k)")
			α := a.TermAs[Fun[Set[form], sheafClass]]("«α»(⋃M.topology, k)")
			β := a.TermAs[Fun[Set[cochain], sheafClass]]("«β»(⋃M.topology, k)")
			bInfinity := a.TermAs[Fun[Set[cochain], sheafClass]]("«b_∞»(⋃M.topology, k)")
			I := a.TermAs[Fun[Set[form], Set[cochain]]]("de_rham_integration_class(M, k)")
			r := a.TermAs[Fun[Set[cochain], Set[cochain]]](
				"singular_cohomology_restriction(smooth_singular_set(M), k)")
			IIso := a.Have(
				"so I is an isomorphism, b_∞ carrying it to α",
				"module_isomorphism(real_ring, "+
					"    de_rham_cohomology_module(M, k), "+
					"    smooth_singular_cohomology_module(M, k), "+
					"    de_rham_integration_class(M, k))",
				By(
					αIso,
					bInfinityIso,
					integrationTriangle,
					module_homomorphism.IsomorphismTriangle.At(
						realRing, deRhamClasses, smoothClasses, sheafClasses, α, bInfinity, I)))
			rIso := a.Have(
				"and r is an isomorphism, b_∞ carrying it to β",
				"module_isomorphism(real_ring, "+
					"    cohomology_module(singular_cochain_complex(M.topology), k), "+
					"    smooth_singular_cohomology_module(M, k), "+
					"    singular_cohomology_restriction(smooth_singular_set(M), k))",
				By(
					βIso,
					bInfinityIso,
					restrictionTriangle,
					module_homomorphism.IsomorphismTriangle.At(
						realRing, continuousClasses, smoothClasses, sheafClasses, β, bInfinity, r)))
			a.Show(
				"both I and r are isomorphisms",
				By(IIso, rIso))
		}),
	Reading: "No compactness, connectedness or finiteness is " +
		"asked. The empty manifold is included, every module being zero.",
})}

// DeRhamTheorem — on every smooth manifold, compact or not, the comparison map
// is an isomorphism of real vector spaces from de Rham cohomology onto real
// singular cohomology: integration I and restriction r are both isomorphisms
// onto the smooth singular cohomology, so r's inverse on the continuous classes
// is an isomorphism back, and the comparison, which is that inverse after I
// class by class, is a composite of isomorphisms.
var DeRhamTheorem = deRhamTheoremThm{family.Add(registry.ProofEntry{
	Name: "DeRhamTheorem",
	Key:  "prop_a9871e9d711478d3",
	Build: family.Theorem(
		Statement{
			Binders: "∀M:smooth_manifold_on(A). ∀k:num.",
			Conclusion: "module_isomorphism(real_ring, " +
				"    de_rham_cohomology_module(M, k), " +
				"    cohomology_module(singular_cochain_complex(M.topology), k), " +
				"    de_rham_comparison(M, k))",
			Abbrev: Abbrev{
				{Name: "r⁻¹", Text: "inverse_on( " +
					"    cohomology_module(singular_cochain_complex(M.topology), k).carrier, " +
					"    singular_cohomology_restriction(smooth_singular_set(M), k))"},
			},
		},
		func(
			a *Argument,
			manifold Fact,
			k *Expr[Nat],
		) {
			M := a.TermAs[smooth_manifold.ManifoldOps[A]]("M")
			isomorphisms := a.Conjuncts(
				GroupPremises(manifold, DeRhamComparisonIsomorphisms.At(M, k)),
				"the integration class I is an isomorphism onto the smooth singular cohomology",
				"and so is the restriction r from the continuous classes")
			inverse := a.Have(
				"so r's inverse on the continuous classes is an isomorphism back",
				"module_isomorphism(real_ring, "+
					"    smooth_singular_cohomology_module(M, k), "+
					"    cohomology_module(singular_cochain_complex(M.topology), k), "+
					"    «r⁻¹»)",
				By(isomorphisms[1], module_homomorphism.IsomorphismInverse))
			composite := a.Have(
				"and r⁻¹ after I is an isomorphism from de Rham cohomology",
				"module_isomorphism(real_ring, "+
					"    de_rham_cohomology_module(M, k), "+
					"    cohomology_module(singular_cochain_complex(M.topology), k), "+
					"    «r⁻¹» ∘ de_rham_integration_class(M, k))",
				By(isomorphisms[0], inverse, module_homomorphism.IsomorphismCompose))
			a.Show(
				"and the comparison is r⁻¹ after I at every class",
				Unfold(ComparisonDef),
				By(composite, functions.ComposeApply))
		}),
	Reading: "r is a bijection onto the smooth singular classes, " +
		"so inverse_on is its two-sided inverse on the carriers.",
})}

// RestrictionNaturality — restriction to smooth simplices commutes with
// pullback on cohomology because the two composites agree on every simplex.
var RestrictionNaturality = restrictionNaturalityThm{family.Add(registry.ProofEntry{
	Name: "RestrictionNaturality",
	Key:  "prop_4d63145647aea5c8",
	Build: family.Theorem(
		Statement{
			Binders: "∀M:manifold_ops(A). " +
				"∀N:manifold_ops(B). " +
				"∀f:(A → B). " +
				"∀k:num. " +
				"∀s:set(((num → real) → B) → real).",
			Hypotheses: []string{
				"smooth_manifold_map(M, N, f)",
				"s ∈ cohomology_module(singular_cochain_complex(N.topology), k).carrier",
			},
			Conclusion: "singular_cohomology_restriction(smooth_singular_set(M), k)( " +
				"    singular_cohomology_pullback(M.topology, f, k, s)) = " +
				"smooth_singular_cohomology_pullback(M, f, k)( " +
				"    singular_cohomology_restriction(smooth_singular_set(N), k)(s))",
			Abbrev: Abbrev{
				{Name: "smooth cochains M", Text: "singular_cochain_complex_of(smooth_singular_set(M))"},
				{Name: "smooth cochains N", Text: "singular_cochain_complex_of(smooth_singular_set(N))"},
				{Name: "pull singular", Text: "singular_cochain_pullback_of(singular_set(M.topology), f)"},
				{Name: "pull smooth", Text: "singular_cochain_pullback_of(smooth_singular_set(M), f)"},
				{Name: "pull then restrict", Text: "λq:num. λc:(((num → real) → B) → real). " +
					"    singular_cochain_restriction(smooth_singular_set(M), q, «pull singular»(q, c))"},
				{Name: "restrict then pull", Text: "λq:num. λc:(((num → real) → B) → real). " +
					"    «pull smooth»(q, singular_cochain_restriction(smooth_singular_set(N), q, c))"},
			},
		},
		func(
			a *Argument,
			M *Expr[smooth_manifold.ManifoldOps[A]],
			N *Expr[smooth_manifold.ManifoldOps[B]],
			f *Arrow[A, B],
			k *Expr[Nat],
			s *Expr[Set[Fun[Fun[Fun[Nat, Real], B], Real]]],
			smooth, inCarrier Fact,
		) {
			type simplexM = Fun[Fun[Nat, Real], A]
			type simplexN = Fun[Fun[Nat, Real], B]
			type cochainM = Fun[simplexM, Real]
			type cochainN = Fun[simplexN, Real]

			tM := a.TermAs[Set[Set[A]]]("M.topology")
			tN := a.TermAs[Set[Set[B]]]("N.topology")
			singularM := a.TermAs[simplicial_set.SimplicialOps[simplexM]]("singular_set(M.topology)")
			singularN := a.TermAs[simplicial_set.SimplicialOps[simplexN]]("singular_set(N.topology)")
			smoothM := a.TermAs[simplicial_set.SimplicialOps[simplexM]]("smooth_singular_set(M)")
			smoothN := a.TermAs[simplicial_set.SimplicialOps[simplexN]]("smooth_singular_set(N)")
			smoothSimplicial := a.Have(
				"postcomposition by f maps the smooth singular sets simplicially",
				"simplicial_map(smooth_singular_set(M), smooth_singular_set(N), singular_map(f))",
				By(smooth, smooth_singular.SmoothSingularMap.At(M, N, f)))

			agree := a.Have(
				"pullback and restriction commute on cochains",
				"«pull then restrict» = «restrict then pull»",
				Funext(),
				Derive(func(b *Argument) {
					q := b.FixAs[Nat]("q")
					b.FixAs[cochainN]("c")
					σ := b.FixAs[simplexM]("σ")
					b.Cases(b.TermAs[Bool]("σ ∈ smooth_singular_set(M).simplices(q)"))
					b.When(
						"on a smooth simplex both cochains evaluate at its image in N",
						func(d *Argument, smoothSimplex Fact) {
							subset := d.Have(
								"the smooth simplices of degree q form a subset of the continuous ones",
								"smooth_singular_set(M).simplices(q) ⊆ singular_set(M.topology).simplices(q)",
								By(
									smooth_singular.SmoothSingularSet.At(M),
									simplicial_set.SimplicialSubsetClosed.At(singularM, smoothM),
									simplicial_set.SubSimplicialSetIn.At(
										singularM,
										d.TermAs[Fun2[Nat, simplexM, Bool]]("smooth_singular_set(M).simplices"),
										q)))
							continuousSimplex := d.Have(
								"the simplex is therefore continuous",
								"σ ∈ singular_set(M.topology).simplices(q)",
								BySets(smoothSimplex, subset))
							imageSmooth := d.Have(
								"its image under f is smooth in N",
								"singular_map(f, q, σ) ∈ smooth_singular_set(N).simplices(q)",
								By(
									smoothSimplicial,
									smoothSimplex,
									simplicial_set.MapIn.At(
										smoothM,
										smoothN,
										d.TermAs[Fun2[Nat, simplexM, simplexN]]("singular_map(f)"),
										q,
										σ)))
							d.Show(
								"all three simplex membership tests hold, so both values are the cochain at the image",
								Simp(
									Fwd(singular_cohomology.RestrictionDef),
									Fwd(singular_cohomology.PullbackOfDef),
									Fwd(functions.NormalizeOnDef)),
								By(smoothSimplex, continuousSimplex, imageSmooth))
						})
					b.Otherwise(
						"off the smooth simplices both composites vanish",
						func(d *Argument, outside Fact) {
							d.Show(
								"restriction on M and smooth pullback both extend by zero",
								Simp(
									Fwd(singular_cohomology.RestrictionDef),
									Fwd(singular_cohomology.PullbackOfDef),
									Fwd(functions.NormalizeOnDef)),
								By(outside))
						})
				}))

			continuousCochainsN := a.Have(
				"the continuous singular cochains on N form a complex",
				"cochain_complex(real_ring, singular_cochain_complex(N.topology))",
				By(
					Normalized,
					singular_cohomology.ComplexDef.At(tN),
					singular_set.SingularSimplicialSet.At(tN),
					singular_cohomology.CochainComplex.At(singularN)))
			continuousCochainsM := a.Have(
				"the continuous singular cochains on M form a complex",
				"cochain_complex(real_ring, singular_cochain_complex(M.topology))",
				By(
					Normalized,
					singular_cohomology.ComplexDef.At(tM),
					singular_set.SingularSimplicialSet.At(tM),
					singular_cohomology.CochainComplex.At(singularM)))
			smoothCochainsN := a.Have(
				"the smooth singular cochains on N form a complex",
				"cochain_complex(real_ring, «smooth cochains N»)",
				By(smooth_singular.SmoothSingularSimplicial.At(N), singular_cohomology.CochainComplex.At(smoothN)))
			smoothCochainsM := a.Have(
				"the smooth singular cochains on M form a complex",
				"cochain_complex(real_ring, «smooth cochains M»)",
				By(smooth_singular.SmoothSingularSimplicial.At(M), singular_cohomology.CochainComplex.At(smoothM)))

			continuousSimplicial := a.Have(
				"the underlying continuous map induces a simplicial map on continuous singular sets",
				"simplicial_map(singular_set(M.topology), singular_set(N.topology), singular_map(f))",
				By(
					smooth,
					smooth_manifold.SmoothMapContinuous.At(M, N, f),
					singular_set.SingularMapSimplicial.At(tM, tN, f)))
			pullContinuous := a.Have(
				"the continuous singular map induces a pullback of cochain complexes",
				"cochain_map(real_ring, "+
					"    singular_cochain_complex(N.topology), "+
					"    singular_cochain_complex(M.topology), "+
					"    «pull singular»)",
				By(
					Normalized,
					continuousSimplicial,
					singular_cohomology.ComplexDef.At(tM),
					singular_cohomology.ComplexDef.At(tN),
					singular_cohomology.PullbackCochain.At(singularM, singularN, f)))
			pullSmooth := a.Have(
				"the smooth singular map induces a pullback of cochain complexes",
				"cochain_map(real_ring, «smooth cochains N», «smooth cochains M», «pull smooth»)",
				By(smoothSimplicial, singular_cohomology.PullbackCochain.At(smoothM, smoothN, f)))

			source := a.TermAs[chain_complex.ComplexOps[Real, cochainN]]("singular_cochain_complex(N.topology)")
			target := a.TermAs[chain_complex.ComplexOps[Real, cochainM]]("«smooth cochains M»")
			class := a.Have(
				"s is a class of the continuous singular cochain complex of N",
				"s ∈ cohomology(singular_cochain_complex(N.topology), k)",
				By(inCarrier, cochain_complex.CohomologyClassCarrier.At(source, k)))
			pullThenRestrict := a.Have(
				"restriction after pullback on cohomology is induced by the first composite of cochain maps",
				"cohomology_map(«smooth cochains M», «pull then restrict», k, s) = "+
					"cohomology_map(«smooth cochains M», "+
					"    singular_cochain_restriction(smooth_singular_set(M)), "+
					"    k, "+
					"    cohomology_map(singular_cochain_complex(M.topology), «pull singular», k, s))",
				By(
					continuousCochainsM,
					smoothCochainsM,
					pullContinuous,
					RestrictionCochain.At(M),
					class,
					cochain_complex.CohomologyMapCompose.Read(continuousCochainsN).At(
						a.TermAs[chain_complex.ComplexOps[Real, cochainM]]("singular_cochain_complex(M.topology)"),
						target,
						a.TermAs[Fun2[Nat, cochainN, cochainM]]("«pull singular»"),
						a.TermAs[Fun2[Nat, cochainM, cochainM]]("singular_cochain_restriction(smooth_singular_set(M))"),
						k,
						s)))
			restrictThenPull := a.Have(
				"pullback after restriction on cohomology is induced by the other composite",
				"cohomology_map(«smooth cochains M», «restrict then pull», k, s) = "+
					"cohomology_map(«smooth cochains M», "+
					"    «pull smooth», "+
					"    k, "+
					"    cohomology_map(«smooth cochains N», "+
					"        singular_cochain_restriction(smooth_singular_set(N)), "+
					"        k, "+
					"        s))",
				By(
					smoothCochainsN,
					smoothCochainsM,
					RestrictionCochain.At(N),
					pullSmooth,
					class,
					cochain_complex.CohomologyMapCompose.Read(continuousCochainsN).At(
						a.TermAs[chain_complex.ComplexOps[Real, cochainN]]("«smooth cochains N»"),
						target,
						a.TermAs[Fun2[Nat, cochainN, cochainN]]("singular_cochain_restriction(smooth_singular_set(N))"),
						a.TermAs[Fun2[Nat, cochainN, cochainM]]("«pull smooth»"),
						k,
						s)))
			a.Show(
				"both compositions on cohomology come from the same cochain map",
				Simp(
					Fwd(singular_cohomology.CohomologyRestrictionDef),
					Fwd(singular_cohomology.PullbackDef),
					Fwd(smooth_singular.CohomologyPullbackDef),
					Rev(pullThenRestrict),
					Rev(restrictThenPull),
					Fwd(agree)),
				Basic())
		}),
})}

// IntegrationClassNaturality — integration on cohomology commutes with smooth
// pullback because the two composite cochain maps agree on every form.
var IntegrationClassNaturality = integrationClassNaturalityThm{family.Add(registry.ProofEntry{
	Name: "IntegrationClassNaturality",
	Key:  "prop_e56dd57fc505f88c",
	Build: family.Theorem(
		Statement{
			Binders: "∀M:manifold_ops(A). " +
				"∀N:manifold_ops(B). " +
				"∀f:(A → B). " +
				"∀k:num. " +
				"∀s:set(prod(set(B), B → num → real) → (num → real) → (num → num → real) → real).",
			Hypotheses: []string{
				"smooth_manifold_map(M, N, f)",
				"s ∈ de_rham_cohomology_module(N, k).carrier",
			},
			Conclusion: "de_rham_integration_class(M, k)(de_rham_pullback(M, N, k, f)(s)) = " +
				"smooth_singular_cohomology_pullback(M, f, k)(de_rham_integration_class(N, k)(s))",
			Abbrev: Abbrev{
				{Name: "cochains M", Text: "singular_cochain_complex_of(smooth_singular_set(M))"},
				{Name: "cochains N", Text: "singular_cochain_complex_of(smooth_singular_set(N))"},
				{Name: "pull forms", Text: "λq:num. manifold_form_pullback(M, N, q, f)"},
				{Name: "pull cochains", Text: "singular_cochain_pullback_of(smooth_singular_set(M), f)"},
				{
					Name: "integrate pullback",
					Text: "λq:num. λω:(prod(set(B), B → num → real) → (num → real) → (num → num → real) → real). " +
						"    de_rham_integration_cochain(M, q, manifold_form_pullback(M, N, q, f, ω))",
				},
				{
					Name: "pullback integral",
					Text: "λq:num. λω:(prod(set(B), B → num → real) → (num → real) → (num → num → real) → real). " +
						"    «pull cochains»(q, de_rham_integration_cochain(N, q, ω))",
				},
			},
		},
		func(
			a *Argument,
			M *Expr[smooth_manifold.ManifoldOps[A]],
			N *Expr[smooth_manifold.ManifoldOps[B]],
			f *Arrow[A, B],
			k *Expr[Nat],
			s *Expr[Set[Fun3[Prod[Set[B], Fun2[B, Nat, Real]], Fun[Nat, Real], Fun2[Nat, Nat, Real], Real]]],
			smooth, inCarrier Fact,
		) {
			type formM = Fun3[Prod[Set[A], Fun2[A, Nat, Real]], Fun[Nat, Real], Fun2[Nat, Nat, Real], Real]
			type formN = Fun3[Prod[Set[B], Fun2[B, Nat, Real]], Fun[Nat, Real], Fun2[Nat, Nat, Real], Real]
			type simplexM = Fun[Fun[Nat, Real], A]
			type simplexN = Fun[Fun[Nat, Real], B]
			type cochainM = Fun[simplexM, Real]
			type cochainN = Fun[simplexN, Real]

			manifolds := a.Conjuncts(
				GroupPremises(smooth, smooth_manifold.SmoothMapManifolds.At(M, N, f)),
				"M is a smooth manifold",
				"N is a smooth manifold")
			simplicesM := a.TermAs[simplicial_set.SimplicialOps[simplexM]]("smooth_singular_set(M)")
			simplicesN := a.TermAs[simplicial_set.SimplicialOps[simplexN]]("smooth_singular_set(N)")
			formsN := a.Have(
				"the forms on N constitute a cochain complex",
				"cochain_complex(real_ring, de_rham_complex(N))",
				By(manifolds[1], de_rham.Complex.At(N)))
			formsM := a.Have(
				"the forms on M constitute a cochain complex",
				"cochain_complex(real_ring, de_rham_complex(M))",
				By(manifolds[0], de_rham.Complex.At(M)))
			cochainsN := a.Have(
				"the smooth singular cochains of N constitute a cochain complex",
				"cochain_complex(real_ring, «cochains N»)",
				By(
					smooth_singular.SmoothSingularSimplicial.At(N),
					singular_cohomology.CochainComplex.At(simplicesN)))
			cochainsM := a.Have(
				"the smooth singular cochains of M constitute a cochain complex",
				"cochain_complex(real_ring, «cochains M»)",
				By(
					smooth_singular.SmoothSingularSimplicial.At(M),
					singular_cohomology.CochainComplex.At(simplicesM)))
			inCohomology := a.Have(
				"s is a cohomology class of the forms on N",
				"s ∈ cohomology(de_rham_complex(N), k)",
				By(
					inCarrier,
					de_rham.CohomologyModuleDef.At(N, k),
					cochain_complex.CohomologyClassCarrier.At(
						a.TermAs[chain_complex.ComplexOps[Real, formN]]("de_rham_complex(N)"),
						k)))

			pullForms := a.Have(
				"pullback of forms is a cochain map from N to M",
				"cochain_map(real_ring, de_rham_complex(N), de_rham_complex(M), «pull forms»)",
				By(smooth, de_rham.PullbackCochain.At(M, N, f)))
			integrateM := a.Have(
				"integration on M takes forms to smooth singular cochains by a cochain map",
				"cochain_map(real_ring, de_rham_complex(M), «cochains M», de_rham_integration_cochain(M))",
				By(manifolds[0], smooth_singular.IntegrationCochain.At(M)))
			integrateN := a.Have(
				"integration on N takes forms to smooth singular cochains by a cochain map",
				"cochain_map(real_ring, de_rham_complex(N), «cochains N», de_rham_integration_cochain(N))",
				By(manifolds[1], smooth_singular.IntegrationCochain.At(N)))
			pullCochains := a.Have(
				"the map of smooth singular sets induces a pullback cochain map from N to M",
				"cochain_map(real_ring, «cochains N», «cochains M», «pull cochains»)",
				By(
					smooth,
					smooth_singular.SmoothSingularMap.At(M, N, f),
					singular_cohomology.PullbackCochain.At(simplicesM, simplicesN, f)))

			agree := a.Have(
				"integration commutes with pullback on every degree of the de Rham complex",
				Statement{
					Binders:    "∀q:num. ∀ω:(prod(set(B), B → num → real) → (num → real) → (num → num → real) → real).",
					Hypotheses: []string{"ω ∈ de_rham_complex(N).terms(q)"},
					Conclusion: "«integrate pullback»(q, ω) = «pullback integral»(q, ω)",
				},
				Derive(func(b *Argument) {
					q := b.FixAs[Nat]("q")
					ω := b.FixAs[formN]("ω")
					inTerms := b.Assume()
					form := b.Simplified(inTerms, Fwd(de_rham.ComplexDef), Fwd(chain_complex.ComplexTermsDef))
					b.Show(
						"integrating the pulled-back form gives the pullback of its integral",
						By(smooth, form, smooth_singular.IntegrationNaturality.At(M, N, f, q, ω)))
				}))

			target := a.TermAs[chain_complex.ComplexOps[Real, cochainM]]("«cochains M»")
			pullbackThenIntegration := a.Have(
				"integrating the pullback class agrees with the cohomology map of the first composite",
				"cohomology_map(«cochains M», «integrate pullback», k, s) = "+
					"cohomology_map(«cochains M», "+
					"    de_rham_integration_cochain(M), "+
					"    k, "+
					"    cohomology_map(de_rham_complex(M), «pull forms», k, s))",
				By(
					formsM,
					cochainsM,
					pullForms,
					integrateM,
					inCohomology,
					cochain_complex.CohomologyMapCompose.Read(formsN).At(
						a.TermAs[chain_complex.ComplexOps[Real, formM]]("de_rham_complex(M)"),
						target,
						a.TermAs[Fun2[Nat, formN, formM]]("«pull forms»"),
						a.TermAs[Fun2[Nat, formM, cochainM]]("de_rham_integration_cochain(M)"),
						k,
						s)))
			integrationThenPullback := a.Have(
				"pulling back the integration class agrees with the cohomology map of the other composite",
				"cohomology_map(«cochains M», «pullback integral», k, s) = "+
					"cohomology_map(«cochains M», "+
					"    «pull cochains», "+
					"    k, "+
					"    cohomology_map(«cochains N», de_rham_integration_cochain(N), k, s))",
				By(
					cochainsN,
					cochainsM,
					integrateN,
					pullCochains,
					inCohomology,
					cochain_complex.CohomologyMapCompose.Read(formsN).At(
						a.TermAs[chain_complex.ComplexOps[Real, cochainN]]("«cochains N»"),
						target,
						a.TermAs[Fun2[Nat, formN, cochainN]]("de_rham_integration_cochain(N)"),
						a.TermAs[Fun2[Nat, cochainN, cochainM]]("«pull cochains»"),
						k,
						s)))
			equalOnClasses := a.Have(
				"the two composite cochain maps induce the same map on cohomology",
				"cohomology_map(«cochains M», «pullback integral», k, s) = "+
					"cohomology_map(«cochains M», «integrate pullback», k, s)",
				By(
					agree,
					inCohomology,
					cochain_complex.CohomologyMapCongruence.Read(formsN).At(
						target,
						a.TermAs[Fun2[Nat, formN, cochainM]]("«integrate pullback»"),
						a.TermAs[Fun2[Nat, formN, cochainM]]("«pullback integral»"),
						k,
						s)))
			a.Show(
				"therefore the integration class commutes with pullback",
				Simp(
					Fwd(smooth_singular.IntegrationClassDef),
					Fwd(de_rham.PullbackDef),
					Fwd(smooth_singular.CohomologyPullbackDef),
					Rev(pullbackThenIntegration),
					Rev(integrationThenPullback),
					Fwd(equalOnClasses)),
				Basic())
		}),
})}

// ComparisonNaturality — the de Rham comparison commutes with pullback along
// smooth maps. The integration and restriction squares identify the two
// continuous classes because restriction to the smooth simplices is injective.
var ComparisonNaturality = comparisonNaturalityThm{family.Add(registry.ProofEntry{
	Name: "ComparisonNaturality",
	Key:  "prop_c580d4be8e3689d",
	Build: family.Sections(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀N:manifold_ops(B). " +
			"∀f:(A → B). " +
			"∀k:num. " +
			"∀s:set(prod(set(B), B → num → real) → (num → real) → (num → num → real) → real).",
		Hypotheses: []string{
			"smooth_manifold_map(M, N, f)",
			"s ∈ de_rham_cohomology_module(N, k).carrier",
		},
		Conclusion: "de_rham_comparison(M, k)(de_rham_pullback(M, N, k, f)(s)) = " +
			"singular_cohomology_pullback(M.topology, f, k, de_rham_comparison(N, k)(s))",
		Abbrev: Abbrev{
			{Name: "continuous classes M", Text: "cohomology_module(singular_cochain_complex(M.topology), k)"},
			{Name: "continuous classes N", Text: "cohomology_module(singular_cochain_complex(N.topology), k)"},
			{Name: "restriction M", Text: "singular_cohomology_restriction(smooth_singular_set(M), k)"},
			{Name: "pulled form class", Text: "de_rham_pullback(M, N, k, f, s)"},
			{Name: "pull forms", Text: "λq:num. manifold_form_pullback(M, N, q, f)"},
			{Name: "pull singular cochains", Text: "singular_cochain_pullback_of(singular_set(M.topology), f)"},
		},
	},
		func(ctx *Script, headline string) *GoalStackNode {
			type formM = Fun3[Prod[Set[A], Fun2[A, Nat, Real]], Fun[Nat, Real], Fun2[Nat, Nat, Real], Real]
			type formN = Fun3[Prod[Set[B], Fun2[B, Nat, Real]], Fun[Nat, Real], Fun2[Nat, Nat, Real], Real]
			type simplexM = Fun[Fun[Nat, Real], A]
			type simplexN = Fun[Fun[Nat, Real], B]
			type cochainM = Fun[simplexM, Real]
			type cochainN = Fun[simplexN, Real]
			type classM = Set[cochainM]
			type classN = Set[cochainN]

			comparisonLift := ctx.Lemma(Statement{
				Binders: "∀X:manifold_ops(A). " +
					"∀k:num. " +
					"∀c:set(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real).",
				Hypotheses: []string{
					"smooth_manifold_on(X)",
					"c ∈ de_rham_cohomology_module(X, k).carrier",
				},
				Conclusion: "de_rham_comparison(X, k, c) ∈ «continuous classes X».carrier ∧ " +
					"«restriction X»(de_rham_comparison(X, k, c)) = de_rham_integration_class(X, k, c)",
				Abbrev: Abbrev{
					{Name: "continuous classes X", Text: "cohomology_module(singular_cochain_complex(X.topology), k)"},
					{Name: "restriction X", Text: "singular_cohomology_restriction(smooth_singular_set(X), k)"},
				},
			},
				func(
					a *Argument,
					X *Expr[smooth_manifold.ManifoldOps[A]],
					k *Expr[Nat],
					c *Expr[Set[formM]],
					manifold, class Fact,
				) {
					homomorphisms := a.Conjuncts(
						GroupPremises(manifold, ComparisonHomomorphisms.At(X, k)),
						"integration is linear",
						"restriction is linear")
					isomorphisms := a.Conjuncts(
						GroupPremises(manifold, DeRhamComparisonIsomorphisms.At(X, k)),
						"integration is an isomorphism",
						"restriction is an isomorphism")
					restriction := a.Conjuncts(
						a.Unfolded(isomorphisms[1], module_homomorphism.ModuleIsomorphismDef),
						"restriction is linear",
						"restriction is injective",
						"every smooth singular class is in the image of restriction")
					reached := a.Have(
						"the integral of c is in the image of restriction",
						"de_rham_integration_class(X, k, c) ∈ image(«restriction X», «continuous classes X».carrier)",
						By(class, restriction[2], module_homomorphism.HomIn.Read(homomorphisms[0]).AsFact().At(c)))
					carrier := a.TermAs[Set[classM]]("«continuous classes X».carrier")
					r := a.TermAs[Fun[classM, classM]]("«restriction X»")
					integral := a.TermAs[classM]("de_rham_integration_class(X, k, c)")
					a.Show(
						"the comparison is the continuous class obtained by inverting restriction on the integral",
						By(
							reached,
							ComparisonDef.At(X, k, c),
							functions.InverseOnIn.At(carrier, r, integral),
							functions.InverseOnRight.At(carrier, r, integral)))
				})

			return ctx.Theorem(headline,
				func(
					a *Argument,
					M *Expr[smooth_manifold.ManifoldOps[A]],
					N *Expr[smooth_manifold.ManifoldOps[B]],
					f *Arrow[A, B],
					k *Expr[Nat],
					s *Expr[Set[formN]],
					smooth, class Fact,
				) {
					manifolds := a.Conjuncts(
						GroupPremises(smooth, smooth_manifold.SmoothMapManifolds.At(M, N, f)),
						"M is a smooth manifold",
						"N is a smooth manifold")
					formsN := a.Have(
						"the forms on N constitute a cochain complex",
						"cochain_complex(real_ring, de_rham_complex(N))",
						By(manifolds[1], de_rham.Complex.At(N)))
					formsM := a.Have(
						"the forms on M constitute a cochain complex",
						"cochain_complex(real_ring, de_rham_complex(M))",
						By(manifolds[0], de_rham.Complex.At(M)))
					pullForms := a.Have(
						"pullback of forms is a cochain map from N to M",
						"cochain_map(real_ring, de_rham_complex(N), de_rham_complex(M), «pull forms»)",
						By(smooth, de_rham.PullbackCochain.At(M, N, f)))
					deRhamPullback := a.Have(
						"pullback of forms therefore induces a homomorphism on de Rham cohomology",
						"module_homomorphism(real_ring, "+
							"    de_rham_cohomology_module(N, k), "+
							"    de_rham_cohomology_module(M, k), "+
							"    de_rham_pullback(M, N, k, f))",
						Simp(Fwd(de_rham.CohomologyModuleDef), Fwd(de_rham.PullbackDef)),
						By(
							formsM,
							pullForms,
							cochain_complex.CohomologyMapHom.Read(formsN).At(
								a.TermAs[chain_complex.ComplexOps[Real, formM]]("de_rham_complex(M)"),
								a.TermAs[Fun2[Nat, formN, formM]]("«pull forms»"),
								k)))
					onM := a.Have(
						"pulling s back gives a de Rham class on M",
						"«pulled form class» ∈ de_rham_cohomology_module(M, k).carrier",
						By(class, module_homomorphism.HomIn.Read(deRhamPullback).AsFact().At(s)))
					pulled := a.TermAs[Set[formM]]("«pulled form class»")
					liftM := a.Conjuncts(
						GroupPremises(
							manifolds[0], onM, At(ctx.AtTypeVars(comparisonLift, TypeBinder.BindA[A]()), M, k, pulled)),
						"the comparison of the pullback is a continuous class on M",
						"its restriction is the integral of the pullback")
					liftN := a.Conjuncts(
						GroupPremises(
							manifolds[1], class, At(ctx.AtTypeVars(comparisonLift, TypeBinder.BindA[B]()), N, k, s)),
						"the comparison of s is a continuous class on N",
						"its restriction is the integral of s")
					comparisonInM, restrictionIsIntegralM := liftM[0], liftM[1]
					comparisonInN, restrictionIsIntegralN := liftN[0], liftN[1]

					tM := a.TermAs[Set[Set[A]]]("M.topology")
					tN := a.TermAs[Set[Set[B]]]("N.topology")
					singularM := a.TermAs[simplicial_set.SimplicialOps[simplexM]]("singular_set(M.topology)")
					singularN := a.TermAs[simplicial_set.SimplicialOps[simplexN]]("singular_set(N.topology)")
					cochainsN := a.Have(
						"the continuous singular cochains on N form a complex",
						"cochain_complex(real_ring, singular_cochain_complex(N.topology))",
						By(
							Normalized,
							singular_cohomology.ComplexDef.At(tN),
							singular_set.SingularSimplicialSet.At(tN),
							singular_cohomology.CochainComplex.At(singularN)))
					cochainsM := a.Have(
						"the continuous singular cochains on M form a complex",
						"cochain_complex(real_ring, singular_cochain_complex(M.topology))",
						By(
							Normalized,
							singular_cohomology.ComplexDef.At(tM),
							singular_set.SingularSimplicialSet.At(tM),
							singular_cohomology.CochainComplex.At(singularM)))
					simplicial := a.Have(
						"the underlying continuous map induces a simplicial map of singular sets",
						"simplicial_map(singular_set(M.topology), singular_set(N.topology), singular_map(f))",
						By(
							smooth,
							smooth_manifold.SmoothMapContinuous.At(M, N, f),
							singular_set.SingularMapSimplicial.At(tM, tN, f)))
					pullCochains := a.Have(
						"pullback of continuous singular cochains is a cochain map from N to M",
						"cochain_map(real_ring, "+
							"    singular_cochain_complex(N.topology), "+
							"    singular_cochain_complex(M.topology), "+
							"    «pull singular cochains»)",
						By(
							Normalized,
							simplicial,
							singular_cohomology.ComplexDef.At(tM),
							singular_cohomology.ComplexDef.At(tN),
							singular_cohomology.PullbackCochain.At(singularM, singularN, f)))
					singularPullback := a.Have(
						"the continuous singular pullback is a homomorphism on cohomology",
						"module_homomorphism(real_ring, "+
							"    «continuous classes N», "+
							"    «continuous classes M», "+
							"    singular_cohomology_pullback(M.topology, f, k))",
						By(
							cochainsM,
							pullCochains,
							cochain_complex.CohomologyMapHom.Read(cochainsN).At(
								a.TermAs[chain_complex.ComplexOps[Real, cochainM]]("singular_cochain_complex(M.topology)"),
								a.TermAs[Fun2[Nat, cochainN, cochainM]]("«pull singular cochains»"),
								k),
							singular_cohomology.PullbackDef.At(tM, f)))
					comparisonN := a.TermAs[classN]("de_rham_comparison(N, k, s)")
					pulledLift := a.Have(
						"the pullback of the comparison of s is a continuous class on M",
						"singular_cohomology_pullback(M.topology, f, k, de_rham_comparison(N, k, s)) ∈ "+
							"«continuous classes M».carrier",
						By(comparisonInN, module_homomorphism.HomIn.Read(singularPullback).AsFact().At(comparisonN)))

					sameRestriction := a.Have(
						"the two classes restrict to the same smooth singular class by the two naturality squares",
						"«restriction M»(de_rham_comparison(M, k, «pulled form class»)) = "+
							"«restriction M»(singular_cohomology_pullback(M.topology, f, k, de_rham_comparison(N, k, s)))",
						By(
							restrictionIsIntegralM,
							restrictionIsIntegralN,
							smooth,
							class,
							comparisonInN,
							IntegrationClassNaturality.At(M, N, f, k, s),
							RestrictionNaturality.At(M, N, f, k, comparisonN)))
					isomorphisms := a.Conjuncts(
						GroupPremises(manifolds[0], DeRhamComparisonIsomorphisms.At(M, k)),
						"integration is an isomorphism on M",
						"restriction is an isomorphism on M")
					restriction := a.Conjuncts(
						a.Unfolded(isomorphisms[1], module_homomorphism.ModuleIsomorphismDef),
						"restriction is linear",
						"restriction is injective on the continuous classes of M",
						"restriction is onto the smooth classes of M")
					a.Show(
						"injectivity of restriction identifies the two continuous classes",
						By(
							comparisonInM,
							pulledLift,
							sameRestriction,
							restriction[1],
							functions.InjectiveOnDef.At(
								a.TermAs[Set[classM]]("«continuous classes M».carrier"),
								a.TermAs[Fun[classM, classM]]("«restriction M»"))))
				})
		}),
})}
