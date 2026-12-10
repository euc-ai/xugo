package de_rham_comparison

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/chain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_dimension"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/manifold/de_rham"
	"github.com/euc-ai/xugo/library/proofs/manifold/de_rham_cover"
	"github.com/euc-ai/xugo/library/proofs/manifold/de_rham_sheaf"
	"github.com/euc-ai/xugo/library/proofs/manifold/singular_sheaf"
	"github.com/euc-ai/xugo/library/proofs/manifold/smooth_manifold"
	"github.com/euc-ai/xugo/library/proofs/manifold/smooth_singular"
	"github.com/euc-ai/xugo/library/proofs/manifold/thom_form"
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
	Key:  "prop_b439b5e6a0e7173f",
	Reading: "No manifold hypothesis: where (T, 𝒜) is no manifold there are no smooth " +
		"simplices, and restriction to the empty simplicial subset is the zero cochain map.",
	Build: family.Theorem(
		Statement{
			Binders: "∀n:num. ∀T:set(set(A)). ∀𝒜:set(prod(set(A), A → num → real)).",
			Conclusion: "cochain_map(real_ring, " +
				"    singular_cochain_complex(T), " +
				"    singular_cochain_complex_of(smooth_singular_set⟨n⟩(T, 𝒜)), " +
				"    singular_cochain_restriction(smooth_singular_set⟨n⟩(T, 𝒜)))",
		},
		func(
			a *Argument,
			n *Expr[Nat],
			T *Expr[Set[Set[A]]],
			𝒜 *Expr[Set[Prod[Set[A], Fun2[A, Nat, Real]]]],
		) {
			a.Show(
				"the smooth singular simplices are a simplicial subset of the "+
					"singular ones, and restriction to a simplicial subset is a cochain map",
				By(
					Normalized,
					smooth_singular.SmoothSingularSet.At(n, T, 𝒜),
					singular_cohomology.ComplexDef,
					singular_cohomology.RestrictionCochainMap.At(
						a.TermAs[simplicial_set.SimplicialOps[Fun[Fun[Nat, Real], A]]]("singular_set(T)"),
						a.TermAs[simplicial_set.SimplicialOps[Fun[Fun[Nat, Real], A]]]("smooth_singular_set⟨n⟩(T, 𝒜)"))))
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
	Key:  "prop_a70a7693fc349c86",
	Build: family.Theorem(
		Statement{
			Binders:    "∀n:num. ∀T:set(set(A)). ∀𝒜:set(prod(set(A), A → num → real)). ∀k:num.",
			Hypotheses: []string{"smooth_manifold⟨n⟩(T, 𝒜)"},
			Conclusion: "module_homomorphism(real_ring, " +
				"    de_rham_cohomology_module⟨n⟩(T, 𝒜, k), " +
				"    smooth_singular_cohomology_module⟨n⟩(T, 𝒜, k), " +
				"    de_rham_integration_class⟨n⟩(T, 𝒜, k)) ∧ " +
				"module_homomorphism(real_ring, " +
				"    cohomology_module(singular_cochain_complex(T), k), " +
				"    smooth_singular_cohomology_module⟨n⟩(T, 𝒜, k), " +
				"    singular_cohomology_restriction(smooth_singular_set⟨n⟩(T, 𝒜), k))",
		},
		func(
			a *Argument,
			n *Expr[Nat],
			T *Expr[Set[Set[A]]],
			𝒜 *Expr[Set[Prod[Set[A], Fun2[A, Nat, Real]]]],
			k *Expr[Nat],
			manifold Fact,
		) {
			singularSet := a.Have(
				"the singular simplices of T form a simplicial set",
				"simplicial_set(singular_set(T))",
				By(singular_set.SingularSimplicialSet))
			forms := a.Have(
				"the de Rham forms of the manifold are a cochain complex",
				"cochain_complex(real_ring, de_rham_complex⟨n⟩(T, 𝒜))",
				By(manifold, de_rham.Complex))
			smooth := a.Have(
				"so are the cochains on the smooth singular simplices, a simplicial set",
				"cochain_complex(real_ring, singular_cochain_complex_of(smooth_singular_set⟨n⟩(T, 𝒜)))",
				By(smooth_singular.SmoothSingularSimplicial.At(n, T, 𝒜), singular_cohomology.CochainComplex))
			singular := a.Have(
				"and the singular cochains of T, on the simplicial set of its singular simplices",
				"cochain_complex(real_ring, singular_cochain_complex(T))",
				By(
					singularSet,
					singular_cohomology.CochainComplex.At(
						a.TermAs[simplicial_set.SimplicialOps[Fun[Fun[Nat, Real], A]]]("singular_set(T)")),
					singular_cohomology.ComplexDef))
			type Form = Fun3[Prod[Set[A], Fun2[A, Nat, Real]], Fun[Nat, Real], Fun2[Nat, Nat, Real], Real]
			type Cochain = Fun[Fun[Fun[Nat, Real], A], Real]
			smoothCochains := a.TermAs[chain_complex.ComplexOps[Real, Cochain]](
				"singular_cochain_complex_of(smooth_singular_set⟨n⟩(T, 𝒜))")
			integration := a.Have(
				"integration, a cochain map into the smooth singular "+
					"cochains, induces a homomorphism on cohomology",
				"module_homomorphism(real_ring, "+
					"    de_rham_cohomology_module⟨n⟩(T, 𝒜, k), "+
					"    smooth_singular_cohomology_module⟨n⟩(T, 𝒜, k), "+
					"    de_rham_integration_class⟨n⟩(T, 𝒜, k))",
				Simp(
					Fwd(de_rham.CohomologyModuleDef),
					Fwd(smooth_singular.CohomologyModuleDef),
					Fwd(smooth_singular.IntegrationClassDef)),
				By(
					smooth,
					manifold,
					cochain_complex.CohomologyMapHom.Read(forms).At(
						smoothCochains,
						a.TermAs[Fun2[Nat, Form, Cochain]]("de_rham_integration_cochain⟨n⟩(T, 𝒜)"),
						k),
					smooth_singular.IntegrationCochain))
			restriction := a.Have(
				"and so does restriction of the singular cochains "+
					"to the smooth simplices, another such cochain map",
				"module_homomorphism(real_ring, "+
					"    cohomology_module(singular_cochain_complex(T), k), "+
					"    smooth_singular_cohomology_module⟨n⟩(T, 𝒜, k), "+
					"    singular_cohomology_restriction(smooth_singular_set⟨n⟩(T, 𝒜), k))",
				Simp(Fwd(smooth_singular.CohomologyModuleDef), Fwd(singular_cohomology.CohomologyRestrictionDef)),
				By(
					smooth,
					cochain_complex.CohomologyMapHom.Read(singular).At(
						smoothCochains,
						a.TermAs[Fun2[Nat, Cochain, Cochain]](
							"singular_cochain_restriction(smooth_singular_set⟨n⟩(T, 𝒜))"),
						k),
					RestrictionCochain))
			a.Show(
				"so both comparison maps are homomorphisms of the cohomology modules",
				By(integration, restriction))
		}),
})}

var RestrictionNaturality = restrictionNaturalityThm{family.Add(registry.ProofEntry{
	Name: "RestrictionNaturality",
	Key:  "prop_f273ef28cce0c331",
	Deps: []registry.EntryLike{smooth_singular.SmoothSingularMap, RestrictionCochain},
	Build: family.Card(
		Statement{
			Binders: "∀n:num. " +
				"∀T:set(set(A)). " +
				"∀𝒜:set(prod(set(A), A → num → real)). " +
				"∀m:num. " +
				"∀S:set(set(B)). " +
				"∀ℬ:set(prod(set(B), B → num → real)). " +
				"∀f:(A → B). " +
				"∀k:num. " +
				"∀s:set(((num → real) → B) → real).",
			Hypotheses: []string{
				"smooth_manifold_map⟨n, m⟩(T, 𝒜, S, ℬ, f)",
				"s ∈ cohomology_module(singular_cochain_complex(S), k).carrier",
			},
			Conclusion: "singular_cohomology_restriction(smooth_singular_set⟨n⟩(T, 𝒜), k)( " +
				"    singular_cohomology_pullback(T, f, k, s)) = " +
				"smooth_singular_cohomology_pullback⟨n⟩(T, 𝒜, f, k)( " +
				"    singular_cohomology_restriction(smooth_singular_set⟨m⟩(S, ℬ), k)(s))",
		},
		"Postcomposition by a smooth map preserves smooth singular simplices, so "+
			"the restriction square commutes already on cochains and hence on classes."),
})}

var IntegrationClassNaturality = integrationClassNaturalityThm{family.Add(registry.ProofEntry{
	Name: "IntegrationClassNaturality",
	Key:  "prop_541a225329cdef51",
	Deps: []registry.EntryLike{
		smooth_singular.IntegrationNaturality,
		smooth_singular.IntegrationCochain,
	},
	Build: family.Card(
		Statement{
			Binders: "∀n:num. " +
				"∀T:set(set(A)). " +
				"∀𝒜:set(prod(set(A), A → num → real)). " +
				"∀m:num. " +
				"∀S:set(set(B)). " +
				"∀ℬ:set(prod(set(B), B → num → real)). " +
				"∀f:(A → B). " +
				"∀k:num. " +
				"∀s:set(prod(set(B), B → num → real) → (num → real) → (num → num → real) → real).",
			Hypotheses: []string{
				"smooth_manifold_map⟨n, m⟩(T, 𝒜, S, ℬ, f)",
				"s ∈ de_rham_cohomology_module⟨m⟩(S, ℬ, k).carrier",
			},
			Conclusion: "de_rham_integration_class⟨n⟩(T, 𝒜, k)( " +
				"    de_rham_pullback⟨n, m⟩(T, 𝒜, S, ℬ, k, f)(s)) = " +
				"smooth_singular_cohomology_pullback⟨n⟩(T, 𝒜, f, k)(de_rham_integration_class⟨m⟩(S, ℬ, k)(s))",
		},
		"The naturality identity for integration cochains descends to genuine quotient classes."),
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
	Key:  "prop_373d04f86c223be5",
	Build: family.Theorem(
		Statement{
			Binders:    "∀n:num. ∀T:set(set(A)). ∀𝒜:set(prod(set(A), A → num → real)). ∀k:num.",
			Hypotheses: []string{"smooth_manifold⟨n⟩(T, 𝒜)"},
			Conclusion: "module_isomorphism(real_ring, " +
				"    de_rham_cohomology_module⟨n⟩(T, 𝒜, k), " +
				"    smooth_singular_cohomology_module⟨n⟩(T, 𝒜, k), " +
				"    de_rham_integration_class⟨n⟩(T, 𝒜, k)) ∧ " +
				"module_isomorphism(real_ring, " +
				"    cohomology_module(singular_cochain_complex(T), k), " +
				"    smooth_singular_cohomology_module⟨n⟩(T, 𝒜, k), " +
				"    singular_cohomology_restriction(smooth_singular_set⟨n⟩(T, 𝒜), k))",
		},
		func(
			a *Argument,
			n *Expr[Nat],
			T *Expr[Set[Set[A]]],
			𝒜 *Expr[Set[Prod[Set[A], Fun2[A, Nat, Real]]]],
			k *Expr[Nat],
			manifold Fact,
		) {
			type form = Fun3[Prod[Set[A], Fun2[A, Nat, Real]], Fun[Nat, Real], Fun2[Nat, Nat, Real], Real]
			type cochain = Fun[Fun[Fun[Nat, Real], A], Real]
			type sheafClass = Set[Fun[Nat, Set[Fun[Prod[Nat, Fun[Nat, Prod[A, Bool]]], Prod[Set[A], Prod[Bool, Fun[A, Real]]]]]]]
			whole := a.TermAs[Set[A]]("⋃T")
			unionOpen := a.Have(
				"the whole space is open",
				"⋃T ∈ T",
				By(manifold, smooth_manifold.ManifoldDef, topological_space.SpaceOpen.At(T)))
			same := a.Conjuncts(
				GroupPremises(manifold, smooth_singular.WholeOpenSubmanifold.At(n, T, 𝒜)),
				"the open submanifold on ⋃T has the manifold's smooth singular set",
				"and in each degree integrates each form and each de Rham class as the manifold does")
			integrations := a.Conjuncts(
				same[1].At(k),
				"so in degree k it integrates each form of the manifold as the manifold does",
				"and takes each de Rham class to the manifold's integration class")
			deRham := a.Have(
				"and it has the manifold's de Rham cohomology, its de Rham "+
					"complex, the de Rham sheaf over ⋃T, being the manifold's own",
				"«deRham»(⋃T, k) = de_rham_cohomology_module⟨n⟩(T, 𝒜, k)",
				By(
					manifold,
					de_rham_sheaf.DifferentialFormSheafComplex.At(n, T, 𝒜),
					de_rham_sheaf.DeRhamSheafDef,
					de_rham.CohomologyModuleDef))

			αIso := a.Have(
				"the de Rham comparison α is an isomorphism of the de Rham cohomology onto the sheaf cohomology",
				"module_isomorphism(real_ring, "+
					"    de_rham_cohomology_module⟨n⟩(T, 𝒜, k), "+
					"    «sheafCohomology»(⋃T, k), "+
					"    «α»(⋃T, k))",
				By(manifold, unionOpen, deRham, de_rham_sheaf.DeRhamSheafTheorem.At(n, T, 𝒜, whole, k)))
			continuousSet := a.TermAs[simplicial_set.SimplicialOps[Fun[Fun[Nat, Real], A]]]("singular_set(T)")
			βIso := a.Have(
				"the continuous comparison β is one of the continuous "+
					"singular cohomology, the space being its own subspace on ⋃T",
				"module_isomorphism(real_ring, "+
					"    cohomology_module(singular_cochain_complex(T), k), "+
					"    «sheafCohomology»(⋃T, k), "+
					"    «β»(⋃T, k))",
				By(
					manifold,
					unionOpen,
					topological_space.SubtopologySelf.At(T),
					singular_cohomology.SubspaceComplex.At(T, whole),
					singular_sheaf.SingularSheafComparison.At(n, T, 𝒜, continuousSet, whole, k)))
			smoothSet := a.TermAs[simplicial_set.SimplicialOps[Fun[Fun[Nat, Real], A]]](
				"smooth_singular_set⟨n⟩(T, 𝒜)")
			bInfinityIso := a.Have(
				"and b_∞ is one of the smooth singular cohomology, restricting "+
					"the smooth simplices, singular ones all, to ⋃T keeping them all",
				"module_isomorphism(real_ring, "+
					"    smooth_singular_cohomology_module⟨n⟩(T, 𝒜, k), "+
					"    «sheafCohomology»(⋃T, k), "+
					"    «b_∞»(⋃T, k))",
				By(
					manifold,
					unionOpen,
					smooth_singular.SmoothSimplexSingular,
					singular_cohomology.RestrictedSetWhole.At(T, smoothSet),
					smooth_singular.CohomologyModuleDef,
					singular_sheaf.SingularSheafComparison.At(n, T, 𝒜, smoothSet, whole, k)))

			triangle := a.Conjuncts(
				GroupPremises(manifold, unionOpen, SheafIntegrationTriangle.At(n, T, 𝒜, whole, k)),
				"b_∞ takes the open submanifold's integration class of a de Rham class c to α(c)",
				"and the open submanifold's restriction of a continuous class s to β(s)")
			homomorphisms := a.Conjuncts(
				GroupPremises(manifold, ComparisonHomomorphisms.At(n, T, 𝒜, k)),
				"I is a homomorphism, so carries de Rham classes into the smooth classes",
				"and so is r, carrying continuous classes into them")
			integrationTriangle := a.Have(
				"I carries a de Rham class c into the smooth classes, where b_∞ reads I(c) as α reads c",
				Statement{
					Binders:    "∀c:set(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real).",
					Hypotheses: []string{"c ∈ de_rham_cohomology_module⟨n⟩(T, 𝒜, k).carrier"},
					Conclusion: "de_rham_integration_class⟨n⟩(T, 𝒜, k, c) ∈ " +
						"smooth_singular_cohomology_module⟨n⟩(T, 𝒜, k).carrier ∧ " +
						"singular_sheaf_comparison(T, " +
						"    smooth_singular_set⟨n⟩(T, 𝒜), " +
						"    ⋃T, " +
						"    k, " +
						"    de_rham_integration_class⟨n⟩(T, 𝒜, k, c)) = " +
						"«α»(⋃T, k, c)",
				},
				Derive(func(b *Argument) {
					c := b.FixAs[Set[form]]("c")
					class := b.Assume()
					onSubmanifold := b.Have(
						"c is a de Rham class of the open submanifold on ⋃T",
						"c ∈ «deRham»(⋃T, k).carrier",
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
					Hypotheses: []string{"s ∈ cohomology_module(singular_cochain_complex(T), k).carrier"},
					Conclusion: "singular_cohomology_restriction(smooth_singular_set⟨n⟩(T, 𝒜), k, s) ∈ " +
						"smooth_singular_cohomology_module⟨n⟩(T, 𝒜, k).carrier ∧ " +
						"singular_sheaf_comparison(T, " +
						"    smooth_singular_set⟨n⟩(T, 𝒜), " +
						"    ⋃T, " +
						"    k, " +
						"    singular_cohomology_restriction(smooth_singular_set⟨n⟩(T, 𝒜), k, s)) = " +
						"«β»(⋃T, k, s)",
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
				"de_rham_cohomology_module⟨n⟩(T, 𝒜, k)")
			continuousClasses := a.TermAs[module_record.ModuleOps[Real, Set[cochain]]](
				"cohomology_module(singular_cochain_complex(T), k)")
			smoothClasses := a.TermAs[module_record.ModuleOps[Real, Set[cochain]]](
				"smooth_singular_cohomology_module⟨n⟩(T, 𝒜, k)")
			sheafClasses := a.TermAs[module_record.ModuleOps[Real, sheafClass]]("«sheafCohomology»(⋃T, k)")
			α := a.TermAs[Fun[Set[form], sheafClass]]("«α»(⋃T, k)")
			β := a.TermAs[Fun[Set[cochain], sheafClass]]("«β»(⋃T, k)")
			bInfinity := a.TermAs[Fun[Set[cochain], sheafClass]](
				"«b_∞»(⋃T, k)")
			I := a.TermAs[Fun[Set[form], Set[cochain]]]("de_rham_integration_class⟨n⟩(T, 𝒜, k)")
			r := a.TermAs[Fun[Set[cochain], Set[cochain]]](
				"singular_cohomology_restriction(smooth_singular_set⟨n⟩(T, 𝒜), k)")
			IIso := a.Have(
				"so I is an isomorphism, b_∞ carrying it to α",
				"module_isomorphism(real_ring, "+
					"    de_rham_cohomology_module⟨n⟩(T, 𝒜, k), "+
					"    smooth_singular_cohomology_module⟨n⟩(T, 𝒜, k), "+
					"    de_rham_integration_class⟨n⟩(T, 𝒜, k))",
				By(
					αIso,
					bInfinityIso,
					integrationTriangle,
					module_homomorphism.IsomorphismTriangle.At(
						realRing, deRhamClasses, smoothClasses, sheafClasses, α, bInfinity, I)))
			rIso := a.Have(
				"and r is an isomorphism, b_∞ carrying it to β",
				"module_isomorphism(real_ring, "+
					"    cohomology_module(singular_cochain_complex(T), k), "+
					"    smooth_singular_cohomology_module⟨n⟩(T, 𝒜, k), "+
					"    singular_cohomology_restriction(smooth_singular_set⟨n⟩(T, 𝒜), k))",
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
	Key:  "prop_7b736f9f36a68eb3",
	Build: family.Theorem(
		Statement{
			Binders:    "∀n:num. ∀T:set(set(A)). ∀𝒜:set(prod(set(A), A → num → real)). ∀k:num.",
			Hypotheses: []string{"smooth_manifold⟨n⟩(T, 𝒜)"},
			Conclusion: "module_isomorphism(real_ring, " +
				"    de_rham_cohomology_module⟨n⟩(T, 𝒜, k), " +
				"    cohomology_module(singular_cochain_complex(T), k), " +
				"    de_rham_comparison⟨n⟩(T, 𝒜, k))",
			Abbrev: Abbrev{
				{Name: "r⁻¹", Text: "inverse_on(cohomology_module(singular_cochain_complex(T), k).carrier, " +
					"    singular_cohomology_restriction(smooth_singular_set⟨n⟩(T, 𝒜), k))"},
			},
		},
		func(
			a *Argument,
			n *Expr[Nat],
			T *Expr[Set[Set[A]]],
			𝒜 *Expr[Set[Prod[Set[A], Fun2[A, Nat, Real]]]],
			k *Expr[Nat],
			manifold Fact,
		) {
			isomorphisms := a.Conjuncts(
				GroupPremises(manifold, DeRhamComparisonIsomorphisms.At(n, T, 𝒜, k)),
				"the integration class I is an isomorphism onto the smooth singular cohomology",
				"and so is the restriction r from the continuous classes")
			inverse := a.Have(
				"so r's inverse on the continuous classes is an isomorphism back",
				"module_isomorphism(real_ring, "+
					"    smooth_singular_cohomology_module⟨n⟩(T, 𝒜, k), "+
					"    cohomology_module(singular_cochain_complex(T), k), "+
					"    «r⁻¹»)",
				By(isomorphisms[1], module_homomorphism.IsomorphismInverse))
			composite := a.Have(
				"and r⁻¹ after I is an isomorphism from de Rham cohomology",
				"module_isomorphism(real_ring, "+
					"    de_rham_cohomology_module⟨n⟩(T, 𝒜, k), "+
					"    cohomology_module(singular_cochain_complex(T), k), "+
					"    «r⁻¹» ∘ de_rham_integration_class⟨n⟩(T, 𝒜, k))",
				By(isomorphisms[0], inverse, module_homomorphism.IsomorphismCompose))
			a.Show(
				"and the comparison is r⁻¹ after I at every class",
				Unfold(ComparisonDef),
				By(composite, functions.ComposeApply))
		}),
	Reading: "r is a bijection onto the smooth singular classes, " +
		"so inverse_on is its two-sided inverse on the carriers.",
})}

var ComparisonNaturality = comparisonNaturalityThm{family.Add(registry.ProofEntry{
	Name: "ComparisonNaturality",
	Key:  "prop_2349e67e8909c187",
	Deps: []registry.EntryLike{
		DeRhamComparisonIsomorphisms,
		IntegrationClassNaturality,
		RestrictionNaturality,
	},
	Build: family.Card(
		Statement{
			Binders: "∀n:num. " +
				"∀T:set(set(A)). " +
				"∀𝒜:set(prod(set(A), A → num → real)). " +
				"∀m:num. " +
				"∀S:set(set(B)). " +
				"∀ℬ:set(prod(set(B), B → num → real)). " +
				"∀f:(A → B). " +
				"∀k:num. " +
				"∀s:set(prod(set(B), B → num → real) → (num → real) → (num → num → real) → real).",
			Hypotheses: []string{
				"smooth_manifold_map⟨n, m⟩(T, 𝒜, S, ℬ, f)",
				"s ∈ de_rham_cohomology_module⟨m⟩(S, ℬ, k).carrier",
			},
			Conclusion: "de_rham_comparison⟨n⟩(T, 𝒜, k)(de_rham_pullback⟨n, m⟩(T, 𝒜, S, ℬ, k, f)(s)) = " +
				"singular_cohomology_pullback(T, f, k, de_rham_comparison⟨m⟩(S, ℬ, k)(s))",
		},
		"The integration and restriction squares commute (IntegrationClassNaturality, "+
			"RestrictionNaturality), and restriction is bijective on the cohomology carriers of both "+
			"manifolds (DeRhamComparisonIsomorphisms). Invert it in the restriction square to obtain "+
			"naturality of the comparison, for any smooth map between any two smooth manifolds."),
	Reading: "Both pullbacks are contravariant, from S to T. Injectivity of the restriction on T's " +
		"carrier is what identifies inverse_on's choice with the pullback of the comparison on S: both " +
		"restrict to the smooth pullback of the integral, which is the integral of the pulled-back form.",
})}

var SingularHomologyFinite = singularHomologyFiniteThm{family.Add(registry.ProofEntry{
	Name: "SingularHomologyFinite",
	Key:  "prop_32385b4ef7475c4a",
	Deps: []registry.EntryLike{
		DeRhamTheorem,
		singular_cohomology.UniversalCoefficient,
		de_rham_cover.CompactManifoldFiniteCohomology,
	},
	Build: family.Card(
		Statement{
			Binders:    "∀n:num. ∀T:set(set(A)). ∀𝒜:set(prod(set(A), A → num → real)). ∀k:num.",
			Hypotheses: []string{"smooth_manifold⟨n⟩(T, 𝒜)", "compact_in(T, ⋃T)"},
			Conclusion: "finite_dimensional(real_ring, homology_module(singular_complex(real_ring, T), k))",
		},
		"Comparison makes singular cohomology finite dimensional. Universal coefficient identifies "+
			"it with the full algebraic dual of homology; an infinite independent family in homology "+
			"would give arbitrarily many independent coordinate functionals, a contradiction."),
})}

var SingularHomologyAboveDimension = singularHomologyAboveDimensionThm{family.Add(registry.ProofEntry{
	Name: "SingularHomologyAboveDimension",
	Key:  "prop_646c95ab069144cc",
	Deps: []registry.EntryLike{DeRhamTheorem, singular_cohomology.UniversalCoefficient},
	Build: family.Card(
		Statement{
			Binders:    "∀n:num. ∀T:set(set(A)). ∀𝒜:set(prod(set(A), A → num → real)). ∀k:num.",
			Hypotheses: []string{"smooth_manifold⟨n⟩(T, 𝒜)", "compact_in(T, ⋃T)", "n < k"},
			Conclusion: "homology_module(singular_complex(real_ring, T), k).carrier = " +
				"{homology_module(singular_complex(real_ring, T), k).zero}",
		},
		"Forms vanish above dimension n, so comparison makes singular cohomology zero there. A nonzero "+
			"homology vector would admit a nonzero real functional, contradicting universal coefficient."),
})}

var BettiComparison = bettiComparisonThm{family.Add(registry.ProofEntry{
	Name: "BettiComparison",
	Key:  "prop_2555daf6797a81b",
	Deps: []registry.EntryLike{
		DeRhamTheorem,
		SingularHomologyFinite,
		singular_cohomology.UniversalCoefficient,
		module_dimension.DualDim,
	},
	Build: family.Card(
		Statement{
			Binders:    "∀n:num. ∀T:set(set(A)). ∀𝒜:set(prod(set(A), A → num → real)). ∀k:num.",
			Hypotheses: []string{"smooth_manifold⟨n⟩(T, 𝒜)", "compact_in(T, ⋃T)"},
			Conclusion: "de_rham_betti⟨n⟩(T, 𝒜, k) = singular_betti(T, k)",
		},
		"Use the de Rham comparison and universal coefficient, then "+
			"DualDim for the finite-dimensional real singular homology module."),
})}

var EulerComparison = eulerComparisonThm{family.Add(registry.ProofEntry{
	Name: "EulerComparison",
	Key:  "prop_f296255f30b4f68d",
	Deps: []registry.EntryLike{BettiComparison, SingularHomologyAboveDimension},
	Build: family.Card(
		Statement{
			Binders:    "∀n:num. ∀T:set(set(A)). ∀𝒜:set(prod(set(A), A → num → real)).",
			Hypotheses: []string{"smooth_manifold⟨n⟩(T, 𝒜)", "compact_in(T, ⋃T)"},
			Conclusion: "de_rham_euler⟨n⟩(T, 𝒜) = singular_euler(T, n)",
		},
		"Sum BettiComparison with alternating signs through degree n. SingularHomologyAboveDimension "+
			"shows this truncation includes every nonzero homology degree."),
})}

var TopologicalGaussBonnetChern = topologicalGaussBonnetChernThm{family.Add(registry.ProofEntry{
	Name: "TopologicalGaussBonnetChern",
	Key:  "prop_df5cffe6e0a54b47",
	Deps: []registry.EntryLike{thom_form.GaussBonnetChern, EulerComparison},
	Build: family.Card(
		Statement{
			Binders: "∀n:num. " +
				"∀T:set(set(A)). " +
				"∀𝒜:set(prod(set(A), A → num → real)). " +
				"∀g:(prod(set(A), A → num → real) → (num → real) → num → num → real). " +
				"∀m:num.",
			Hypotheses: []string{
				"oriented_manifold⟨n⟩(T, 𝒜)",
				"compact_in(T, ⋃T)",
				"riemannian_metric⟨n⟩(T, 𝒜, g)",
				"n = 2 * m",
			},
			Conclusion: "manifold_form_integral⟨n⟩(T, 𝒜, riemannian_euler_form⟨n⟩(T, 𝒜, g)) = " +
				"singular_euler(T, n)",
		},
		"Combine Gauss–Bonnet–Chern with EulerComparison. The metric is arbitrary, "+
			"and the zero-dimensional branch is already included in the geometric theorem."),
})}
