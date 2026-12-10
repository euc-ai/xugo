package de_rham_comparison

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/manifold/de_rham_sheaf"
	"github.com/euc-ai/xugo/library/proofs/manifold/singular_sheaf"
	"github.com/euc-ai/xugo/library/proofs/manifold/smooth_manifold"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/simplicial/simplicial_set"
	"github.com/euc-ai/xugo/library/proofs/simplicial/singular_cohomology"
	"github.com/euc-ai/xugo/library/proofs/topology/topological_space"
	"github.com/euc-ai/xugo/library/registry"
)

// SheafComparisonAgreement — on an open set U of a smooth manifold, the
// classical de Rham comparison of the open submanifold U, read in sheaf
// cohomology through β, is α. Here α, β and b_∞ are the comparisons of de
// Rham, continuous singular and smooth singular cohomology over U with the
// sheaf cohomology of the locally constant real functions. The classical
// comparison s of a de Rham class c is the continuous class whose restriction
// r(s) to smooth simplices is the integration class I(c), so
// β(s) = b_∞(r(s)) = b_∞(I(c)) = α(c).
var SheafComparisonAgreement = sheafComparisonAgreementThm{family.Add(registry.ProofEntry{
	Name: "SheafComparisonAgreement",
	Key:  "prop_ae747868501373d1",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. " +
			"∀T:set(set(A)). " +
			"∀𝒜:set(prod(set(A), A → num → real)). " +
			"∀U:set(A). " +
			"∀k:num. " +
			"∀c:set(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real).",
		Hypotheses: []string{
			"smooth_manifold⟨n⟩(T, 𝒜)",
			"U ∈ T",
			"c ∈ «deRham»(U, k).carrier",
		},
		Conclusion: "«β»(U, k, «classical»(U, k, c)) = «α»(U, k, c)",
	},
		func(
			a *Argument,
			n *Expr[Nat],
			T *Expr[Set[Set[A]]],
			𝒜 *Expr[Set[Prod[Set[A], Fun2[A, Nat, Real]]]],
			U *Expr[Set[A]],
			k *Expr[Nat],
			c *Expr[Set[manifoldForm]],
			manifold, open, inDeRham Fact,
		) {
			sub := a.TermAs[Set[Set[A]]]("subtopology(T, U)")
			subAtlas := a.TermAs[Set[Prod[Set[A], Fun2[A, Nat, Real]]]]("open_submanifold_atlas⟨n⟩(T, 𝒜, U)")
			submanifold := a.Have(
				"the open submanifold U is a smooth manifold",
				"smooth_manifold⟨n⟩(subtopology(T, U), open_submanifold_atlas⟨n⟩(T, 𝒜, U))",
				By(manifold, open, smooth_manifold.OpenSubmanifold.At(n, T, 𝒜, U)))
			comparisons := a.Conjuncts(
				GroupPremises(submanifold, DeRhamComparisonIsomorphisms.At(n, sub, subAtlas, k)),
				"on U, integration I is an isomorphism onto smooth singular cohomology",
				"and so is the restriction r from the continuous classes")
			integration := a.Conjuncts(
				a.Unfolded(comparisons[0], module_homomorphism.ModuleIsomorphismDef),
				"I is linear",
				"one-to-one",
				"onto")
			restriction := a.Conjuncts(
				a.Unfolded(comparisons[1], module_homomorphism.ModuleIsomorphismDef),
				"r is linear",
				"one-to-one",
				"onto the smooth classes")
			reached := a.Have(
				"I(c) is the restriction of a continuous class",
				"«I»(U, k, c) ∈ image(«r»(U, k), «singularCohomology»(U, k).carrier)",
				By(inDeRham, module_homomorphism.HomIn.Read(integration[0]), restriction[2]))
			s, sDef := a.LetAs[singularClass]("s", "«classical»(U, k, c)")
			lifted := a.Have(
				"so the classical comparison s of c is a continuous class restricting to I(c)",
				"s ∈ «singularCohomology»(U, k).carrier ∧ «r»(U, k, s) = «I»(U, k, c)",
				By(
					reached,
					sDef,
					ComparisonDef.At(n, sub, subAtlas, k, c),
					functions.InverseOnIn,
					functions.InverseOnRight))
			triangle := a.Conjuncts(
				GroupPremises(manifold, open, SheafIntegrationTriangle.At(n, T, 𝒜, U, k)),
				"b_∞ after I is α",
				"b_∞ after r is β")
			a.Show(
				"β(s) is b_∞ of its restriction, which is I(c), and b_∞(I(c)) is α(c)",
				CalcEq(
					Leg(
						a.Term("«b_∞»(U, k, «r»(U, k, s))"),
						"β at the continuous class s",
						By(sDef, lifted, triangle[1].At(s))),
					Leg(
						a.Term("«b_∞»(U, k, «I»(U, k, c))"),
						"the restriction of s is I(c)",
						By(lifted)),
					FinalLeg(
						"b_∞ after I is α",
						By(inDeRham, triangle[0].At(c)))))
		}),
})}

// FourCohomologyComparisons — the four cohomologies of an open set U with a
// de Rham acyclic cover 𝒮: the de Rham, the Čech (of 𝒮) and the continuous
// singular cohomology of U each map isomorphically onto the fourth, the sheaf
// cohomology over U of the locally constant real functions — by α, the de
// Rham sheaf comparison, by Leray's comparison, and by β, the singular sheaf
// comparison; β after the classical de Rham comparison of the open
// submanifold U is α; and refining 𝒮 by a second such cover is an
// isomorphism on Čech cohomology through which Leray's comparisons agree. The
// de Rham and singular sheaf theorems give α and β at U,
// SheafComparisonAgreement gives the identity there, Leray's theorem gives
// the comparison of 𝒮, and DeRhamAcyclicCoverRefinement the refinement.
var FourCohomologyComparisons = fourCohomologyComparisonsThm{family.Add(registry.ProofEntry{
	Name: "FourCohomologyComparisons",
	Key:  "prop_223d1d3628737d1c",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. " +
			"∀T:set(set(A)). " +
			"∀𝒜:set(prod(set(A), A → num → real)). " +
			"∀U:set(A). " +
			"∀𝒮:set(set(A)). " +
			"∀k:num.",
		Hypotheses: []string{
			"smooth_manifold⟨n⟩(T, 𝒜)",
			"de_rham_acyclic_cover⟨n⟩(T, 𝒜, U, 𝒮)",
		},
		Conclusion: "module_isomorphism(real_ring, «deRham»(U, k), «sheafCohomology»(U, k), «α»(U, k)) ∧ " +
			"module_isomorphism(real_ring, " +
			"    cohomology_module(«cech»(𝒮), k), " +
			"    «sheafCohomology»(U, k), " +
			"    «leray»(𝒮)) ∧ " +
			"module_isomorphism(real_ring, «singularCohomology»(U, k), «sheafCohomology»(U, k), «β»(U, k)) ∧ " +
			"(∀c:set(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real). " +
			"    c ∈ «deRham»(U, k).carrier ⇒ «β»(U, k, «classical»(U, k, c)) = «α»(U, k, c)) ∧ " +
			"(∀𝒮':set(set(A)). " +
			"∀ρ:(morphism_triple(set(A), bool) → " +
			"        prod(morphism_triple(set(A), bool), morphism_triple(set(A), bool))). " +
			"    de_rham_acyclic_cover⟨n⟩(T, 𝒜, U, 𝒮') ∧ " +
			"    site_refinement(open_site(T), «members»(𝒮), «members»(𝒮'), ρ) ⇒ " +
			"    module_isomorphism(real_ring, " +
			"        cohomology_module(«cech»(𝒮), k), " +
			"        cohomology_module(«cech»(𝒮'), k), " +
			"        «classRefinement»(𝒮', ρ)) ∧ " +
			"    (∀c:set(prod(num, " +
			"                num → prod(morphism_triple(set(A), bool), morphism_triple(set(A), bool))) → " +
			"            (A → real)). " +
			"        c ∈ cohomology_module(«cech»(𝒮), k).carrier ⇒ " +
			"        «leray»(𝒮', «classRefinement»(𝒮', ρ, c)) = «leray»(𝒮, c)))",
		Abbrev: Abbrev{
			{Name: "members", Text: "λ𝒲:set(set(A)). {mk_morphism(V, U, ⊤) | V:set(A) | V ∈ 𝒲}"},
			{Name: "cech", Text: "λ𝒲:set(set(A)). " +
				"    site_cech_complex(real_ring, open_site(T), «constants», «constantRestrict», «members»(𝒲))"},
			{Name: "leray", Text: "λ𝒲:set(set(A)). " +
				"    leray_comparison(real_ring, " +
				"        open_site(T), " +
				"        ⋃T, " +
				"        open_site_lifts, " +
				"        «push», " +
				"        «constants», " +
				"        «constantRestrict», " +
				"        U, " +
				"        «members»(𝒲), " +
				"        k)"},
			{Name: "classRefinement", Text: "λ𝒲:set(set(A)). " +
				"λρ:(morphism_triple(set(A), bool) → " +
				"        prod(morphism_triple(set(A), bool), morphism_triple(set(A), bool))). " +
				"    cohomology_map(«cech»(𝒲), " +
				"        λm:num. site_cech_refinement(open_site(T), «constants», «members»(𝒲), ρ), " +
				"        k)"},
		},
	},
		func(
			a *Argument,
			n *Expr[Nat],
			T *Expr[Set[Set[A]]],
			𝒜 *Expr[Set[Prod[Set[A], Fun2[A, Nat, Real]]]],
			U *Expr[Set[A]],
			𝒮 *Expr[Set[Set[A]]],
			k *Expr[Nat],
			manifold, cover Fact,
		) {
			topology := a.Have(
				"the open sets of the manifold form a topology",
				"is_topology(T)",
				By(manifold, smooth_manifold.ManifoldDef))
			covering := a.Conjuncts(
				a.Unfolded(cover, de_rham_sheaf.DeRhamAcyclicCoverDef),
				"the members of 𝒮 are open sets",
				"whose union is U",
				"and whose nonempty finite intersections have no de Rham cohomology in positive degrees")
			open := a.Have(
				"U is open, a union of open sets",
				"U ∈ T",
				By(Normalized, covering[0], covering[1], topological_space.UnionsOpen.Read(topology)))
			leray := a.Conjuncts(
				GroupPremises(manifold, cover, de_rham_sheaf.DeRhamAcyclicCoverLeray.At(n, T, 𝒜, U, 𝒮)),
				"the inclusions of the members of 𝒮 cover U in the open site",
				"their overlaps are acyclic for the Godement resolution",
				"so Leray's comparison of 𝒮 is an isomorphism in every degree",
				"a connected overlap carries the constants")
			singularSet := a.TermAs[simplicial_set.SimplicialOps[Fun[Fun[Nat, Real], A]]]("singular_set(T)")
			singular := a.Have(
				"β is an isomorphism, its source read as the singular cochains of the subspace U",
				"module_isomorphism(real_ring, «singularCohomology»(U, k), «sheafCohomology»(U, k), «β»(U, k))",
				By(
					manifold,
					open,
					singular_cohomology.SubspaceComplex.At(T, U),
					singular_sheaf.SingularSheafComparison.At(n, T, 𝒜, singularSet, U, k)))
			a.Show(
				"α, Leray's comparison and β are isomorphisms, β after the classical "+
					"comparison is α, and refining 𝒮 is an isomorphism respecting Leray's",
				By(
					manifold,
					cover,
					open,
					de_rham_sheaf.DeRhamSheafTheorem.At(n, T, 𝒜, U, k),
					leray[2].At(k),
					singular,
					At(SheafComparisonAgreement, n, T, 𝒜, U, k),
					At(de_rham_sheaf.DeRhamAcyclicCoverRefinement, n, T, 𝒜, U, 𝒮)))
		}),
	Reading: "The three maps go into one object, the sheaf cohomology over U of the " +
		"locally constant real functions, the points of the site being the points of the " +
		"manifold. The identity is stated without inverses: β being an isomorphism, it says " +
		"β⁻¹ ∘ α is the classical comparison of the open submanifold U, integration followed " +
		"by the inverse of restriction from continuous to smooth simplices. The refinement " +
		"clause is DeRhamAcyclicCoverRefinement at 𝒮. U ∈ T is not asked, U being ⋃𝒮.",
})}
