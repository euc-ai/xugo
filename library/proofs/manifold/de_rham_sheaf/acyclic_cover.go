// acyclic_cover.go — the Čech side of the de Rham theorem: a good cover is a
// de Rham acyclic cover, and the Čech cohomology of a de Rham acyclic cover
// does not depend on the cover.

package de_rham_sheaf

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/category/category"
	"github.com/euc-ai/xugo/library/proofs/category/site/open_site"
	"github.com/euc-ai/xugo/library/proofs/category/site/sheaf_cech_comparison"
	"github.com/euc-ai/xugo/library/proofs/manifold/good_cover"
	"github.com/euc-ai/xugo/library/proofs/manifold/smooth_manifold"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/proofs/topology/topological_space"
	"github.com/euc-ai/xugo/library/registry"
)

// An arrow of the open site of T, as the proof types it: the inclusion of one
// open set in another.
type openArrow = category.MorphismTriple[Set[A], Bool]

// GoodCoverDeRhamAcyclic — a good cover is de Rham acyclic: each nonempty
// finite intersection of its members, contractible in one chart, has no de
// Rham cohomology in positive degrees.
var GoodCoverDeRhamAcyclic = goodCoverDeRhamAcyclicThm{family.Add(registry.ProofEntry{
	Name: "GoodCoverDeRhamAcyclic",
	Key:  "prop_fa05392bf606d2fd",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. " +
			"∀T:set(set(A)). " +
			"∀𝒜:set(prod(set(A), A → num → real)). " +
			"∀U:set(A). " +
			"∀𝒮:set(set(A)).",
		Hypotheses: []string{
			"smooth_manifold⟨n⟩(T, 𝒜)",
			"smooth_good_cover⟨n⟩(T, 𝒜, U, 𝒮)",
		},
		Conclusion: "de_rham_acyclic_cover⟨n⟩(T, 𝒜, U, 𝒮)",
	},
		func(
			a *Argument,
			n *Expr[Nat],
			T *Expr[Set[Set[A]]],
			𝒜 *Expr[Set[Prod[Set[A], Fun2[A, Nat, Real]]]],
			U *Expr[Set[A]],
			𝒮 *Expr[Set[Set[A]]],
			manifold, good Fact,
		) {
			topology := a.Conjuncts(
				a.Unfolded(manifold, smooth_manifold.ManifoldDef),
				"T is a topology",
				"T is Hausdorff",
				"T is second countable",
				"𝒜 is a smooth atlas")[0]
			cover := a.Conjuncts(
				a.Unfolded(good, good_cover.SmoothGoodCoverDef),
				"the members are open",
				"their union is U",
				"each nonempty finite intersection is connected and contractible in one chart")
			open, union, small := cover[0], cover[1], cover[2]
			acyclic := a.Have(
				"each nonempty finite intersection of members has no de Rham cohomology in positive degrees",
				Statement{
					Binders: "∀𝒱:set(set(A)). ∀q:num.",
					Hypotheses: []string{
						"finite(𝒱)",
						"¬(𝒱 = ∅)",
						"𝒱 ⊆ 𝒮",
						"¬(⋂𝒱 = ∅)",
					},
					Conclusion: "cocycles(de_rham_sheaf⟨n⟩(T, 𝒜, ⋂𝒱), q + 1) = " +
						"coboundaries(de_rham_sheaf⟨n⟩(T, 𝒜, ⋂𝒱), q + 1)",
				},
				Derive(func(b *Argument) {
					V := b.FixAs[Set[Set[A]]]("𝒱")
					b.FixAs[Nat]("q")
					meets := b.Conjuncts(
						b.Assume(),
						"𝒱 is finite",
						"𝒱 is nonempty",
						"𝒱 lies in 𝒮",
						"⋂𝒱 is nonempty")
					W := b.TermAs[Set[A]]("⋂𝒱")
					isOpen := b.Have(
						"⋂𝒱 is open, a finite intersection of open sets",
						"⋂𝒱 ∈ T",
						By(
							meets[0],
							meets[1],
							meets[2],
							open,
							set_order.SubsetTrans,
							topological_space.IntersOpen.Read(topology).At(V)))
					e, chart := b.ObtainAs[Prod[Set[A], Fun2[A, Nat, Real]]](
						"⋂𝒱 lies in a compatible chart e where its image is smoothly contractible",
						"∃e:prod(set(A), A → num → real). "+
							"    compatible_chart⟨n⟩(T, 𝒜, e) ∧ ⋂𝒱 ⊆ fst(e) ∧ vec_smoothly_contractible⟨n⟩(image(snd(e), ⋂𝒱))",
						By(small.At(V), meets[0], meets[1], meets[2], meets[3]))
					b.Show(
						"the Poincaré lemma in the chart e",
						By(ChartPoincareLemma.At(n, T, 𝒜, e, W), manifold, chart, isOpen))
				}))
			a.Do(Unfold(DeRhamAcyclicCoverDef))
			a.Show(
				"the members are open with union U, and their intersections are acyclic",
				By(open, union, acyclic))
		}),
	Reading: "This puts every good cover under DeRhamAcyclicCoverLeray and " +
		"FourCohomologyComparisons. The connectedness the good cover adds is not needed " +
		"here; it is what makes the Čech complex of the locally constant functions the " +
		"real cochain complex of the nerve (DeRhamAcyclicCoverLeray's last clause).",
})}

// DeRhamAcyclicCoverRefinement — the Čech cohomology of a de Rham acyclic
// cover does not depend on the cover: refining one such cover of U by another
// is an isomorphism on the Čech cohomology of the locally constant real
// functions, through which Leray's comparisons agree, and two of them have a
// common refinement that is a good cover (CountableSmoothGoodCover at the
// intersections of their members, GoodCoverDeRhamAcyclic). Both covers cover
// U in the open site with acyclic overlaps (DeRhamAcyclicCoverLeray), the
// locally constant functions are a sheaf there, and the open covers are a
// decomposable coverage with conservative points: LerayRefinementIsomorphism
// on the open site.
var DeRhamAcyclicCoverRefinement = deRhamAcyclicCoverRefinementThm{family.Add(registry.ProofEntry{
	Name: "DeRhamAcyclicCoverRefinement",
	Key:  "prop_622bf7aa08eb1894",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. " +
			"∀T:set(set(A)). " +
			"∀𝒜:set(prod(set(A), A → num → real)). " +
			"∀U:set(A). " +
			"∀𝒮 𝒮':set(set(A)). " +
			"∀ρ:(morphism_triple(set(A), bool) → " +
			"        prod(morphism_triple(set(A), bool), morphism_triple(set(A), bool))). " +
			"∀k:num.",
		Hypotheses: []string{
			"smooth_manifold⟨n⟩(T, 𝒜)",
			"de_rham_acyclic_cover⟨n⟩(T, 𝒜, U, 𝒮)",
			"de_rham_acyclic_cover⟨n⟩(T, 𝒜, U, 𝒮')",
			"site_refinement(open_site(T), «members»(𝒮), «members»(𝒮'), ρ)",
		},
		Conclusion: "module_isomorphism(real_ring, " +
			"    cohomology_module(«cech»(𝒮), k), " +
			"    cohomology_module(«cech»(𝒮'), k), " +
			"    «classRefinement») ∧ " +
			"(∀c:set(prod(num, num → prod(morphism_triple(set(A), bool), morphism_triple(set(A), bool))) → " +
			"        (A → real)). " +
			"    c ∈ cohomology_module(«cech»(𝒮), k).carrier ⇒ " +
			"    «leray»(𝒮', «classRefinement»(c)) = «leray»(𝒮, c))",
		Abbrev: Abbrev{
			{Name: "members", Text: "λ𝒲:set(set(A)). {mk_morphism(V, U, ⊤) | V:set(A) | V ∈ 𝒲}"},
			{Name: "cech", Text: "λ𝒲:set(set(A)). " +
				"    site_cech_complex(real_ring, open_site(T), «constants», «constantRestrict», «members»(𝒲))"},
			{Name: "classRefinement", Text: "cohomology_map(«cech»(𝒮'), " +
				"    λm:num. site_cech_refinement(open_site(T), «constants», «members»(𝒮'), ρ), " +
				"    k)"},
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
		},
	}, func(
		a *Argument,
		n *Expr[Nat],
		T *Expr[Set[Set[A]]],
		𝒜 *Expr[Set[Prod[Set[A], Fun2[A, Nat, Real]]]],
		U *Expr[Set[A]],
		𝒮, 𝒮ʹ *Expr[Set[Set[A]]],
		ρ *Arrow[openArrow, Prod[openArrow, openArrow]],
		k *Expr[Nat],
		manifold, cover, coverʹ, refines Fact,
	) {
		topology := a.Have(
			"the open sets of the manifold form a topology",
			"is_topology(T)",
			By(manifold, smooth_manifold.ManifoldDef))
		covering := a.Conjuncts(
			a.Unfolded(cover, DeRhamAcyclicCoverDef),
			"the members of 𝒮 are open sets",
			"whose union is U",
			"and whose nonempty finite intersections have no de Rham cohomology in positive degrees")
		object := a.MemberOf[on.Any](U, a.Have(
			"U is an object of the open site, open as a union of open sets",
			"U ∈ open_site(T).objects",
			By(
				Normalized,
				covering[0],
				covering[1],
				topological_space.UnionsOpen.Read(topology),
				open_site.OpenSiteParts.At(T))))
		leray := a.Conjuncts(
			GroupPremises(manifold, cover, DeRhamAcyclicCoverLeray.At(n, T, 𝒜, U, 𝒮)),
			"the inclusions of the members of 𝒮 cover U in the open site",
			"their overlaps are acyclic for the Godement resolution",
			"so Leray's comparison of 𝒮 is an isomorphism in every degree",
			"a connected overlap carries the constants")
		lerayʹ := a.Conjuncts(
			GroupPremises(manifold, coverʹ, DeRhamAcyclicCoverLeray.At(n, T, 𝒜, U, 𝒮ʹ)),
			"the inclusions of the members of 𝒮' cover U in the open site",
			"their overlaps are acyclic for the Godement resolution",
			"so Leray's comparison of 𝒮' is an isomorphism in every degree",
			"a connected overlap carries the constants")
		decomposable := a.Have(
			"the open covers form a decomposable coverage",
			"decomposable_coverage(open_site(T), open_site_coverage(T))",
			By(open_site.OpenCoverOverlapComponents.Read(topology)))
		points := a.Have(
			"whose points, those of the space, are conservative",
			"conservative_points(open_site(T), open_site_coverage(T), ⋃T, open_site_lifts, «push»)",
			By(open_site.OpenSiteConservativePoints.Read(topology)))
		a.Show(
			"Leray's comparisons of two covers with acyclic overlaps "+
				"agree through the refinement map, an isomorphism",
			By(
				points,
				open_site.LocallyConstantRealSheaf.Read(topology),
				object,
				leray[0],
				lerayʹ[0],
				leray[1],
				lerayʹ[1],
				refines,
				sheaf_cech_comparison.LerayRefinementIsomorphism.Read(decomposable).At(
					a.TermAs[module_record.RingOps[Real]]("real_ring"),
					a.TermAs[Set[A]]("⋃T"),
					a.TermAs[Fun3[A, Set[A], Bool, Bool]]("open_site_lifts"),
					a.TermAs[Fun3[A, openArrow, Bool, Bool]]("«push»"),
					a.TermAs[Fun[Set[A], module_record.ModuleOps[Real, Fun[A, Real]]]]("«constants»"),
					a.TermAs[Fun2[openArrow, Fun[A, Real], Fun[A, Real]]]("«constantRestrict»"),
					object,
					a.TermAs[Set[openArrow]]("«members»(𝒮)"),
					a.TermAs[Set[openArrow]]("«members»(𝒮')"),
					ρ,
					k)))
	}),
	Reading: "A refinement enters through ρ, a choice of a member of 𝒮 above each member of " +
		"𝒮'; neither the isomorphism nor the equation depends on it. U ∈ T is not asked, U being ⋃𝒮.",
})}
