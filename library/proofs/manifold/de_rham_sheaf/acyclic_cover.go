// acyclic_cover.go — the Čech side of the de Rham theorem: a good cover is a
// de Rham acyclic cover, Leray's comparison on a de Rham acyclic cover is an
// isomorphism onto sheaf cohomology, and the Čech cohomology of a de Rham
// acyclic cover does not depend on the cover.

package de_rham_sheaf

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/chain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/category/category"
	"github.com/euc-ai/xugo/library/proofs/category/site/cech/cech_complex"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_complex"
	"github.com/euc-ai/xugo/library/proofs/category/site/open_site"
	"github.com/euc-ai/xugo/library/proofs/category/site/sheaf_cech_comparison"
	"github.com/euc-ai/xugo/library/proofs/category/site/sheaf_cohomology"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/category/site/site_points"
	"github.com/euc-ai/xugo/library/proofs/manifold/de_rham"
	"github.com/euc-ai/xugo/library/proofs/manifold/good_cover"
	"github.com/euc-ai/xugo/library/proofs/manifold/smooth_manifold"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/proofs/topology/topological_space"
	"github.com/euc-ai/xugo/library/registry"
)

// GoodCoverDeRhamAcyclic — a good cover is de Rham acyclic: each nonempty
// finite intersection of its members, contractible in one chart, has no de
// Rham cohomology in positive degrees.
var GoodCoverDeRhamAcyclic = goodCoverDeRhamAcyclicThm{family.Add(registry.ProofEntry{
	Name: "GoodCoverDeRhamAcyclic",
	Key:  "prop_249df62a67565fc",
	Build: family.Theorem(Statement{
		Binders: "∀M:smooth_manifold_on(A). ∀U:set(A). ∀𝒮:set(set(A)).",
		Hypotheses: []string{
			"smooth_good_cover(M, U, 𝒮)",
		},
		Conclusion: "de_rham_acyclic_cover(M, U, 𝒮)",
	},
		func(
			a *Argument,
			manifold Fact,
			U *Expr[Set[A]],
			𝒮 *Expr[Set[Set[A]]],
			good Fact,
		) {
			M := a.TermAs[smooth_manifold.ManifoldOps[A]]("M")
			topology := smooth_manifold.SmoothManifoldTopology.Read(manifold)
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
					Conclusion: "cocycles(de_rham_sheaf(M, ⋂𝒱), q + 1) = coboundaries(de_rham_sheaf(M, ⋂𝒱), q + 1)",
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
						"⋂𝒱 ∈ M.topology",
						By(
							meets[0],
							meets[1],
							meets[2],
							open,
							set_order.SubsetTrans,
							topological_space.IntersOpen.Read(topology).At(V)))
					e, inChart := b.ObtainAs[chart](
						"⋂𝒱 lies in a compatible chart e where its image is smoothly contractible",
						"∃e:prod(set(A), A → num → real). "+
							"    compatible_chart(M, e) ∧ ⋂𝒱 ⊆ fst(e) ∧ vec_smoothly_contractible⟨M.dim⟩(image(snd(e), ⋂𝒱))",
						By(small.At(V), meets[0], meets[1], meets[2], meets[3]))
					b.Show(
						"the Poincaré lemma in the chart e",
						By(ChartPoincareLemma.At(M, e, W), manifold, inChart, isOpen, cochain_complex.CochainExactAtDef))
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

// GodementExactWhereDeRhamExact — over an open set whose de Rham complex is
// exact in a degree, the Godement complex of the locally constant real
// functions is exact in that degree too: the de Rham theorem in its sheaf form
// identifies the two cohomologies (DeRhamSheafTheorem), both sides are cochain
// complexes, and two complexes with isomorphic cohomology in a degree are exact
// there together.
var GodementExactWhereDeRhamExact = godementExactWhereDeRhamExactThm{family.Add(registry.ProofEntry{
	Name: "GodementExactWhereDeRhamExact",
	Key:  "prop_4f7379c51fdb4879",
	Build: family.Theorem(Statement{
		Binders: "∀M:smooth_manifold_on(A). ∀W:set(A). ∀m:num.",
		Hypotheses: []string{
			"W ∈ M.topology",
			"cochain_exact_at(de_rham_sheaf(M, W), m)",
		},
		Conclusion: "cochain_exact_at(«godement»(W), m)",
	}, func(a *Argument, manifold Fact, W *Expr[Set[A]], m *Expr[Nat], open, exact Fact) {
		M := a.TermAs[smooth_manifold.ManifoldOps[A]]("M")
		T := a.TermAs[Set[Set[A]]]("M.topology")
		topology := smooth_manifold.SmoothManifoldTopology.Read(manifold)
		deRham := a.Have(
			"so the de Rham complex over W is a cochain complex",
			"cochain_complex(real_ring, de_rham_sheaf(M, W))",
			By(manifold, open, At(DeRhamSheafCochainComplex, M, W)))
		coverage := a.Have(
			"the open covers are a coverage of the open site",
			"coverage(open_site(M.topology), open_site_coverage(M.topology))",
			By(topology, open_site.OpenSiteCoverage.At[A, manifoldForm](T)))
		points := a.Have(
			"the points of the manifold are a conservative family of points of the open site",
			"conservative_points(open_site(M.topology), "+
				"    open_site_coverage(M.topology), "+
				"    ⋃M.topology, "+
				"    open_site_lifts, "+
				"    «push»)",
			By(topology, open_site.OpenSiteConservativePoints.At[A, manifoldForm](T)))
		constants := a.Have(
			"the locally constant real functions are a sheaf of real modules on the open site",
			"module_site_sheaf(real_ring, "+
				"    open_site(M.topology), "+
				"    open_site_coverage(M.topology), "+
				"    «realConstants», "+
				"    «constantRestrict»)",
			By(topology, open_site.LocallyConstantRealSheaf.At(T)))
		godement := a.Have(
			"the Godement complex of the locally constant functions over W is a cochain complex",
			"cochain_complex(real_ring, «godement»(W))",
			By(
				site_points.ConservativePointsArePoints.Read(points),
				coverage,
				open,
				constants,
				site.ModuleSheafPresheaf,
				open_site.OpenSiteParts.At(T),
				godement_complex.GodementComplexes))
		isomorphic := a.Have(
			"the comparison over W is an isomorphism from the de Rham cohomology onto the sheaf cohomology",
			"module_isomorphic(real_ring, "+
				"    cohomology_module(de_rham_sheaf(M, W), m), "+
				"    cohomology_module(«godement»(W), m))",
			By(
				manifold,
				open,
				DeRhamSheafTheorem.At(M, W, m),
				module_homomorphism.IsomorphicOfIsomorphism,
				de_rham.CohomologyModuleDef,
				DeRhamSheafDef,
				sheaf_cohomology.SheafCohomologyDef))
		a.Show(
			"complexes with isomorphic cohomology are exact together",
			By(
				godement,
				deRham,
				exact,
				isomorphic,
				cochain_complex.CochainExactAtDef,
				cochain_complex.IsomorphicCohomologyExact.At(
					a.TermAs[module_record.RingOps[Real]]("real_ring"),
					a.TermAs[chain_complex.ComplexOps[Real, manifoldForm]]("de_rham_sheaf(M, W)"),
					a.TermAs[chain_complex.ComplexOps[Real, godementCochain]]("«godement»(W)"),
					m)))
	}),
})}

// DeRhamAcyclicCoverOpen — the set a de Rham acyclic cover covers is open,
// a union of open sets.
var DeRhamAcyclicCoverOpen = deRhamAcyclicCoverOpenThm{family.Add(registry.ProofEntry{
	Name: "DeRhamAcyclicCoverOpen",
	Key:  "prop_ebe705de977df574",
	Build: family.Theorem(Statement{
		Binders:    "∀M:smooth_manifold_on(A). ∀U:set(A). ∀𝒮:set(set(A)).",
		Hypotheses: []string{"de_rham_acyclic_cover(M, U, 𝒮)"},
		Conclusion: "U ∈ M.topology",
	}, func(a *Argument, manifold Fact, U *Expr[Set[A]], 𝒮 *Expr[Set[Set[A]]], cover Fact) {
		covering := a.Conjuncts(
			a.Unfolded(cover, DeRhamAcyclicCoverDef),
			"the members of 𝒮 are open sets",
			"whose union is U",
			"and whose nonempty finite intersections have no de Rham cohomology in positive degrees")
		a.Show(
			"a union of open sets is open",
			By(
				Normalized,
				covering[0],
				covering[1],
				topological_space.UnionsOpen.Read(smooth_manifold.SmoothManifoldTopology.Read(manifold))))
	}),
})}

// DeRhamAcyclicCoverIntersectionOpen — the intersection of a finite nonempty
// family of members of a de Rham acyclic cover is open, a finite intersection
// of open sets.
var DeRhamAcyclicCoverIntersectionOpen = deRhamAcyclicCoverIntersectionOpenThm{family.Add(registry.ProofEntry{
	Name: "DeRhamAcyclicCoverIntersectionOpen",
	Key:  "prop_1ad16f35ebca4557",
	Build: family.Theorem(Statement{
		Binders: "∀M:smooth_manifold_on(A). ∀U:set(A). ∀𝒮 𝒱:set(set(A)).",
		Hypotheses: []string{
			"de_rham_acyclic_cover(M, U, 𝒮)",
			"finite(𝒱)",
			"¬(𝒱 = ∅)",
			"𝒱 ⊆ 𝒮",
		},
		Conclusion: "⋂𝒱 ∈ M.topology",
	}, func(
		a *Argument,
		manifold Fact,
		U *Expr[Set[A]],
		𝒮, 𝒱 *Expr[Set[Set[A]]],
		cover, finite, nonempty, inside Fact,
	) {
		covering := a.Conjuncts(
			a.Unfolded(cover, DeRhamAcyclicCoverDef),
			"the members of 𝒮 are open sets",
			"whose union is U",
			"and whose nonempty finite intersections have no de Rham cohomology in positive degrees")
		a.Show(
			"a finite intersection of open sets is open",
			By(
				finite,
				nonempty,
				inside,
				covering[0],
				set_order.SubsetTrans,
				topological_space.IntersOpen.Read(smooth_manifold.SmoothManifoldTopology.Read(manifold)).At(𝒱)))
	}),
})}

// DeRhamAcyclicCoverLeray — Leray's theorem on a de Rham acyclic cover: the
// inclusions of its members are a covering family whose overlaps carry no
// sheaf cohomology of the locally constant real functions in positive degrees,
// so Leray's comparison is an isomorphism from its Čech cohomology to the sheaf
// cohomology over the union; and on a nonempty connected finite intersection
// of members the locally constant functions are the constants. The overlaps
// are those of the representative tuples (OpenCoverOverlapComponents), each
// over the intersection of its members: an empty one carries no section of any
// Godement term, the empty family covering it; a nonempty one is a finite
// intersection of members, de Rham acyclic by hypothesis, hence Godement
// acyclic (GodementExactWhereDeRhamExact).
var DeRhamAcyclicCoverLeray = deRhamAcyclicCoverLerayThm{family.Add(registry.ProofEntry{
	Name: "DeRhamAcyclicCoverLeray",
	Key:  "prop_d09cda6711424551",
	Build: family.Sections(Statement{
		Binders: "∀M:smooth_manifold_on(A). ∀U:set(A). ∀𝒮:set(set(A)).",
		Hypotheses: []string{
			"de_rham_acyclic_cover(M, U, 𝒮)",
		},
		Conclusion: "open_inclusions(U, 𝒮) ∈ open_site_coverage(M.topology, U) ∧ " +
			"(∀q:num. " +
			"∃N:set(prod(num, num → prod(morphism_triple(set(A), bool), morphism_triple(set(A), bool)))). " +
			"    overlap_decomposition(open_site(M.topology), open_inclusions(U, 𝒮), q, N) ∧ " +
			"    (∀t:prod(num, num → prod(morphism_triple(set(A), bool), morphism_triple(set(A), bool))). " +
			"    ∀m:num. " +
			"        t ∈ N ∧ 0 < m ⇒ " +
			"        cocycles(«godement»(overlap_source(open_site(M.topology), t)), m) = " +
			"        coboundaries(«godement»(overlap_source(open_site(M.topology), t)), m))) ∧ " +
			"(∀p:num. " +
			"    module_isomorphism(real_ring, " +
			"        cohomology_module(site_cech_complex(real_ring, " +
			"                open_site(M.topology), " +
			"                «realConstants», " +
			"                «constantRestrict», " +
			"                open_inclusions(U, 𝒮)), " +
			"            p), " +
			"        «sheafCohomology»(U, p), " +
			"        leray_comparison(real_ring, " +
			"            open_site(M.topology), " +
			"            ⋃M.topology, " +
			"            open_site_lifts, " +
			"            «push», " +
			"            «realConstants», " +
			"            «constantRestrict», " +
			"            U, " +
			"            open_inclusions(U, 𝒮), " +
			"            p))) ∧ " +
			"(∀𝒱:set(set(A)). " +
			"    finite(𝒱) ∧ ¬(𝒱 = ∅) ∧ 𝒱 ⊆ 𝒮 ∧ ¬(⋂𝒱 = ∅) ∧ connected_in(M.topology, ⋂𝒱) ⇒ " +
			"    module_isomorphism(real_ring, " +
			"        regular_module(real_ring), " +
			"        «realConstants»(⋂𝒱), " +
			"        λa:real. λx:A. COND(x ∈ ⋂𝒱, a, regular_module(real_ring).zero)))",
	}, func(ctx *Script, headline string) *GoalStackNode {
		return ctx.Theorem(headline, func(
			a *Argument,
			manifold Fact,
			U *Expr[Set[A]],
			𝒮 *Expr[Set[Set[A]]],
			cover Fact,
		) {
			M := a.TermAs[smooth_manifold.ManifoldOps[A]]("M")
			T := a.TermAs[Set[Set[A]]]("M.topology")
			topology := smooth_manifold.SmoothManifoldTopology.Read(manifold)
			covering := a.Conjuncts(
				a.Unfolded(cover, DeRhamAcyclicCoverDef),
				"the members of 𝒮 are open sets",
				"whose union is U",
				"and whose nonempty finite intersections have no de Rham cohomology in positive degrees")
			open, union, acyclic := covering[0], covering[1], covering[2]
			uOpen := a.Have(
				"U is open",
				"U ∈ M.topology",
				By(manifold, cover, At(DeRhamAcyclicCoverOpen, M, U, 𝒮)))
			covers := a.Have(
				"the inclusions of the members cover U in the open site",
				"open_inclusions(U, 𝒮) ∈ open_site_coverage(M.topology, U)",
				By(uOpen, open, union, open_site.OpenCoverInclusions.At(T, U, 𝒮)))
			decomposable := a.Have(
				"the open covers form a decomposable coverage",
				"decomposable_coverage(open_site(M.topology), open_site_coverage(M.topology))",
				By(open_site.OpenCoverOverlapComponents.Read(topology)))
			points := a.Have(
				"whose points, those of the space, are conservative",
				"conservative_points(open_site(M.topology), "+
					"    open_site_coverage(M.topology), "+
					"    ⋃M.topology, "+
					"    open_site_lifts, "+
					"    «push»)",
				By(open_site.OpenSiteConservativePoints.Read(topology)))
			constants := a.Have(
				"the locally constant real functions are a sheaf of real modules on the open site",
				"module_site_sheaf(real_ring, "+
					"    open_site(M.topology), "+
					"    open_site_coverage(M.topology), "+
					"    «realConstants», "+
					"    «constantRestrict»)",
				By(open_site.LocallyConstantRealSheaf.Read(topology)))
			object := a.MemberOf[on.Any](U, a.Have(
				"U is an object of the open site",
				"U ∈ open_site(M.topology).objects",
				By(uOpen, open_site.OpenSiteParts.At(T))))
			arrows := a.Have(
				"each member's inclusion is an arrow of the open site into U",
				Statement{
					Binders:    "∀f:morphism_triple(set(A), bool).",
					Hypotheses: []string{"f ∈ open_inclusions(U, 𝒮)"},
					Conclusion: "f ∈ open_site(M.topology).morphisms ∧ f.target = U",
				},
				By(
					object,
					covers,
					cech_complex.DecomposableCoverageCoverage.Read(decomposable),
					site.CoveringFamilyArrows.At(
						a.TermAs[category.CategoryOps[Set[A], openArrow]]("open_site(M.topology)"),
						a.TermAs[Fun2[Set[A], Set[openArrow], Bool]]("open_site_coverage(M.topology)"),
						U,
						a.TermAs[Set[openArrow]]("open_inclusions(U, 𝒮)")),
					set_basic.SubsetDef,
					open_site.OpenSiteParts.At(T)))
			emptyObject := a.Have(
				"the empty set is an object of the open site, covered by the empty family",
				"∅ ∈ open_site(M.topology).objects ∧ ∅ ∈ open_site_coverage(M.topology, ∅)",
				BySets(
					topological_space.EmptyOpen.Read(topology),
					open_site.OpenSiteParts.At(T),
					open_site.OpenSiteCoverageDef.At(T, a.TermAs[Set[A]]("∅"))))
			overlaps := a.Have(
				"in each degree the overlaps decompose into the representative tuples, "+
					"over whose sources the Godement complex is exact in positive degrees",
				"∀q:num. "+
					"∃N:set(prod(num, num → prod(morphism_triple(set(A), bool), morphism_triple(set(A), bool)))). "+
					"    overlap_decomposition(open_site(M.topology), open_inclusions(U, 𝒮), q, N) ∧ "+
					"    (∀t:prod(num, num → prod(morphism_triple(set(A), bool), morphism_triple(set(A), bool))). "+
					"    ∀m:num. "+
					"        t ∈ N ∧ 0 < m ⇒ "+
					"        cocycles(«godement»(overlap_source(open_site(M.topology), t)), m) = "+
					"        coboundaries(«godement»(overlap_source(open_site(M.topology), t)), m))",
				Derive(func(b *Argument) {
					q := b.FixAs[Nat]("q")
					b.Take(b.TermAs[Set[overlapTuple]](
						"{open_overlap_tuple(q, f) | " +
							"    f:(num → morphism_triple(set(A), bool)) | " +
							"    ∀j:num. j ≤ q ⇒ f(j) ∈ open_inclusions(U, 𝒮)}"))
					b.Show(
						"the representative tuples of the members' inclusions",
						SplitConj(
							Case(
								"decompose the overlaps of degree q",
								By(arrows, topology, open_site.OpenCoverOverlapComponents.At[A, openArrow](T))),
							Case(
								"and lie over intersections where the Godement complex is exact",
								Derive(func(c *Argument) {
									c.FixAs[overlapTuple]("t")
									c.FixAs[Nat]("m")
									given := c.Conjuncts(
										c.Assume(),
										"t is a representative tuple",
										"m is positive")
									_, tuple := c.ObtainAs[Fun[Nat, openArrow]](
										"t is the representative of the inclusions f(0), …, f(q) of members",
										"∃f:num → morphism_triple(set(A), bool). "+
											"    t = open_overlap_tuple(q, f) ∧ (∀j:num. j ≤ q ⇒ f(j) ∈ open_inclusions(U, 𝒮))",
										BySets(given[0]))
									at := c.Conjuncts(
										tuple,
										"t is the representative of f",
										"each f(j) is the inclusion of a member")
									source := c.Have(
										"t lies over the intersection of the sources of f(0), …, f(q)",
										"overlap_source(open_site(M.topology), t) = ⋂{f(j).source | j:num | j ≤ q}",
										Simp(
											Fwd(at[0]),
											Fwd(cech_complex.OverlapSourceDef),
											Fwd(open_site.OpenOverlapTupleDef),
											Fwd(pairs.Snd)),
										By(nat_order.ZeroLessEq, pairs.Snd, category.TripleSourceDef))
									nonempty := c.Unless(
										c.TermAs[Bool]("⋂{f(j).source | j:num | j ≤ q} = ∅"),
										"over the empty set the Godement complex has one cochain in each degree",
										Given(func(d *Argument, empty Fact) {
											d.Show(
												"the empty family covers the empty set",
												By(
													empty,
													source,
													emptyObject,
													constants,
													site.ModuleSheafPresheaf,
													cech_complex.DecomposableCoverageCoverage.Read(decomposable),
													site_points.ConservativePointsArePoints.Read(points),
													sheaf_cohomology.EmptyCoverGodementExact))
										}))
									sourcesIn := c.Have(
										"each f(j) is the inclusion of a member, so its source is a member",
										"∀j:num. j ≤ q ⇒ f(j).source ∈ 𝒮",
										Derive(func(d *Argument) {
											d.FixAs[Nat]("j")
											below := d.Assume()
											_, inclusion := d.ObtainAs[Set[A]](
												"f(j) is the inclusion of a member V",
												"∃V:set(A). f(j) = mk_morphism(V, U, ⊤) ∧ V ∈ 𝒮",
												BySets(below, at[1], open_site.OpenInclusionsDef.At(U, 𝒮)))
											parts := d.Conjuncts(
												inclusion,
												"f(j) is the inclusion of V",
												"V is a member")
											d.Show(
												"the source of the inclusion of V is V",
												Simp(Fwd(parts[0]), Fwd(category.TripleSourceDef)),
												By(parts[1]))
										}))
									sources := c.Have(
										"the sources of f(0), …, f(q) form a finite nonempty subfamily of 𝒮",
										"finite({f(j).source | j:num | j ≤ q}) ∧ "+
											"¬({f(j).source | j:num | j ≤ q} = ∅) ∧ "+
											"{f(j).source | j:num | j ≤ q} ⊆ 𝒮",
										SplitConjAll(
											Case(
												"finite, the image of 0, …, q",
												BySets(
													num_segment.FiniteBelow.At(q),
													finite_set.FiniteImageExpand.At(
														c.TermAs[Fun[Nat, Set[A]]]("λj:num. f(j).source"),
														c.TermAs[Set[Nat]]("{x:num | x ≤ q}")))),
											Case(
												"nonempty, holding the source of f(0)",
												BySets(nat_order.ZeroLessEq.At(q))),
											Case(
												"and inside 𝒮",
												BySets(sourcesIn))))
									meetOpen := c.Have(
										"their intersection is open",
										"⋂{f(j).source | j:num | j ≤ q} ∈ M.topology",
										By(
											manifold,
											cover,
											sources,
											At(DeRhamAcyclicCoverIntersectionOpen,
												M,
												U,
												𝒮,
												c.TermAs[Set[Set[A]]]("{f(j).source | j:num | j ≤ q}"))))
									shift := c.Have(
										"m is the successor of m − 1",
										"m - 1 + 1 = m",
										ByArith(given[1]))
									deRhamExact := c.Have(
										"the de Rham complex over the intersection is exact in degree m",
										"cochain_exact_at(de_rham_sheaf(M, ⋂{f(j).source | j:num | j ≤ q}), m)",
										Simp(Fwd(cochain_complex.CochainExactAtDef)),
										By(nonempty, acyclic.At(c.Term("{f(j).source | j:num | j ≤ q}"), c.Term("m - 1")), shift, sources))
									godementExact := c.Have(
										"hence so is the Godement complex",
										"cochain_exact_at(«godement»(⋂{f(j).source | j:num | j ≤ q}), m)",
										By(
											manifold,
											meetOpen,
											deRhamExact,
											GodementExactWhereDeRhamExact.At(
												M,
												c.TermAs[Set[A]]("⋂{f(j).source | j:num | j ≤ q}"),
												c.TermAs[Nat]("m"))))
									c.Show(
										"over the source of t, which is that intersection",
										source.Rw(),
										By(c.Unfolded(godementExact, cochain_complex.CochainExactAtDef)))
								}))))
				}))
			leray := a.Have(
				"so Leray's comparison is an isomorphism in every degree",
				"∀p:num. "+
					"    module_isomorphism(real_ring, "+
					"        cohomology_module(site_cech_complex(real_ring, "+
					"                open_site(M.topology), "+
					"                «realConstants», "+
					"                «constantRestrict», "+
					"                open_inclusions(U, 𝒮)), "+
					"            p), "+
					"        «sheafCohomology»(U, p), "+
					"        leray_comparison(real_ring, "+
					"            open_site(M.topology), "+
					"            ⋃M.topology, "+
					"            open_site_lifts, "+
					"            «push», "+
					"            «realConstants», "+
					"            «constantRestrict», "+
					"            U, "+
					"            open_inclusions(U, 𝒮), "+
					"            p))",
				Derive(func(b *Argument) {
					p := b.FixAs[Nat]("p")
					b.Show(
						"Leray's theorem on the decomposable coverage of the open site, with its conservative points",
						By(
							points,
							constants,
							covers,
							overlaps,
							sheaf_cech_comparison.LerayAcyclicCover.Read(decomposable).At(
								b.TermAs[module_record.RingOps[Real]]("real_ring"),
								b.TermAs[Set[A]]("⋃M.topology"),
								b.TermAs[Fun3[A, Set[A], Bool, Bool]]("open_site_lifts"),
								b.TermAs[Fun3[A, openArrow, Bool, Bool]]("«push»"),
								b.TermAs[Fun[Set[A], module_record.ModuleOps[Real, Fun[A, Real]]]]("«realConstants»"),
								b.TermAs[Fun2[openArrow, Fun[A, Real], Fun[A, Real]]]("«constantRestrict»"),
								object,
								b.TermAs[Set[openArrow]]("open_inclusions(U, 𝒮)"),
								p)))
				}))
			connected := a.Have(
				"on a nonempty connected finite intersection of members "+
					"the locally constant functions are the constants",
				Statement{
					Binders: "∀𝒱:set(set(A)).",
					Hypotheses: []string{
						"finite(𝒱)",
						"¬(𝒱 = ∅)",
						"𝒱 ⊆ 𝒮",
						"¬(⋂𝒱 = ∅)",
						"connected_in(M.topology, ⋂𝒱)",
					},
					Conclusion: "module_isomorphism(real_ring, " +
						"    regular_module(real_ring), " +
						"    «realConstants»(⋂𝒱), " +
						"    λa:real. λx:A. COND(x ∈ ⋂𝒱, a, regular_module(real_ring).zero))",
				},
				Derive(func(b *Argument) {
					V := b.FixAs[Set[Set[A]]]("𝒱")
					given := b.Assume()
					meets := b.Conjuncts(
						given,
						"𝒱 is finite",
						"𝒱 is nonempty",
						"𝒱 lies in 𝒮",
						"⋂𝒱 is nonempty",
						"⋂𝒱 is connected")
					isOpen := b.Have(
						"⋂𝒱 is open",
						"⋂𝒱 ∈ M.topology",
						By(
							manifold,
							cover,
							meets[0],
							meets[1],
							meets[2],
							At(DeRhamAcyclicCoverIntersectionOpen, M, U, 𝒮, V)))
					b.Show(
						"the locally constant real functions on a nonempty connected open set are the constants",
						By(
							isOpen,
							given,
							topology,
							real_ring.CommRingOn,
							module.RegularModuleOn.Read(real_ring.CommRingOn),
							open_site.LocallyConstantSheaf.At(
								b.TermAs[module_record.RingOps[Real]]("real_ring"),
								T,
								b.TermAs[module_record.ModuleOps[Real, Real]]("regular_module(real_ring)"))))
				}))
			a.Show(
				"the cover, its acyclic overlaps, Leray's isomorphism, "+
					"and the constants on connected intersections",
				By(covers, overlaps, leray, connected))
		})
	}),
	Reading: "The covering family is the inclusions of the members of 𝒮, one for " +
		"each member. The second clause is LerayAcyclicCover's hypothesis on that " +
		"family, in the form LerayComparisonRefinement reads it; empty intersections " +
		"are among the overlaps and need no hypothesis. U ∈ M.topology is not asked, U " +
		"being ⋃𝒮. Connectedness is asked of each intersection the last clause reads: " +
		"with it the Čech complex of the cover is the real cochain complex of its nerve.",
})}

// DeRhamAcyclicCoverRefinement — the Čech cohomology of a de Rham acyclic
// cover does not depend on the cover: refining one such cover of U by another
// is an isomorphism on the Čech cohomology of the locally constant real
// functions, through which Leray's comparisons agree. It is
// LerayRefinementIsomorphism on the open site: both covers cover U there with
// acyclic overlaps (DeRhamAcyclicCoverLeray), the locally constant functions
// are a sheaf, and the open covers are a decomposable coverage with
// conservative points.
var DeRhamAcyclicCoverRefinement = deRhamAcyclicCoverRefinementThm{family.Add(registry.ProofEntry{
	Name: "DeRhamAcyclicCoverRefinement",
	Key:  "prop_141906298d2cf2f7",
	Build: family.Theorem(Statement{
		Binders: "∀M:smooth_manifold_on(A). " +
			"∀U:set(A). " +
			"∀𝒮 𝒮':set(set(A)). " +
			"∀ρ:(morphism_triple(set(A), bool) → " +
			"        prod(morphism_triple(set(A), bool), morphism_triple(set(A), bool))). " +
			"∀k:num.",
		Hypotheses: []string{
			"de_rham_acyclic_cover(M, U, 𝒮)",
			"de_rham_acyclic_cover(M, U, 𝒮')",
			"site_refinement(open_site(M.topology), open_inclusions(U, 𝒮), open_inclusions(U, 𝒮'), ρ)",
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
			{Name: "cech", Text: "λ𝒲:set(set(A)). " +
				"    site_cech_complex(real_ring, " +
				"        open_site(M.topology), " +
				"        «realConstants», " +
				"        «constantRestrict», " +
				"        open_inclusions(U, 𝒲))"},
			{Name: "classRefinement", Text: "cohomology_map(«cech»(𝒮'), " +
				"    λm:num. " +
				"        site_cech_refinement(open_site(M.topology), " +
				"            «realConstants», " +
				"            open_inclusions(U, 𝒮'), " +
				"            ρ), " +
				"    k)"},
			{Name: "leray", Text: "λ𝒲:set(set(A)). " +
				"    leray_comparison(real_ring, " +
				"        open_site(M.topology), " +
				"        ⋃M.topology, " +
				"        open_site_lifts, " +
				"        «push», " +
				"        «realConstants», " +
				"        «constantRestrict», " +
				"        U, " +
				"        open_inclusions(U, 𝒲), " +
				"        k)"},
		},
	}, func(
		a *Argument,
		manifold Fact,
		U *Expr[Set[A]],
		𝒮, 𝒮ʹ *Expr[Set[Set[A]]],
		ρ *Arrow[openArrow, Prod[openArrow, openArrow]],
		k *Expr[Nat],
		cover, coverʹ, refines Fact,
	) {
		M := a.TermAs[smooth_manifold.ManifoldOps[A]]("M")
		T := a.TermAs[Set[Set[A]]]("M.topology")
		topology := smooth_manifold.SmoothManifoldTopology.Read(manifold)
		object := a.MemberOf[on.Any](U, a.Have(
			"U is an object of the open site, being open",
			"U ∈ open_site(M.topology).objects",
			By(manifold, cover, At(DeRhamAcyclicCoverOpen, M, U, 𝒮), open_site.OpenSiteParts.At(T))))
		leray := a.Conjuncts(
			GroupPremises(manifold, cover, DeRhamAcyclicCoverLeray.At(M, U, 𝒮)),
			"the inclusions of the members of 𝒮 cover U in the open site",
			"their overlaps are acyclic for the Godement resolution",
			"so Leray's comparison of 𝒮 is an isomorphism in every degree",
			"a connected overlap carries the constants")
		lerayʹ := a.Conjuncts(
			GroupPremises(manifold, coverʹ, DeRhamAcyclicCoverLeray.At(M, U, 𝒮ʹ)),
			"the inclusions of the members of 𝒮' cover U in the open site",
			"their overlaps are acyclic for the Godement resolution",
			"so Leray's comparison of 𝒮' is an isomorphism in every degree",
			"a connected overlap carries the constants")
		decomposable := a.Have(
			"the open covers form a decomposable coverage",
			"decomposable_coverage(open_site(M.topology), open_site_coverage(M.topology))",
			By(open_site.OpenCoverOverlapComponents.Read(topology)))
		points := a.Have(
			"whose points, those of the space, are conservative",
			"conservative_points(open_site(M.topology), "+
				"    open_site_coverage(M.topology), "+
				"    ⋃M.topology, "+
				"    open_site_lifts, "+
				"    «push»)",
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
					a.TermAs[Set[A]]("⋃M.topology"),
					a.TermAs[Fun3[A, Set[A], Bool, Bool]]("open_site_lifts"),
					a.TermAs[Fun3[A, openArrow, Bool, Bool]]("«push»"),
					a.TermAs[Fun[Set[A], module_record.ModuleOps[Real, Fun[A, Real]]]]("«realConstants»"),
					a.TermAs[Fun2[openArrow, Fun[A, Real], Fun[A, Real]]]("«constantRestrict»"),
					object,
					a.TermAs[Set[openArrow]]("open_inclusions(U, 𝒮)"),
					a.TermAs[Set[openArrow]]("open_inclusions(U, 𝒮')"),
					ρ,
					k)))
	}),
	Reading: "A refinement enters through ρ, a choice of a member of 𝒮 above each member of 𝒮'; " +
		"neither the isomorphism nor the equation depends on it. U ∈ M.topology is not asked, U being ⋃𝒮.",
})}
