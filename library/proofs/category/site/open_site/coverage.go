// coverage.go — covers of a family of open sets closed under intersections

package open_site

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/category/category"
	"github.com/euc-ai/xugo/library/proofs/category/preorder_category"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/relations/order"
	"github.com/euc-ai/xugo/library/proofs/topology/topological_space"
	"github.com/euc-ai/xugo/library/registry"
)

// OpenTopologyCoverage — covers of an intersection-closed family of open sets form a site coverage.
// The singleton cover gives the identity family, intersections refine a cover
// over a smaller open, and taking the union of covers of the members covers
// the original open set.
var OpenTopologyCoverage = openTopologyCoverageThm{family.Add(registry.ProofEntry{
	Name: "OpenTopologyCoverage",
	Key:  "prop_9d779e215adc564f",
	Build: family.Theorem(Statement{
		Binders:    "∀T:set(set(A)).",
		Hypotheses: []string{"∀V W:set(A). V ∈ T ∧ W ∈ T ⇒ V ∩ W ∈ T"},
		Conclusion: "coverage(open_site(T), open_site_coverage(T))",
	}, func(a *Argument, T *Expr[Set[Set[A]]], intersections Fact) {
		parts := OpenSiteParts.At(T)
		a.Show(
			"open covers give a coverage of the category of inclusions",
			Unfold(site.CoverageDef),
			SplitConjAll(
				Case(
					"the inclusion order gives a category",
					Simp(Fwd(OpenSiteDef)),
					Derive(func(b *Argument) {
						relation := b.TermAs[Fun2[Set[A], Set[A], Bool]]("λU:set(A). λV:set(A). U ⊆ V")
						b.Show(
							"inclusion is a preorder",
							By(order.SubsetPreorder, preorder_category.PreorderCategory.At(relation, T)))
					})),
				Case(
					"each arrow of a covering family has the covered open as its target",
					Derive(func(b *Argument) {
						b.FixAs[Set[A]]("U")
						b.FixAs[Set[inclusion]]("S")
						b.FixAs[inclusion]("f")
						conditions := b.Assume()
						covering := b.Simplified(conditions, Fwd(OpenSiteCoverageDef))
						b.Show(
							"the covering family consists of morphisms into U",
							BySets(covering))
					})),
				Case(
					"an open set covers itself",
					Derive(func(b *Argument) {
						U := b.FixAs[Set[A]]("U")
						open := b.Assume()
						singleton := b.Have(
							"the singleton of U is an open cover of U",
							"{U} ⊆ T ∧ ⋃{U} = U",
							BySets(open))
						inclusions := b.Have(
							"the inclusions of the singleton cover consist of the inclusion of U in itself",
							"open_inclusions(U, {U}) = {«incl»(U, U)}",
							Simp(Fwd(OpenInclusionsDef)),
							BySets())
						b.Show(
							"the singleton inclusion family covers U",
							By(
								Normalized,
								open,
								singleton,
								inclusions,
								OpenCoverInclusions.At(T, U, b.TermAs[Set[Set[A]]]("{U}"))))
					})),
				Case(
					"the traces of a cover on a smaller open set refine the cover",
					Derive(func(b *Argument) { openCoverPullback(b, T, intersections, parts) })),
				Case(
					"the covering families of the members of a cover compose to a cover",
					Derive(func(b *Argument) { openCoverCompose(b, parts) })),
			))
	}),
})}

// OpenSiteCoverage — the open covers of a topology form a coverage,
// and sheaves on that site are the sheaves on the topology.
var OpenSiteCoverage = openSiteCoverageThm{family.Add(registry.ProofEntry{
	Name: "OpenSiteCoverage",
	Key:  "prop_d1989c0fd31f408a",
	Build: family.Theorem(Statement{
		Binders:    "∀T:set(set(A)).",
		Hypotheses: []string{"is_topology(T)"},
		Conclusion: "coverage(open_site(T), open_site_coverage(T)) ∧ " +
			"(∀F:(set(A) → set(D)). ∀res:(morphism_triple(set(A), bool) → D → D). " +
			"    site_sheaf(open_site(T), open_site_coverage(T), F, res) ⇔ " +
			"    sheaf(T, F, λU:set(A). λV:set(A). res(«incl»(V, U))))",
	}, func(a *Argument, T *Expr[Set[Set[A]]], topology topological_space.IsTopologyFact[on.T]) {
		a.Show(
			"open covers define a coverage and its sheaf condition is the topological one",
			SplitConj(
				Case(
					"open sets are closed under binary intersections",
					By(topological_space.InterOpen.Read(topology), OpenTopologyCoverage.At(T))),
				Case(
					"restriction along the inclusions identifies the sheaf conditions",
					Derive(func(b *Argument) {
						F := b.FixAs[Fun2[Set[A], D, Bool]]("F")
						res := b.FixAs[Fun2[inclusion, D, D]]("res")
						b.Show(
							"for this family and restriction map the sheaf conditions agree",
							By(topology, At(OpenSiteSheaf, T, F, res)))
					}))))
	}),
})}

func openCoverPullback(
	a *Argument,
	T *Expr[Set[Set[A]]],
	intersections Fact,
	parts Fact,
) {
	a.FixAs[Set[A]]("U")
	a.FixAs[Set[inclusion]]("S")
	a.FixAs[inclusion]("g")
	hypotheses := a.Assume()
	smaller := a.Have(
		"the source of g is open and lies in U",
		"g.source ∈ T ∧ g.source ⊆ U",
		BySets(hypotheses))
	cover := a.Simplified(hypotheses, Fwd(OpenSiteCoverageDef))
	ends := a.Have(
		"each member has open source and target U",
		"∀f:morphism_triple(set(A), bool). f ∈ S ⇒ f.source ∈ T ∧ f.target = U",
		BySets(cover))
	points := a.Have(
		"each point of U lies in the source of a member",
		"∀x:A. x ∈ U ⇒ ∃f:morphism_triple(set(A), bool). f ∈ S ∧ x ∈ f.source",
		BySets(cover))
	neighborhoods := a.Have(
		"each point of the smaller open lies in the trace of a member",
		Statement{
			Binders:    "∀x:A.",
			Hypotheses: []string{"x ∈ g.source"},
			Conclusion: "∃B:set(A). " +
				"    B ∈ T ∧ x ∈ B ∧ B ⊆ g.source ∧ (∃f:morphism_triple(set(A), bool). f ∈ S ∧ B ⊆ f.source)",
		},
		Derive(func(b *Argument) {
			x := b.FixAs[A]("x")
			inSmaller := b.Assume()
			f, member := b.ObtainAs[inclusion](
				"a member of S whose source contains x",
				"∃f:morphism_triple(set(A), bool). f ∈ S ∧ x ∈ f.source",
				BySets(inSmaller, smaller, points.At(x)))
			source := b.TermAs[Set[A]]("g.source")
			memberSource := b.TermAs[Set[A]]("f.source")
			b.Take(b.TermAs[Set[A]]("g.source ∩ f.source"))
			b.Show(
				"the intersection is an open neighborhood contained in both sources",
				SplitConjAll(
					Case(
						"the family is closed under binary intersections",
						By(smaller, member, ends.At(f), intersections.At(source, memberSource))),
					Case(
						"the intersection contains x",
						BySets(inSmaller, member)),
					Case(
						"the intersection lies in the smaller open",
						BySets()),
					Case(
						"the intersection lies in the source of the chosen member",
						Derive(func(c *Argument) {
							c.Take(f)
							c.Show(
								"the chosen member contains the trace",
								BySets(member))
						})),
				))
		}))
	R, refinement := a.ObtainAs[Set[inclusion]](
		"the refining covering family over the source of g",
		"∃R:set(morphism_triple(set(A), bool)). "+
			"    R ∈ open_site_coverage(T, g.source) ∧ "+
			"    (∀h:morphism_triple(set(A), bool). "+
			"        h ∈ R ⇒ ∃f:morphism_triple(set(A), bool). f ∈ S ∧ h.source ⊆ f.source)",
		By(
			smaller,
			neighborhoods,
			InclusionsCovering.At(T, a.TermAs[Set[A]]("g.source"),
				a.TermAs[Fun[Set[A], Bool]]("λB:set(A). ∃f:morphism_triple(set(A), bool). f ∈ S ∧ B ⊆ f.source"))))
	refines := a.Conjuncts(
		refinement,
		"R covers the source of g",
		"each source in R lies in a source in S")
	a.Take(R)
	a.Show(
		"the inclusions over the smaller open factor through the original cover",
		SplitConj(
			Case(
				"the refining family covers the smaller open",
				By(refines[0])),
			Case(
				"a trace factors through a member containing it",
				Derive(func(b *Argument) {
					h := b.FixAs[inclusion]("h")
					inRefinement := b.Assume()
					openSource := b.Have(
						"the source of h is open",
						"h.source ∈ T",
						BySets(inRefinement, b.Simplified(refines[0], Fwd(OpenSiteCoverageDef))))
					f, member := b.ObtainAs[inclusion](
						"a member f of the original cover with source containing the source of h",
						"∃f:morphism_triple(set(A), bool). f ∈ S ∧ h.source ⊆ f.source",
						By(inRefinement, refines[1].At(h)))
					placed := b.Have(
						"the inclusion of the smaller source into the larger is a site morphism",
						"«incl»(h.source, f.source) ∈ open_site(T).morphisms",
						By(openSource, member, ends.At(f), parts))
					b.Take(f)
					b.Take(b.TermAs[inclusion]("«incl»(h.source, f.source)"))
					b.Show(
						"both composites are inclusions of the same open into U",
						Simp(Fwd(category.TripleSourceDef), Fwd(category.TripleTargetDef)),
						By(Normalized, member, placed, ends.At(f), hypotheses))
				})),
		))
}

func openCoverCompose(a *Argument, parts Fact) {
	a.FixAs[Set[A]]("U")
	a.FixAs[Set[inclusion]]("S")
	a.FixAs[Fun[inclusion, Set[inclusion]]]("Q")
	hypotheses := a.Assume()
	cover := a.Simplified(hypotheses, Fwd(OpenSiteCoverageDef))
	ends := a.Have(
		"the original members have open sources in U and target U",
		"∀f:morphism_triple(set(A), bool). f ∈ S ⇒ f.source ∈ T ∧ f.target = U ∧ f.source ⊆ U",
		BySets(cover))
	points := a.Have(
		"the original members cover the points of U",
		"∀x:A. x ∈ U ⇒ ∃f:morphism_triple(set(A), bool). f ∈ S ∧ x ∈ f.source",
		BySets(cover))
	innerSources := a.Have(
		"the sources in each inner cover are open inside the source they cover",
		"∀f h:morphism_triple(set(A), bool). f ∈ S ∧ h ∈ Q(f) ⇒ h.source ∈ T ∧ h.source ⊆ f.source",
		BySets(cover))
	innerPoints := a.Have(
		"each inner family covers the points of its target",
		Statement{
			Binders:    "∀f:morphism_triple(set(A), bool). ∀x:A.",
			Hypotheses: []string{"f ∈ S", "x ∈ f.source"},
			Conclusion: "∃h:morphism_triple(set(A), bool). h ∈ Q(f) ∧ x ∈ h.source",
		},
		BySets(cover))
	_, compositeDef := a.LetAs[Set[inclusion]](
		"R",
		"{«incl»(h.source, f.target) | "+
			"    f:morphism_triple(set(A), bool), "+
			"    h:morphism_triple(set(A), bool) | "+
			"    f ∈ S ∧ h ∈ Q(f)}")
	composites := a.Have(
		"the composed family consists of the composite of an inner arrow and an original arrow",
		"∀k:morphism_triple(set(A), bool). "+
			"    k ∈ R ⇔ ∃f h:morphism_triple(set(A), bool). f ∈ S ∧ h ∈ Q(f) ∧ k = «incl»(h.source, f.target)",
		compositeDef.Rw(),
		BySets())
	into := a.Have(
		"each composed arrow is a morphism into U",
		"∀k:morphism_triple(set(A), bool). k ∈ R ⇒ k ∈ open_site(T).morphisms ∧ k.target = U",
		Derive(func(b *Argument) {
			k := b.FixAs[inclusion]("k")
			member := b.Assume()
			f, h, pair := b.Obtain2As[inclusion, inclusion](
				"the outer and inner arrows of the composite",
				"∃f h:morphism_triple(set(A), bool). f ∈ S ∧ h ∈ Q(f) ∧ k = «incl»(h.source, f.target)",
				By(member, composites.At(k)))
			reaches := b.Have(
				"the inner source is an open subset of U, the outer target",
				"h.source ∈ T ∧ h.source ⊆ U ∧ f.target = U",
				BySets(pair, innerSources.At(f, h), ends.At(f)))
			inclusion := b.Have(
				"the composite is the inclusion of the inner source into U",
				"k = «incl»(h.source, U)",
				By(Normalized, pair, reaches))
			b.Show(
				"the composite has open ends and source inside U",
				inclusion.Rw(),
				By(hypotheses, reaches, parts))
		}))
	sources := a.Have(
		"the sources of the composed family cover exactly the points of U",
		"∀x:A. x ∈ U ⇔ ∃k:morphism_triple(set(A), bool). k ∈ R ∧ x ∈ k.source",
		Derive(func(b *Argument) {
			x := b.FixAs[A]("x")
			b.Iff()
			b.Forward(
				"a point of U lies in an inner source",
				func(c *Argument, inU Fact) {
					f, outer := c.ObtainAs[inclusion](
						"an original member whose source contains x",
						"∃f:morphism_triple(set(A), bool). f ∈ S ∧ x ∈ f.source",
						By(inU, points.At(x)))
					h, inner := c.ObtainAs[inclusion](
						"an inner member whose source contains x",
						"∃h:morphism_triple(set(A), bool). h ∈ Q(f) ∧ x ∈ h.source",
						By(outer, innerPoints.At(f, x)))
					k := c.TermAs[inclusion]("«incl»(h.source, f.target)")
					pair := c.Have(
						"the outer and inner inclusions compose to an arrow of R",
						"∃i j:morphism_triple(set(A), bool). "+
							"    i ∈ S ∧ j ∈ Q(i) ∧ «incl»(h.source, f.target) = «incl»(j.source, i.target)",
						Derive(func(d *Argument) {
							d.Take(f)
							d.Take(h)
							d.Show(
								"the chosen arrows give the composite",
								By(outer, inner))
						}))
					c.Take(k)
					c.Show(
						"the composite has the inner source",
						Simp(Fwd(category.TripleSourceDef)),
						By(inner, pair, composites.At(k)))
				})
			b.Backward(
				"the source of every composite lies in U",
				func(c *Argument, inSource Fact) {
					k, member := c.UnpackAs[inclusion](inSource, "k")
					subset := c.Have(
						"an arrow into U has source inside U",
						"k.source ⊆ U",
						By(member, into.At(k), parts))
					c.Show(
						"the point therefore lies in U",
						BySets(member, subset))
				})
		}))
	a.Show(
		"the composed family consists of inclusions into U and its sources cover U",
		Simp(Fwd(OpenSiteCoverageDef)),
		BySets(into, sources))
}
