// topological_sheaf.go — the two sheaf conditions agree under the
// correspondence between opens and inclusions into the open they cover.

package open_site

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/category/category"
	"github.com/euc-ai/xugo/library/proofs/category/preorder_category"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/relations/order"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/topology/presheaf"
	"github.com/euc-ai/xugo/library/proofs/topology/topological_space"
	"github.com/euc-ai/xugo/library/registry"
)

// OpenSiteSheaf — a sheaf on the open site is a sheaf on the topology,
// with restriction along inclusions. Agreement on an overlap is equivalent
// to agreement on each open set mapping to both members of the cover.
var OpenSiteSheaf = openSiteSheafThm{family.Add(registry.ProofEntry{
	Name: "OpenSiteSheaf",
	Key:  "prop_d5f575c51004bd2d",
	Build: family.Sections(Statement{
		Binders:    "∀T:set(set(A)). ∀F:(set(A) → set(D)). ∀res:(morphism_triple(set(A), bool) → D → D).",
		Hypotheses: []string{"is_topology(T)"},
		Conclusion: "site_sheaf(open_site(T), open_site_coverage(T), F, res) ⇔ sheaf(T, F, «restriction»)",
		Abbrev: Abbrev{
			{Name: "restriction", Text: "λU:set(A). λV:set(A). res(«incl»(V, U))"},
			{Name: "sources", Text: "λS:set(morphism_triple(set(A), bool)). " +
				"    image(λf:morphism_triple(set(A), bool). f.source, S)"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		categoryOfOpens := ctx.Lemma("∀T:set(set(A)). category(open_site(T))",
			func(a *Argument, T *Expr[Set[Set[A]]]) {
				relation := a.TermAs[Fun2[Set[A], Set[A], Bool]]("λU:set(A). λV:set(A). U ⊆ V")
				a.Show(
					"inclusion on the open sets is a preorder",
					Simp(Fwd(OpenSiteDef)),
					By(order.SubsetPreorder, preorder_category.PreorderCategory.At(relation, T)))
			})
		inclusionFamily := ctx.Lemma(
			"∀U:set(A). ∀V:set(set(A)). ∀f:morphism_triple(set(A), bool). "+
				"    f ∈ open_inclusions(U, V) ⇔ f.source ∈ V ∧ f = «incl»(f.source, U)",
			func(a *Argument, U *Expr[Set[A]], V *Expr[Set[Set[A]]], f *Expr[inclusion]) {
				a.Do(Simp(Fwd(OpenInclusionsDef)))
				a.Iff()
				a.Forward(
					"an inclusion in the family comes from its source",
					func(b *Argument, inFamily Fact) {
						_, member := b.ObtainAs[Set[A]](
							"the open set whose inclusion is f",
							"∃W:set(A). f = «incl»(W, U) ∧ W ∈ V",
							BySets(inFamily))
						parts := b.Conjuncts(
							member,
							"f is the inclusion of W",
							"W belongs to the cover")
						b.Show(
							"the source of that inclusion is W",
							parts[0].Rw(),
							Simp(Fwd(category.TripleSourceDef)),
							By(parts[1]))
					})
				a.Backward(
					"the inclusion of a member belongs to the family",
					func(b *Argument, member Fact) {
						b.Show(
							"use the source as the member of the cover",
							BySets(member))
					})
			})
		sourcesCover := ctx.Lemma(Statement{
			Binders:    "∀T:set(set(A)). ∀U:set(A). ∀S:set(morphism_triple(set(A), bool)).",
			Hypotheses: []string{"S ∈ open_site_coverage(T, U)"},
			Conclusion: "(∀f:morphism_triple(set(A), bool). " +
				"    f ∈ S ⇒ f.source ∈ T ∧ f.source ⊆ U ∧ f = «incl»(f.source, U)) ∧ " +
				"«sources»(S) ⊆ T ∧ " +
				"⋃«sources»(S) = U",
		}, func(
			a *Argument,
			T *Expr[Set[Set[A]]],
			U *Expr[Set[A]],
			S *Expr[Set[inclusion]],
			covering Fact,
		) {
			cover := a.Simplified(covering, Fwd(OpenSiteCoverageDef))
			parts := OpenSiteParts.At(T)
			a.Show(
				"the sources constitute an open cover of U",
				SplitConjAll(
					Case(
						"each arrow is the inclusion of its open source into U",
						Derive(func(b *Argument) {
							b.FixAs[inclusion]("f")
							member := b.Assume()
							into := b.Have(
								"the covering arrow is a morphism into U",
								"f ∈ open_site(T).morphisms ∧ f.target = U",
								BySets(cover, member))
							b.Show(
								"every morphism is an inclusion",
								By(into, parts))
						})),
					Case(
						"all sources are open",
						BySets(cover)),
					Case(
						"their union is U",
						BySets(cover))))
		})
		sourceMembership := ctx.Lemma(Statement{
			Binders:    "∀T:set(set(A)). ∀U:set(A). ∀S:set(morphism_triple(set(A), bool)).",
			Hypotheses: []string{"S ∈ open_site_coverage(T, U)"},
			Conclusion: "∀W:set(A). W ∈ «sources»(S) ⇔ «incl»(W, U) ∈ S",
		}, func(
			a *Argument,
			T *Expr[Set[Set[A]]],
			U *Expr[Set[A]],
			S *Expr[Set[inclusion]],
			covering Fact,
		) {
			a.FixAs[Set[A]]("W")
			a.Iff()
			a.Forward(
				"the inclusion of a source is the arrow with that source",
				func(b *Argument, source Fact) {
					f, from := b.UnpackAs[inclusion](b.Simplified(source, Fwd(set_basic.InImage)), "f")
					arrows := b.Have(
						"the arrows in S are the inclusions of their sources",
						"∀k:morphism_triple(set(A), bool). k ∈ S ⇒ k.source ∈ T ∧ k.source ⊆ U ∧ k = «incl»(k.source, U)",
						By(covering, At(sourcesCover, T, U, S)))
					b.Show(
						"the chosen arrow is the inclusion of W",
						By(Normalized, from, arrows.At(f)))
				})
			a.Backward(
				"a covering inclusion supplies its source",
				func(b *Argument, member Fact) {
					b.Do(Simp(Fwd(set_basic.InImage)))
					b.Take(b.TermAs[inclusion]("«incl»(W, U)"))
					b.Show(
						"the inclusion has source W",
						Simp(Fwd(category.TripleSourceDef)),
						By(member))
				})
		})
		agreementBelowOverlap := ctx.Lemma(Statement{
			Binders: "∀T:set(set(A)). " +
				"∀F:(set(A) → set(D)). " +
				"∀r:(set(A) → set(A) → D → D). " +
				"∀U V W:set(A). " +
				"∀s t:D.",
			Hypotheses: []string{
				"presheaf(T, F, r)", "U ∈ T", "V ∈ T", "W ∈ T", "W ⊆ U", "W ⊆ V", "s ∈ F(U)", "t ∈ F(V)",
				"r(U, U ∩ V, s) = r(V, U ∩ V, t)",
			},
			Conclusion: "r(U, W, s) = r(V, W, t)",
		}, func(
			a *Argument,
			T *Expr[Set[Set[A]]],
			F *Arrow2[Set[A], D, Bool],
			r *Expr[Fun3[Set[A], Set[A], D, D]],
			U, V, W *Expr[Set[A]],
			s, t *Expr[D],
			sections, openU, openV, openW, inU, inV, atU, atV, agree Fact,
		) {
			intersection := a.TermAs[Set[A]]("U ∩ V")
			overlap := a.Have(
				"the overlap is open and contains W",
				"U ∩ V ∈ T ∧ U ∩ V ⊆ U ∧ U ∩ V ⊆ V ∧ W ⊆ U ∩ V",
				BySets(
					openU,
					openV,
					inU,
					inV,
					At(topological_space.InterOpen.Read(presheaf.Topology.Read(sections)), U, V)))
			twice := presheaf.RestrictTwice.Read(sections)
			a.Show(
				"restrict both equal sections from the overlap to W",
				By(
					openU,
					openV,
					openW,
					atU,
					atV,
					agree,
					overlap,
					At(twice, U, intersection, W, s),
					At(twice, V, intersection, W, t)))
		})
		return ctx.Theorem(headline, func(a *Argument, T *Expr[Set[Set[A]]], F *Arrow2[Set[A], D, Bool],
			res *Arrow2[inclusion, D, D], topology topological_space.IsTopologyFact[on.T]) {
			C := a.TermAs[category.CategoryOps[Set[A], inclusion]]("open_site(T)")
			J := a.TermAs[Fun2[Set[A], Set[inclusion], Bool]]("open_site_coverage(T)")
			r := a.TermAs[Fun3[Set[A], Set[A], D, D]]("«restriction»")
			parts := OpenSiteParts.At(T)
			a.Iff()
			a.Forward(
				"use the family of inclusions of a topological cover",
				func(b *Argument, sheaf Fact) {
					sections := b.Have(
						"restriction along inclusions is a presheaf on the topology",
						"presheaf(T, F, «restriction»)",
						By(topology, sheaf, site.SheafPresheaf.At(C, J, F, res), OpenSitePresheaf.At(T, F, res)))
					b.Show(
						"site locality and gluing give the topological sheaf laws",
						Simp(Fwd(presheaf.Sheaf)),
						SplitConjAll(
							Case(
								"the restrictions form a presheaf",
								By(sections)),
							Case(
								"sections agreeing on the covering inclusions are equal",
								Derive(func(c *Argument) {
									openSiteTopologicalLocality(c, T, F, res, C, J, sheaf, parts, inclusionFamily)
								})),
							Case(
								"glue the sections indexed by the covering inclusions",
								Derive(func(c *Argument) {
									openSiteTopologicalGluing(
										c, T, F, res, C, J, r, sheaf, parts, sections, inclusionFamily, agreementBelowOverlap)
								}))))
				})
			a.Backward(
				"use the open cover of sources of a site covering family",
				func(b *Argument, sheaf Fact) {
					b.Show(
						"topological locality and gluing give the site sheaf laws",
						Simp(Fwd(site.SiteSheafDef)),
						SplitConjAll(
							Case(
								"the restrictions along arrows form a site presheaf",
								Derive(func(c *Argument) {
									openSitePresheafFromTopology(c, T, parts, sheaf, At(categoryOfOpens, T))
								})),
							Case(
								"sections agreeing over the source opens are equal",
								Derive(func(c *Argument) {
									openSiteSiteLocality(c, T, sheaf, sourcesCover, sourceMembership)
								})),
							Case(
								"glue the sections indexed by the sources",
								Derive(func(c *Argument) {
									openSiteSiteGluing(c, T, topology, parts, sheaf, sourcesCover, sourceMembership)
								}))))
				})
		})
	}),
})}

func openSiteTopologicalLocality(
	a *Argument,
	T *Expr[Set[Set[A]]],
	F *Arrow2[Set[A], D, Bool],
	res *Arrow2[inclusion, D, D],
	C *Expr[category.CategoryOps[Set[A], inclusion]],
	J *Expr[Fun2[Set[A], Set[inclusion], Bool]],
	sheaf, parts Fact,
	inclusionFamily *GoalStackNode,
) {
	U := a.FixAs[Set[A]]("U")
	V := a.FixAs[Set[Set[A]]]("V")
	s := a.FixAs[D]("s")
	t := a.FixAs[D]("t")
	cover := a.Conjuncts(
		a.Assume(),
		"U is open",
		"the members are open",
		"the members cover U",
		"s is a section over U",
		"t is a section over U",
		"the restrictions agree over every member")
	agree := a.Have(
		"the restrictions agree along each covering inclusion",
		"∀f:morphism_triple(set(A), bool). f ∈ open_inclusions(U, V) ⇒ res(f, s) = res(f, t)",
		Derive(func(b *Argument) {
			f := b.FixAs[inclusion]("f")
			member := b.Assume()
			source := b.TermAs[Set[A]]("f.source")
			b.Show(
				"the arrow restricts to its source",
				By(Normalized, member, cover[5].At(source), At(inclusionFamily, U, V, f)))
		}))
	S := a.TermAs[Set[inclusion]]("open_inclusions(U, V)")
	a.Show(
		"the site locality law identifies the sections",
		By(
			cover[0],
			cover[1],
			cover[2],
			cover[3],
			cover[4],
			agree,
			sheaf,
			parts,
			OpenCoverInclusions.At(T, U, V),
			site.SheafSeparated.At(C, J, F, res, U, S, s, t)))
}

func openSiteTopologicalGluing(
	a *Argument,
	T *Expr[Set[Set[A]]],
	F *Arrow2[Set[A], D, Bool],
	res *Arrow2[inclusion, D, D],
	C *Expr[category.CategoryOps[Set[A], inclusion]],
	J *Expr[Fun2[Set[A], Set[inclusion], Bool]],
	r *Expr[Fun3[Set[A], Set[A], D, D]],
	sheaf, parts, sections Fact,
	inclusionFamily, agreementBelowOverlap *GoalStackNode,
) {
	U := a.FixAs[Set[A]]("U")
	V := a.FixAs[Set[Set[A]]]("V")
	a.FixAs[Fun[Set[A], D]]("g")
	cover := a.Conjuncts(
		a.Assume(),
		"U is open",
		"the members are open",
		"the members cover U",
		"each member carries a section",
		"the sections agree over the overlaps")
	S := a.TermAs[Set[inclusion]]("open_inclusions(U, V)")
	σ := a.TermAs[Fun[inclusion, D]]("λf:morphism_triple(set(A), bool). g(f.source)")
	familySections := a.Have(
		"each covering arrow carries the section over its source",
		Statement{
			Binders:    "∀f:morphism_triple(set(A), bool).",
			Hypotheses: []string{"f ∈ open_inclusions(U, V)"},
			Conclusion: "g(f.source) ∈ F(open_site(T).source(f))",
		},
		Derive(func(b *Argument) {
			f := b.FixAs[inclusion]("f")
			member := b.Assume()
			source := b.TermAs[Set[A]]("f.source")
			b.Show(
				"the source supplies the section over the arrow",
				By(member, parts, cover[3].At(source), At(inclusionFamily, U, V, f)))
		}))
	matching := a.Have(
		"the sections along covering arrows are compatible",
		Statement{
			Binders: "∀f f' h h':morphism_triple(set(A), bool).",
			Hypotheses: []string{
				"f ∈ open_inclusions(U, V)",
				"f' ∈ open_inclusions(U, V)",
				"h ∈ open_site(T).morphisms",
				"h' ∈ open_site(T).morphisms",
				"open_site(T).target(h) = open_site(T).source(f)",
				"open_site(T).target(h') = open_site(T).source(f')",
				"open_site(T).source(h) = open_site(T).source(h')",
				"open_site(T).compose(f, h) = open_site(T).compose(f', h')",
			},
			Conclusion: "res(h, g(f.source)) = res(h', g(f'.source))",
		},
		Derive(func(b *Argument) {
			f := b.FixAs[inclusion]("f")
			fPrime := b.FixAs[inclusion]("f'")
			b.FixAs[inclusion]("h")
			b.FixAs[inclusion]("h'")
			common := b.Assume()
			sourceF := b.TermAs[Set[A]]("f.source")
			sourceFPrime := b.TermAs[Set[A]]("f'.source")
			sourceH := b.TermAs[Set[A]]("h.source")
			members := b.Have(
				"the two covering sources are members of V",
				"f.source ∈ V ∧ f'.source ∈ V",
				By(common, At(inclusionFamily, U, V, f), At(inclusionFamily, U, V, fPrime)))
			opens := b.Have(
				"the two members are open",
				"f.source ∈ T ∧ f'.source ∈ T",
				BySets(members, cover[1]))
			first := b.Have(
				"the first test arrow includes an open source into its target",
				"h.source ∈ T ∧ h.source ⊆ h.target ∧ h = «incl»(h.source, h.target)",
				By(common, parts))
			second := b.Have(
				"the second test arrow includes its source into its target",
				"h'.source ⊆ h'.target ∧ h' = «incl»(h'.source, h'.target)",
				By(common, parts))
			ends := b.Have(
				"the test arrows have a common source and land in the two covering opens",
				"h.target = f.source ∧ h'.target = f'.source ∧ h.source = h'.source",
				By(common, parts))
			lower := b.Have(
				"the test arrows restrict both sections to a common open subset",
				"h.source ∈ T ∧ "+
					"h.source ⊆ f.source ∧ "+
					"h.source ⊆ f'.source ∧ "+
					"h = «incl»(h.source, f.source) ∧ "+
					"h' = «incl»(h.source, f'.source)",
				By(Normalized, first, second, ends))
			b.Show(
				"equality over the overlap gives equality over that smaller open",
				By(
					Normalized,
					sections,
					members,
					opens,
					lower,
					cover[4].At(sourceF, sourceFPrime),
					cover[3].At(sourceF),
					cover[3].At(sourceFPrime),
					At(agreementBelowOverlap, T, F, r, sourceF, sourceFPrime, sourceH,
						b.TermAs[D]("g(f.source)"), b.TermAs[D]("g(f'.source)"))))
		}))
	s, glued := a.ObtainAs[D](
		"a section gluing the sections along the covering inclusions",
		"∃s:D. "+
			"    s ∈ F(U) ∧ "+
			"    (∀f:morphism_triple(set(A), bool). f ∈ open_inclusions(U, V) ⇒ res(f, s) = g(f.source))",
		By(
			cover[0],
			cover[1],
			cover[2],
			sheaf,
			parts,
			familySections,
			matching,
			OpenCoverInclusions.At(T, U, V),
			site.SheafGlues.At(C, J, F, res, U, S, σ)))
	gluing := a.Conjuncts(
		glued,
		"the glued section lies over U",
		"it restricts along each covering inclusion")
	a.Take(s)
	a.Show(
		"the same section glues the sections over the open cover",
		SplitConj(
			Case(
				"the section lies over U",
				By(gluing[0])),
			Case(
				"restriction to a member is restriction along its inclusion",
				Derive(func(b *Argument) {
					W := b.FixAs[Set[A]]("W")
					member := b.Assume()
					incl := b.TermAs[inclusion]("«incl»(W, U)")
					b.Show(
						"the inclusion of W lies in the covering family and has source W",
						By(
							member,
							gluing[1].At(incl),
							At(inclusionFamily, U, V, incl),
							category.TripleSourceDef.At(W, U, b.TermAs[Bool]("⊤"))))
				}))))
}

func openSitePresheafFromTopology(
	a *Argument,
	T *Expr[Set[Set[A]]],
	parts, sheaf, siteCategory Fact,
) {
	sections := presheaf.SheafPresheaf.Read(sheaf)
	a.Show(
		"topological restriction respects the inclusion arrows",
		Simp(Fwd(site.SitePresheafDef)),
		SplitConjAll(
			Case(
				"the open site is a category",
				By(siteCategory)),
			Case(
				"restriction along an arrow is restriction to its source",
				Derive(func(b *Argument) {
					b.FixAs[inclusion]("f")
					s := b.FixAs[D]("s")
					guard := b.Assume()
					arrow := b.Have(
						"f is a morphism of the site",
						"f ∈ open_site(T).morphisms",
						BySets(guard))
					b.Show(
						"the restriction lies over the smaller open set",
						By(
							arrow,
							guard,
							parts,
							At(presheaf.RestrictIn.Read(sections),
								b.TermAs[Set[A]]("f.target"), b.TermAs[Set[A]]("f.source"), s)))
				})),
			Case(
				"the identity inclusion leaves sections unchanged",
				Derive(func(b *Argument) {
					U := b.FixAs[Set[A]]("U")
					s := b.FixAs[D]("s")
					guard := b.Assume()
					b.Show(
						"restriction to the same open set is the identity",
						By(guard, At(presheaf.RestrictSelf.Read(sections), U, s)))
				})),
			Case(
				"the composite of inclusions restricts in two steps",
				Derive(func(b *Argument) {
					b.FixAs[inclusion]("f")
					b.FixAs[inclusion]("g")
					s := b.FixAs[D]("s")
					guard := b.Assume()
					arrows := b.Have(
						"f and g are morphisms of the site",
						"f ∈ open_site(T).morphisms ∧ g ∈ open_site(T).morphisms",
						BySets(guard))
					b.Show(
						"their sources and targets are nested open sets",
						By(
							arrows,
							guard,
							parts,
							At(presheaf.RestrictTwice.Read(sections), b.TermAs[Set[A]]("g.target"),
								b.TermAs[Set[A]]("f.target"), b.TermAs[Set[A]]("f.source"), s)))
				}))))
}

func openSiteSiteLocality(
	a *Argument,
	T *Expr[Set[Set[A]]],
	sheaf Fact,
	sourcesCover, sourceMembership *GoalStackNode,
) {
	U := a.FixAs[Set[A]]("U")
	S := a.FixAs[Set[inclusion]]("S")
	s := a.FixAs[D]("s")
	t := a.FixAs[D]("t")
	cover := a.Conjuncts(
		a.Assume(),
		"U is open",
		"S covers U",
		"s is a section of U",
		"t is a section of U",
		"the sections agree along each covering arrow")
	agree := a.Have(
		"the restrictions agree over each source open",
		"∀W:set(A). W ∈ «sources»(S) ⇒ res(«incl»(W, U), s) = res(«incl»(W, U), t)",
		Derive(func(b *Argument) {
			W := b.FixAs[Set[A]]("W")
			member := b.Assume()
			incl := b.TermAs[inclusion]("«incl»(W, U)")
			b.Show(
				"the inclusion of W is a member of S",
				By(member, cover[1], cover[4].At(incl), At(sourceMembership, T, U, S, W)))
		}))
	V := a.TermAs[Set[Set[A]]]("«sources»(S)")
	a.Show(
		"the topological locality law identifies the sections",
		By(
			cover[0],
			cover[1],
			cover[2],
			cover[3],
			agree,
			At(sourcesCover, T, U, S),
			At(presheaf.Locality.Read(sheaf), U, V, s, t)))
}

func openSiteSiteGluing(
	a *Argument,
	T *Expr[Set[Set[A]]],
	topology topological_space.IsTopologyFact[on.T],
	parts, sheaf Fact,
	sourcesCover, sourceMembership *GoalStackNode,
) {
	U := a.FixAs[Set[A]]("U")
	S := a.FixAs[Set[inclusion]]("S")
	a.FixAs[Fun[inclusion, D]]("σ")
	cover := a.Conjuncts(
		a.Assume(),
		"U is open",
		"S covers U",
		"each arrow carries a section over its source",
		"the sections agree along every compatible pair of test arrows")
	V := a.TermAs[Set[Set[A]]]("«sources»(S)")
	g := a.TermAs[Fun[Set[A], D]]("λW:set(A). σ(«incl»(W, U))")
	cov := At(sourcesCover, T, U, S)
	familySections := a.Have(
		"each source open carries its arrow's section",
		"∀W:set(A). W ∈ «sources»(S) ⇒ σ(«incl»(W, U)) ∈ F(W)",
		Derive(func(b *Argument) {
			W := b.FixAs[Set[A]]("W")
			member := b.Assume()
			incl := b.TermAs[inclusion]("«incl»(W, U)")
			b.Show(
				"the covering inclusion carries the section over W",
				By(
					member,
					cover[1],
					cover[2].At(incl),
					At(sourceMembership, T, U, S, W),
					category.TripleSourceDef.At(W, U, b.TermAs[Bool]("⊤"))))
		}))
	matching := a.Have(
		"the sections over the source opens agree on their overlap",
		Statement{
			Binders:    "∀W X:set(A).",
			Hypotheses: []string{"W ∈ «sources»(S)", "X ∈ «sources»(S)"},
			Conclusion: "res(«incl»(W ∩ X, W), σ(«incl»(W, U))) = res(«incl»(W ∩ X, X), σ(«incl»(X, U)))",
		},
		Derive(func(b *Argument) {
			W := b.FixAs[Set[A]]("W")
			X := b.FixAs[Set[A]]("X")
			members := b.Assume()
			open := b.Have(
				"the two source sets are open",
				"W ∈ T ∧ X ∈ T",
				BySets(members, cover[1], cov))
			overlap := b.Have(
				"the overlap is open and lies in both sources",
				"W ∩ X ∈ T ∧ W ∩ X ⊆ W ∧ W ∩ X ⊆ X",
				BySets(open, At(topological_space.InterOpen.Read(topology), W, X)))
			arrows := b.Have(
				"the inclusions of W and X into U belong to S",
				"«incl»(W, U) ∈ S ∧ «incl»(X, U) ∈ S",
				By(members, cover[1], At(sourceMembership, T, U, S, W), At(sourceMembership, T, U, S, X)))
			refinements := b.Have(
				"the overlap inclusions into W and X are site morphisms",
				"«incl»(W ∩ X, W) ∈ open_site(T).morphisms ∧ «incl»(W ∩ X, X) ∈ open_site(T).morphisms",
				By(open, overlap, parts, category.TripleSourceDef, category.TripleTargetDef))
			f := b.TermAs[inclusion]("«incl»(W, U)")
			fPrime := b.TermAs[inclusion]("«incl»(X, U)")
			h := b.TermAs[inclusion]("«incl»(W ∩ X, W)")
			hPrime := b.TermAs[inclusion]("«incl»(W ∩ X, X)")
			commonComposite := b.Have(
				"both composites are the inclusion of the overlap into U",
				"open_site(T).compose(«incl»(W, U), «incl»(W ∩ X, W)) = «incl»(W ∩ X, U) ∧ "+
					"open_site(T).compose(«incl»(X, U), «incl»(W ∩ X, X)) = «incl»(W ∩ X, U)",
				Simp(
					Fwd(OpenSiteDef),
					Fwd(preorder_category.PreorderCategoryDef),
					Fwd(category.CategoryFromHomDef),
					Fwd(category.TripleSourceDef),
					Fwd(category.TripleTargetDef)),
				Basic())
			b.Show(
				"compatibility identifies the two restrictions to the overlap",
				By(
					arrows,
					refinements,
					commonComposite,
					cover[3].At(f, fPrime, h, hPrime),
					category.TripleSourceDef,
					category.TripleTargetDef))
		}))
	s, glued := a.ObtainAs[D](
		"a section gluing the sections on the source opens",
		"∃s:D. s ∈ F(U) ∧ (∀W:set(A). W ∈ «sources»(S) ⇒ res(«incl»(W, U), s) = σ(«incl»(W, U)))",
		By(cover[0], cover[1], familySections, matching, cov, At(presheaf.Gluing.Read(sheaf), U, V, g)))
	gluing := a.Conjuncts(
		glued,
		"the glued section lies over U",
		"it restricts to the given section over each source")
	a.Take(s)
	a.Show(
		"the same section glues along every arrow in the covering family",
		SplitConj(
			Case(
				"the section lies over U",
				By(gluing[0])),
			Case(
				"the section restricts along each covering arrow",
				Derive(func(b *Argument) {
					f := b.FixAs[inclusion]("f")
					member := b.Assume()
					source := b.TermAs[Set[A]]("f.source")
					inImage := b.Have(
						"the source of f is a member of the source cover",
						"f.source ∈ «sources»(S)",
						Simp(Fwd(set_basic.InImage)),
						Derive(func(c *Argument) {
							c.Take(f)
							c.Show(
								"f witnesses membership of its source",
								By(member))
						}))
					b.Show(
						"the gluing restricts along f to its given section",
						By(inImage, member, cover[1], cov, gluing[1].At(source)))
				}))))
}
