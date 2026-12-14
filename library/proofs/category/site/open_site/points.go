package open_site

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/category/category"
	"github.com/euc-ai/xugo/library/proofs/category/preorder_category"
	"github.com/euc-ai/xugo/library/proofs/category/site/site_points"
	"github.com/euc-ai/xugo/library/proofs/relations/order"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/proofs/topology/topological_space"
	"github.com/euc-ai/xugo/library/registry"
)

// OpenSiteConservativePoints — the points of a space detect covers of its
// open site, and two sections have the same germ at a point exactly when
// they agree on a common open neighborhood.
var OpenSiteConservativePoints = openSiteConservativePointsThm{family.Add(registry.ProofEntry{
	Name: "OpenSiteConservativePoints",
	Key:  "prop_ef08a94f05751950",
	Reading: "A point has one lift to each open neighborhood, and inclusions " +
		"push it by the identity. Intersections refine neighborhoods. A family of " +
		"inclusions into U that reaches every lift already covers U and refines " +
		"itself. A pointed span is a pair of inclusions from one neighborhood.",
	Build: family.Sections(Statement{
		Binders:    "∀T:set(set(A)).",
		Hypotheses: []string{"is_topology(T)"},
		Conclusion: "conservative_points(open_site(T), " +
			"    open_site_coverage(T), " +
			"    ⋃T, " +
			"    open_site_lifts, " +
			"    «push») ∧ " +
			"(∀F:(set(A) → set(D)). ∀res:(morphism_triple(set(A), bool) → D → D). ∀x:A. ∀U V:set(A). ∀s t:D. " +
			"    site_presheaf(open_site(T), F, res) ∧ U ∈ T ∧ V ∈ T ∧ x ∈ U ∧ x ∈ V ∧ s ∈ F(U) ∧ t ∈ F(V) ⇒ " +
			"    (site_germ(open_site(T), open_site_lifts(x), «push»(x), F, res, U, ⊤, s) = " +
			"        site_germ(open_site(T), open_site_lifts(x), «push»(x), F, res, V, ⊤, t) ⇔ " +
			"        (∃W:set(A). " +
			"            W ∈ T ∧ x ∈ W ∧ W ⊆ U ∧ W ⊆ V ∧ res(«incl»(W, U), s) = res(«incl»(W, V), t))))",
	}, func(ctx *Script, headline string) *GoalStackNode {
		lifts := ctx.AtTypeVars(ctx.Lemma(
			"∀x:A. ∀U:set(A). ∀u:bool. u ∈ open_site_lifts(x, U) ⇔ x ∈ U ∧ u",
			func(a *Argument, x *Expr[A], U *Expr[Set[A]], u *Expr[Bool]) {
				a.Show(
					"the sole lift is true, and it exists over a neighborhood",
					Simp(Fwd(OpenSiteLiftsDef)),
					BySets())
			}), TypeBinder.BindA[A]())
		inclusionEnds := ctx.AtTypeVars(ctx.Lemma(Statement{
			Binders:    "∀T:set(set(A)). ∀U V:set(A).",
			Hypotheses: []string{"U ∈ T", "V ∈ T", "U ⊆ V"},
			Conclusion: "«incl»(U, V) ∈ open_site(T).morphisms ∧ " +
				"open_site(T).source(«incl»(U, V)) = U ∧ " +
				"open_site(T).target(«incl»(U, V)) = V",
		}, func(a *Argument, T *Expr[Set[Set[A]]], U, V *Expr[Set[A]], contained Fact) {
			a.Show(
				"nested open sets give an inclusion with the stated ends",
				BySets(
					Normalized,
					contained,
					OpenSiteParts.At(T),
					category.TripleSourceDef,
					category.TripleTargetDef))
		}), TypeBinder.BindA[A]())
		categoryOfOpens := ctx.AtTypeVars(ctx.Lemma(
			"∀T:set(set(A)). category(open_site(T))",
			func(a *Argument, T *Expr[Set[Set[A]]]) {
				inclusionOrder := a.TermAs[Fun2[Set[A], Set[A], Bool]]("λU:set(A). λV:set(A). U ⊆ V")
				a.Show(
					"the inclusion preorder gives the category of opens",
					Simp(Fwd(OpenSiteDef)),
					By(order.SubsetPreorder, preorder_category.PreorderCategory.At(inclusionOrder, T)))
			}), TypeBinder.BindA[A]())
		arrow := ctx.AtTypeVars(ctx.Lemma(Statement{
			Binders:    "∀T:set(set(A)). ∀f:morphism_triple(set(A), bool).",
			Hypotheses: []string{"f ∈ open_site(T).morphisms"},
			Conclusion: "f.source ∈ T ∧ " +
				"f.target ∈ T ∧ " +
				"f.source ⊆ f.target ∧ " +
				"f = «incl»(f.source, f.target) ∧ " +
				"open_site(T).source(f) = f.source ∧ " +
				"open_site(T).target(f) = f.target",
		}, func(a *Argument, T *Expr[Set[Set[A]]], f *Expr[inclusion], morphism Fact) {
			a.Show(
				"an arrow is the inclusion between its open ends",
				By(morphism, OpenSiteParts.At(T)))
		}), TypeBinder.BindA[A]())
		pointedInclusions := ctx.AtTypeVars(ctx.Lemma(Statement{
			Binders:    "∀T:set(set(A)). ∀x:A. ∀U V W:set(A).",
			Hypotheses: []string{"U ∈ T", "V ∈ T", "W ∈ T", "x ∈ W", "W ⊆ U", "W ⊆ V"},
			Conclusion: "site_point_span(open_site(T), " +
				"    open_site_lifts(x), " +
				"    «push»(x), " +
				"    U, " +
				"    ⊤, " +
				"    V, " +
				"    ⊤, " +
				"    «incl»(W, U), " +
				"    «incl»(W, V), " +
				"    ⊤)",
		}, func(a *Argument, T *Expr[Set[Set[A]]], x *Expr[A], U, V, W *Expr[Set[A]], neighborhood Fact) {
			a.Show(
				"the lift on a common open neighborhood pushes to the two lifts",
				Simp(Fwd(site_points.SitePointSpanDef)),
				By(
					neighborhood,
					At(inclusionEnds, T, W, U),
					At(inclusionEnds, T, W, V),
					At(lifts, x, W, a.TermAs[Bool]("⊤"))))
		}), TypeBinder.BindA[A]())
		filtering := ctx.AtTypeVars(ctx.Lemma(Statement{
			Binders:    "∀T:set(set(A)). ∀x:A.",
			Hypotheses: []string{"is_topology(T)", "x ∈ ⋃T"},
			Conclusion: "filtering_copresheaf(open_site(T), open_site_lifts(x), «push»(x))",
		}, func(a *Argument, T *Expr[Set[Set[A]]], x *Expr[A], spacePoint Fact) {
			a.Show(
				"the open neighborhoods give a filtering copresheaf",
				Simp(Fwd(site_points.FilteringCopresheaf)),
				SplitConjAll(
					Case(
						"inclusions push the lift along the identity map",
						Simp(Fwd(site_points.SiteCopresheafDef)),
						SplitConjAll(
							Case(
								"the opens form a category",
								By(At(categoryOfOpens, T))),
							Case(
								"any open containing a neighborhood contains the point",
								Derive(func(b *Argument) {
									b.FixAs[inclusion]("f")
									u := b.FixAs[Bool]("u")
									atSource := b.Assume()
									atTarget := b.Have(
										"the target contains the point and the lift is true",
										"x ∈ f.target ∧ u",
										BySets(atSource, At(lifts, x, b.TermAs[Set[A]]("f.source"), u)))
									b.Show(
										"the same lift exists on the target",
										By(atTarget, At(lifts, x, b.TermAs[Set[A]]("f.target"), u)))
								})),
							Case(
								"identity arrows fix the lifts",
								Basic()),
							Case(
								"composites act by composing identity maps",
								Basic()))),
					Case(
						"each point belongs to some open neighborhood",
						Derive(func(b *Argument) {
							U, neighborhood := b.ObtainAs[Set[A]](
								"an open U containing the point",
								"∃U:set(A). U ∈ T ∧ x ∈ U",
								BySets(spacePoint))
							truth := b.TermAs[Bool]("⊤")
							b.Take(U)
							b.Take(truth)
							b.Show(
								"the lift exists on this neighborhood",
								By(neighborhood, At(lifts, x, U, truth)))
						})),
					Case(
						"two lifts have a common refinement on the intersection",
						Derive(func(b *Argument) {
							U := b.FixAs[Set[A]]("U")
							V := b.FixAs[Set[A]]("V")
							u := b.FixAs[Bool]("u")
							v := b.FixAs[Bool]("v")
							neighborhoods := b.Assume()
							pointOnIntersection := b.Have(
								"the point lies in the intersection and both lifts are true",
								"u ∧ v ∧ x ∈ U ∩ V",
								BySets(neighborhoods, At(lifts, x, U, u), At(lifts, x, V, v)))
							openIntersection := b.Have(
								"the intersection is open",
								"U ∩ V ∈ T",
								By(spacePoint, neighborhoods, topological_space.InterOpen.At(T, U, V)))
							contained := b.Have(
								"the intersection lies in each neighborhood",
								"U ∩ V ⊆ U ∧ U ∩ V ⊆ V",
								BySets())
							b.Take(b.TermAs[inclusion]("«incl»(U ∩ V, U)"))
							b.Take(b.TermAs[inclusion]("«incl»(U ∩ V, V)"))
							b.Take(b.TermAs[Bool]("⊤"))
							b.Show(
								"the two inclusions carry the lift of the intersection to the given lifts",
								By(
									openIntersection,
									contained,
									pointOnIntersection,
									neighborhoods,
									At(pointedInclusions, T, x, U, V, b.TermAs[Set[A]]("U ∩ V"))))
						})),
					Case(
						"parallel inclusions agree after the identity of their source",
						Derive(func(b *Argument) {
							b.FixAs[inclusion]("f")
							b.FixAs[inclusion]("g")
							u := b.FixAs[Bool]("u")
							parallel := b.Assume()
							openSource := b.Have(
								"the common source of the parallel inclusions is open",
								"f.source ∈ T",
								BySets(parallel))
							W := b.TermAs[Set[A]]("f.source")
							b.Take(b.TermAs[inclusion]("«incl»(f.source, f.source)"))
							b.Take(u)
							b.Show(
								"the identity preserves the lift and the composites have the same ends",
								Simp(Fwd(site_points.SitePointArrowDef), Fwd(category.TripleSourceDef)),
								By(openSource, parallel, At(inclusionEnds, T, W, W), set_order.SubsetRefl))
						}))))
		}), TypeBinder.BindA[A]())
		point := ctx.AtTypeVars(ctx.Lemma(Statement{
			Binders:    "∀T:set(set(A)). ∀x:A.",
			Hypotheses: []string{"is_topology(T)", "x ∈ ⋃T"},
			Conclusion: "site_point(open_site(T), open_site_coverage(T), open_site_lifts(x), «push»(x))",
		}, func(a *Argument, T *Expr[Set[Set[A]]], x *Expr[A], spacePoint Fact) {
			a.Show(
				"a topological point has filtering lifts that are reached by open covers",
				Simp(Fwd(site_points.SitePointDef)),
				SplitConj(
					Case(
						"the lifts filter",
						By(spacePoint, At(filtering, T, x))),
					Case(
						"the point belongs to a member of each cover of a neighborhood",
						Derive(func(b *Argument) {
							U := b.FixAs[Set[A]]("U")
							b.FixAs[Set[inclusion]]("S")
							u := b.FixAs[Bool]("u")
							coveredLift := b.Simplified(b.Assume(), Fwd(OpenSiteCoverageDef))
							f, member := b.ObtainAs[inclusion](
								"a member of S whose source contains the point",
								"∃f:morphism_triple(set(A), bool). f ∈ S ∧ x ∈ f.source",
								BySets(coveredLift, At(lifts, x, U, u)))
							truth := b.TermAs[Bool]("⊤")
							b.Take(f)
							b.Take(truth)
							b.Show(
								"the lift over this source pushes to the given lift",
								By(member, coveredLift, At(lifts, x, U, u), At(lifts, x, b.TermAs[Set[A]]("f.source"), truth)))
						}))))
		}), TypeBinder.BindA[A]())
		reachingFamilyCovers := ctx.AtTypeVars(ctx.Lemma(Statement{
			Binders: "∀T:set(set(A)). ∀U:set(A). ∀S:set(morphism_triple(set(A), bool)).",
			Hypotheses: []string{
				"U ∈ T",
				"∀f:morphism_triple(set(A), bool). f ∈ S ⇒ f ∈ open_site(T).morphisms",
				"∀f:morphism_triple(set(A), bool). f ∈ S ⇒ open_site(T).target(f) = U",
				"∀x:A. ∀u:bool. " +
					"    x ∈ ⋃T ∧ u ∈ open_site_lifts(x, U) ⇒ " +
					"    ∃f:morphism_triple(set(A), bool). ∃y:bool. " +
					"        f ∈ S ∧ y ∈ open_site_lifts(x, open_site(T).source(f)) ∧ «push»(x, f, y) = u",
			},
			Conclusion: "⋃image(λf:morphism_triple(set(A), bool). f.source, S) = U",
		}, func(
			a *Argument,
			T *Expr[Set[Set[A]]],
			U *Expr[Set[A]],
			S *Expr[Set[inclusion]],
			openU, morphisms, targets, reaches Fact,
		) {
			a.Show(
				"every source lies in U and every point in U is reached by a source",
				Simp(Fwd(set_basic.Extension)),
				Derive(func(c *Argument) {
					x := c.FixAs[A]("x")
					c.Iff()
					c.Forward(
						"every source lies in its target U",
						func(d *Argument, inUnion Fact) {
							f, member := d.ObtainAs[inclusion](
								"a member whose source contains the point",
								"∃f:morphism_triple(set(A), bool). f ∈ S ∧ x ∈ f.source",
								BySets(inUnion))
							d.Show(
								"the point lies in U",
								BySets(member, targets.At(f), morphisms.At(f)))
						})
					c.Backward(
						"every point of U has a lift reached by the family",
						func(d *Argument, inU Fact) {
							inSpace := d.Have(
								"the point belongs to the space",
								"x ∈ ⋃T",
								BySets(inU, openU))
							truth := d.TermAs[Bool]("⊤")
							_, y, found := d.Obtain2As[inclusion, Bool](
								"a member with a lift over its source",
								"∃f:morphism_triple(set(A), bool). ∃y:bool. f ∈ S ∧ y ∈ open_site_lifts(x, f.source) ∧ (y ⇔ ⊤)",
								By(inU, inSpace, reaches.At(x, truth), At(lifts, x, U, truth)))
							d.Show(
								"the point lies in the union of the sources",
								BySets(found, At(lifts, x, d.TermAs[Set[A]]("f.source"), y)))
						})
				}))
		}), TypeBinder.BindA[A]())

		return ctx.Theorem(headline, func(a *Argument, topology topological_space.IsTopologyFact[on.T]) {
			T := a.TermAs[Set[Set[A]]]("T")
			a.Show(
				"points detect covers, and germ equality is agreement on a neighborhood",
				SplitConj(
					Case(
						"the points are a conservative family",
						Simp(Fwd(site_points.ConservativePointsDef)),
						SplitConj(
							Case(
								"each point of the space gives a point of the site",
								Derive(func(b *Argument) {
									x := b.FixAs[A]("x")
									inSpace := b.Assume()
									b.Show(
										"the lifts define a site point",
										By(topology, inSpace, At(point, T, x)))
								})),
							Case(
								"a family reaching every lift is its own covering refinement",
								Derive(func(b *Argument) {
									U := b.FixAs[Set[A]]("U")
									S := b.FixAs[Set[inclusion]]("S")
									family := b.Conjuncts(
										b.Assume(),
										"U is open",
										"each member is an inclusion",
										"each member targets U",
										"the family reaches every lift")
									openU, morphisms, targets, reaches := family[0], family[1], family[2], family[3]
									sources := b.Have(
										"the reached lifts force the sources to cover U",
										"⋃image(λf:morphism_triple(set(A), bool). f.source, S) = U",
										By(openU, morphisms, targets, reaches, At(reachingFamilyCovers, T, U, S)))
									b.Take(S)
									b.Show(
										"the family covers U and factors through itself",
										SplitConj(
											Case(
												"the inclusions cover U",
												Simp(Fwd(OpenSiteCoverageDef)),
												BySets(targets, morphisms, sources)),
											Case(
												"each member factors by the identity on its source",
												Derive(func(c *Argument) {
													h := c.FixAs[inclusion]("h")
													member := c.Assume()
													frame := c.Have(
														"the source is open and h is its inclusion into the target",
														"h.source ∈ T ∧ h = «incl»(h.source, h.target)",
														By(member, morphisms.At(h), At(arrow, T, h)))
													W := c.TermAs[Set[A]]("h.source")
													c.Take(h)
													c.Take(c.TermAs[inclusion]("«incl»(h.source, h.source)"))
													c.Show(
														"composition with this identity gives h",
														Simp(Fwd(category.TripleSourceDef), Fwd(category.TripleTargetDef)),
														By(member, frame, At(inclusionEnds, T, W, W), set_order.SubsetRefl))
												}))))
								})))),
					Case(
						"two germs agree exactly when the sections agree on a common neighborhood",
						Derive(func(b *Argument) {
							F := b.FixAs[Fun2[Set[A], D, Bool]]("F")
							res := b.FixAs[Fun2[inclusion, D, D]]("res")
							x := b.FixAs[A]("x")
							U := b.FixAs[Set[A]]("U")
							V := b.FixAs[Set[A]]("V")
							s := b.FixAs[D]("s")
							t := b.FixAs[D]("t")
							sections := b.Assume()
							truth := b.TermAs[Bool]("⊤")
							inSpace := b.Have(
								"the point lies in the space",
								"x ∈ ⋃T",
								BySets(sections))
							neighborhoods := b.Have(
								"the neighborhoods of the point filter",
								"filtering_copresheaf(open_site(T), open_site_lifts(x), «push»(x))",
								By(topology, inSpace, At(filtering, T, x)))
							C := b.TermAs[category.CategoryOps[Set[A], inclusion]]("open_site(T)")
							liftSets := b.TermAs[Fun2[Set[A], Bool, Bool]]("open_site_lifts(x)")
							push := b.TermAs[Fun2[inclusion, Bool, Bool]]("«push»(x)")
							criterion := b.Have(
								"equality of germs is agreement along a pointed span",
								"site_germ(open_site(T), open_site_lifts(x), «push»(x), F, res, U, ⊤, s) = "+
									"site_germ(open_site(T), open_site_lifts(x), «push»(x), F, res, V, ⊤, t) ⇔ "+
									"∃g h:morphism_triple(set(A), bool). ∃z:bool. "+
									"    site_point_span(open_site(T), open_site_lifts(x), «push»(x), U, ⊤, V, ⊤, g, h, z) ∧ "+
									"    res(g, s) = res(h, t)",
								By(
									sections,
									neighborhoods,
									site_points.SiteGermEqual.At(C, liftSets, push, F, res, U, V, truth, truth, s, t),
									OpenSiteParts.At(T),
									At(lifts, x, U, truth),
									At(lifts, x, V, truth)))
							b.Do(Simp(Fwd(criterion)))
							b.Iff()
							b.Forward(
								"the common source of a pointed span is an open neighborhood of agreement",
								func(c *Argument, agreeingSpan Fact) {
									g, h, z, agreement := c.Unpack3As[inclusion, inclusion, Bool](agreeingSpan, "g", "h", "z")
									span := c.Simplified(agreement, Fwd(site_points.SitePointSpanDef))
									W := c.TermAs[Set[A]]("g.source")
									c.Take(W)
									c.Show(
										"the two legs are the inclusions of this neighborhood",
										By(Normalized, span, At(arrow, T, g), At(arrow, T, h), At(lifts, x, W, z)))
								})
							b.Backward(
								"the inclusions of a common neighborhood give a pointed span",
								func(c *Argument, agreeingNeighborhood Fact) {
									W, agreement := c.UnpackAs[Set[A]](agreeingNeighborhood, "W")
									c.Take(c.TermAs[inclusion]("«incl»(W, U)"))
									c.Take(c.TermAs[inclusion]("«incl»(W, V)"))
									c.Take(truth)
									c.Show(
										"the restrictions agree along the two legs",
										By(agreement, sections, At(pointedInclusions, T, x, U, V, W)))
								})
						}))))
		})
	}),
})}
