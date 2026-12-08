// The sheaf of families of germs: the families of germs form a presheaf of
// modules and a sheaf, a map of presheaves induces a map of the sheaves of
// families of germs, reading a family at a lift is linear, and the sheaf of
// families of germs has no Čech cohomology in positive degrees
// (GodementCechAcyclic).

package godement_germ_families

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/function_module"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/category/site/cech/cech_complex"
	"github.com/euc-ai/xugo/library/proofs/category/site/cech/pointed_presheaf"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_trees"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/category/site/site_points"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// GodementFamiliesPresheaf — the families of germs of a presheaf of modules
// form a presheaf of modules, restricted by pushing the lifts forward.
var GodementFamiliesPresheaf = godementFamiliesPresheafThm{family.Add(registry.ProofEntry{
	Name: "GodementFamiliesPresheaf",
	Key:  "prop_3f7c13ff889fbea4",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A,M). " +
			"∀J:(A→set(set(M))). " +
			"∀X:set(I). " +
			"∀P:(I→A→set(Z)). " +
			"∀a:(I→M→Z→Z). " +
			"∀F:(A→module_ops(B,D)). " +
			"∀res:(M→D→D).",
		Hypotheses: []string{
			"category(C)",
			"«sitePoints»",
			"module_site_presheaf(R,C,F,res)",
		},
		Conclusion: "module_site_presheaf(R,C,«germFamilies»,«germRestriction»)",
		Abbrev: Abbrev{
			{Name: "germFactors", Text: "λq:prod(I,Z). site_stalk(C,P(fst(q)),a(fst(q)),F,res)"},
			{Name: "germFamilies", Text: "godement_sheaf(C,X,P,a,F,res)"},
			{Name: "germRestriction", Text: "godement_sheaf_restriction(C,X,P,a,F,res)"},
		},
	}, func(b *Argument, R *Expr[RingOps[B]], C *Expr[CategoryOps[A, M]], J *Arrow2[A, Set[M], Bool],
		X *Expr[Set[I]], P *Expr[Fun3[I, A, Z, Bool]], a *Expr[Fun3[I, M, Z, Z]],
		F *Arrow[A, ModuleOps[B, D]], res *Arrow2[M, D, D], given Fact,
	) {
		h := b.Conjuncts(
			given,
			"the category",
			"each member of the family is a point",
			"the presheaf of modules")
		category := h[0]
		points := h[1]
		ring := b.Have(
			"the coefficient ring is commutative",
			"comm_ring_on(R)",
			By(h[2], site.ModuleSitePresheafDef.At(R, C, F, res)))
		lifts := b.Have(
			"the lifts form a covariant functor of sets",
			"site_copresheaf(C,godement_lifts(X,P),«pushLift»)",
			By(category, points, godement_trees.GodementLiftsCopresheaf.At(C, J, X, P, a)))
		factors := b.Have(
			"the factor at an active lift is the module of germs at its point",
			"∀U:A. ∀q:prod(I,Z). U∈C.objects ∧ q∈godement_lifts(X,P,U) ⇒ module_on(R,«germFactors»(q))",
			Derive(func(c *Argument) {
				U := c.FixAs[A]("U")
				c.FixAs[Prod[I, Z]]("q")
				active := c.Assume()
				index := c.Have(
					"the first coordinate indexes a point of the family",
					"fst(q)∈X",
					BySets(active, godement_trees.GodementLiftsDef.At(X, P, U)))
				point := c.Have(
					"the lift is indexed by a site point",
					"site_point(C,J,P(fst(q)),a(fst(q)))",
					By(points.At(c.TermAs[I]("fst(q)")), index))
				pointLifts := c.TermAs[Fun[A, Set[Z]]]("P(fst(q))")
				pointAction := c.TermAs[Fun2[M, Z, Z]]("a(fst(q))")
				c.Show(
					"the germs at this point form a module",
					By(
						site_points.SitePointFiltering.Read(point),
						h[2],
						site_points.StalkModule.At[B, A, M, Z, D, D](R, C, pointLifts, pointAction, F, res)))
			}))
		push := b.Have(
			"pushing a lift preserves the stalk module",
			Statement{
				Binders: "∀f:M. ∀q:prod(I, Z).",
				Hypotheses: []string{
					"f ∈ C.morphisms",
					"q ∈ godement_lifts(X, P, C.source(f))",
				},
				Conclusion: "«germFactors»(«pushLift»(f, q)) = «germFactors»(q)",
			},
			Simp(Fwd(pairs.Fst)),
			Basic())
		b.Show(
			"pullback of families of germs is a presheaf of modules",
			Simp(Fwd(GodementSheafDef), Fwd(GodementSheafRestrictionDef)),
			By(
				ring,
				lifts,
				factors,
				push,
				At(pointed_presheaf.CopresheafFunctionPresheaf, R, C,
					b.TermAs[Fun[A, Set[Prod[I, Z]]]]("godement_lifts(X,P)"),
					b.TermAs[Fun2[M, Prod[I, Z], Prod[I, Z]]]("«pushLift»"),
					b.TermAs[Fun[Prod[I, Z], ModuleOps[B, Set[Prod[A, Prod[Z, D]]]]]]("«germFactors»"))))
	}),
})}

// GodementFamiliesSheaf — the families of germs of a presheaf of modules form a sheaf of modules: a
// covering family reaches every lift of every point over its object, so sections that agree on a cover
// agree at every lift, and compatible local families glue lift by lift.
var GodementFamiliesSheaf = godementFamiliesSheafThm{family.Add(registry.ProofEntry{
	Name: "GodementFamiliesSheaf",
	Key:  "prop_2a2404dd8addd3ff",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀J:(A → set(set(M))). " +
			"∀X:set(I). " +
			"∀P:(I → A → set(Z)). " +
			"∀a:(I → M → Z → Z). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D).",
		Hypotheses: []string{
			"coverage(C, J)",
			"«sitePoints»",
			"module_site_presheaf(R, C, F, res)",
		},
		Conclusion: "module_site_sheaf(R, C, J, «germFamilies», «germRestriction»)",
		Abbrev: Abbrev{
			{Name: "germFactors", Text: "λq:prod(I, Z). site_stalk(C, P(fst(q)), a(fst(q)), F, res)"},
			{Name: "germFamilies", Text: "godement_sheaf(C, X, P, a, F, res)"},
			{Name: "germRestriction", Text: "godement_sheaf_restriction(C, X, P, a, F, res)"},
		},
	}, func(b *Argument, R *Expr[RingOps[B]], C *Expr[CategoryOps[A, M]], J *Arrow2[A, Set[M], Bool],
		X *Expr[Set[I]], P *Expr[Fun3[I, A, Z, Bool]], a *Expr[Fun3[I, M, Z, Z]],
		F *Arrow[A, ModuleOps[B, D]], res *Arrow2[M, D, D], given Fact,
	) {
		h := b.Conjuncts(
			given,
			"the coverage of the site",
			"each index is a point",
			"the given presheaf")
		coordinateStatement := godementFamilyCoordinates.At(C, X, P, a, F, res)
		carriers := b.Have(
			"the sections are indexed functions of their stalk factors",
			"∀U:A. "+
				"    «germFamilies»(U).carrier = "+
				"    indexed_functions(godement_lifts(X, P, U), "+
				"        λq:prod(I,Z). «germFactors»(q).zero, "+
				"        λq:prod(I,Z). «germFactors»(q).carrier)",
			By(coordinateStatement))
		restrictAt := b.Have(
			"restriction at an active lift reads the pushed lift",
			Statement{
				Binders: "∀f:M. ∀s:(prod(I, Z) → set(prod(A, prod(Z, D)))). ∀q:prod(I, Z).",
				Hypotheses: []string{
					"q ∈ godement_lifts(X, P, C.source(f))",
				},
				Conclusion: "«germRestriction»(f, s, q) = s(«pushLift»(f, q))",
			},
			By(coordinateStatement))
		germPresheaf := b.Have(
			"the families of germs form a module presheaf",
			"module_site_presheaf(R,C,«germFamilies»,«germRestriction»)",
			By(given, site.CoverageCategory.At(C, J), GodementFamiliesPresheaf.At(R, C, J, X, P, a, F, res)))
		underlying := site.ModulePresheafSets.Read(germPresheaf)
		restrictMember := b.Have(
			"restriction preserves membership in the carrier",
			Statement{
				Binders: "∀f:M. ∀s:(prod(I, Z) → set(prod(A, prod(Z, D)))).",
				Hypotheses: []string{
					"f ∈ C.morphisms",
					"s ∈ «germFamilies»(C.target(f)).carrier",
				},
				Conclusion: "«germRestriction»(f, s) ∈ «germFamilies»(C.source(f)).carrier",
			},
			By(
				underlying,
				site.SitePresheafDef.At(C,
					b.TermAs[Fun[A, Set[germFamily]]]("λU:A. «germFamilies»(U).carrier"),
					b.TermAs[Fun2[M, germFamily, germFamily]]("«germRestriction»"))))
		category := site.CoverageCategory.Read(h[0])
		coverMember := site.CoverageArrows.Read(h[0]).AsFact()
		pushMember := b.Have(
			"a morphism carries each lift to a lift over its target",
			Statement{
				Binders: "∀f:M. ∀q:prod(I, Z).",
				Hypotheses: []string{
					"f ∈ C.morphisms",
					"q ∈ godement_lifts(X, P, C.source(f))",
				},
				Conclusion: "«pushLift»(f, q) ∈ godement_lifts(X, P, C.target(f))",
			},
			Derive(func(c *Argument) {
				lifts := c.Have(
					"lifts form a copresheaf",
					"site_copresheaf(C,godement_lifts(X, P),«pushLift»)",
					By(category, h[1], godement_trees.GodementLiftsCopresheaf.At(C, J, X, P, a)))
				c.Show(
					"read the morphism law of the copresheaf",
					By(
						lifts,
						site_points.SiteCopresheafDef.At(C,
							c.TermAs[Fun[A, Set[pointLift]]]("godement_lifts(X, P)"),
							c.TermAs[Fun2[M, pointLift, pointLift]]("«pushLift»"))))
			}))
		reach := b.Have(
			"a covering family reaches every lift over its object",
			Statement{
				Binders: "∀U:A. ∀S:set(M). ∀q:prod(I, Z).",
				Hypotheses: []string{
					"U ∈ C.objects",
					"S ∈ J(U)",
					"q ∈ godement_lifts(X, P, U)",
				},
				Conclusion: "∃f:M. ∃p:prod(I, Z). " +
					"    f ∈ S ∧ p ∈ godement_lifts(X, P, C.source(f)) ∧ «pushLift»(f, p) = q",
			},
			Derive(func(c *Argument) {
				U, S, q := c.FixAs[A]("U"), c.FixAs[Set[M]]("S"), c.FixAs[pointLift]("q")
				data := c.Conjuncts(
					c.Assume(),
					"U is an object",
					"S covers U",
					"q lifts over U")
				lift := c.Conjuncts(
					c.Have(
						"q is a lift of a point of the family",
						"fst(q)∈X ∧ snd(q)∈P(fst(q),U)",
						BySets(data[2], godement_trees.GodementLiftsDef.At(X, P, U))),
					"the index of q",
					"the lift of q")
				index := c.TermAs[I]("fst(q)")
				point := c.Have(
					"the index of q determines a point",
					"site_point(C,J,P(fst(q)),a(fst(q)))",
					By(lift[0], h[1].At(index)))
				f, y, covers := c.Obtain2As[M, Z](
					"a member of the cover reaches the lift of q",
					"∃f:M. ∃y:Z. f∈S ∧ y∈P(fst(q),C.source(f)) ∧ a(fst(q),f,y)=snd(q)",
					By(
						data[0],
						data[1],
						lift[1],
						site_points.SitePointCovers.Read(point).AsFact().At(U, S, c.TermAs[Z]("snd(q)"))))
				arrival := c.Conjuncts(
					covers,
					"f is in the cover",
					"y lifts over the source of f",
					"f carries y to the lift of q")
				source := c.Have(
					"the pair of the index and y lifts over the source of f",
					"(fst(q),y)∈godement_lifts(X, P, C.source(f))",
					BySets(
						lift[0],
						arrival[1],
						godement_trees.GodementLiftsDef.At(X, P, c.TermAs[A]("C.source(f)")),
						pairs.Fst.At(index, y),
						pairs.Snd.At(index, y)))
				c.Take(f)
				c.Take(c.TermAs[pointLift]("(fst(q),y)"))
				c.Show(
					"the pushed lift is q",
					By(
						Normalized,
						arrival[0],
						arrival[2],
						source,
						pairs.Fst.At(index, y),
						pairs.Snd.At(index, y),
						pairs.PairEta.At(q)))
			}))
		extensional := b.Have(
			"families of germs agree if their active coordinates agree",
			Statement{
				Binders: "∀U:A. ∀s t:(prod(I, Z) → set(prod(A, prod(Z, D)))).",
				Hypotheses: []string{
					"s ∈ «germFamilies»(U).carrier",
					"t ∈ «germFamilies»(U).carrier",
					"∀q:prod(I, Z). q ∈ godement_lifts(X, P, U) ⇒ s(q) = t(q)",
				},
				Conclusion: "s = t",
			},
			Derive(func(c *Argument) {
				U := c.FixAs[A]("U")
				s, t := c.FixAs[germFamily]("s"), c.FixAs[germFamily]("t")
				given := c.Assume()
				c.Show(
					"both functions are normalized off the set of lifts",
					By(
						given,
						carriers.At(U),
						indexed_functions.IndexedFunctionsExtensional.At(
							c.TermAs[Set[pointLift]]("godement_lifts(X, P, U)"),
							c.TermAs[Fun[pointLift, pointGerm]]("λq:prod(I,Z). «germFactors»(q).zero"),
							c.TermAs[Fun[pointLift, Set[pointGerm]]]("λq:prod(I,Z). «germFactors»(q).carrier"), s, t)))
			}))
		b.Show(
			"families of germs form a sheaf of modules",
			Simp(Fwd(site.ModuleSiteSheafDef), Fwd(site.SiteSheafDef)),
			SplitConjAll(
				Case(
					"the module presheaf",
					By(germPresheaf)),
				Case(
					"the presheaf of underlying sets",
					By(underlying)),
				Case(
					"covering sections detect each lift coordinate",
					Derive(func(c *Argument) {
						U, S := c.FixAs[A]("U"), c.FixAs[Set[M]]("S")
						s, t := c.FixAs[germFamily]("s"), c.FixAs[germFamily]("t")
						given := c.Assume()
						agree := c.Have(
							"the sections agree at all lifts to the object",
							"∀q:prod(I,Z). q∈godement_lifts(X, P, U) ⇒ s(q)=t(q)",
							Derive(func(d *Argument) {
								q := d.FixAs[pointLift]("q")
								active := d.Assume()
								f, p, cover := d.Obtain2As[M, pointLift](
									"lift the coordinate through the cover",
									"∃f:M. ∃p:prod(I,Z). f∈S ∧ p∈godement_lifts(X, P, C.source(f)) ∧ «pushLift»(f,p)=q",
									By(given, active, reach.At(U, S, q)))
								d.Show(
									"evaluate the equal restrictions at the lifted coordinate",
									By(given, cover, restrictAt.At(f, s, p), restrictAt.At(f, t, p)))
							}))
						c.Show(
							"the families are equal",
							By(given, agree, extensional.At(U, s, t)))
					})),
				Case(
					"compatible local families glue at each lift",
					Derive(func(c *Argument) {
						U, S := c.FixAs[A]("U"), c.FixAs[Set[M]]("S")
						c.FixAs[Fun[M, germFamily]]("σ")
						given := c.Assume()
						data := c.Conjuncts(
							given,
							"the covered object",
							"the covering family",
							"the local sections",
							"overlap compatibility")
						arrows := c.Have(
							"the covering arrows are morphisms into U",
							"∀f:M. f∈S ⇒ f∈C.morphisms ∧ C.target(f)=U",
							Derive(func(d *Argument) {
								f := d.FixAs[M]("f")
								d.Show(
									"read coverage at this member",
									By(data[0], data[1], d.Assume(), coverMember.At(U, S, f)))
							}))
						choice := c.TermAs[Fun2[pointLift, pointGerm, Bool]](
							"λq:prod(I,Z). λv:set(prod(A,prod(Z,D))). ∃f:M. ∃p:prod(I,Z). " +
								"    f∈S ∧ p∈godement_lifts(X, P, C.source(f)) ∧ «pushLift»(f,p)=q ∧ v=σ(f,p)")
						available := c.Have(
							"each lift has a value supplied by a member of the cover",
							Statement{
								Binders: "∀q:prod(I, Z).",
								Hypotheses: []string{
									"q ∈ godement_lifts(X, P, U)",
								},
								Conclusion: "∃v:set(prod(A, prod(Z, D))). ∃f:M. ∃p:prod(I, Z). " +
									"    f ∈ S ∧ p ∈ godement_lifts(X, P, C.source(f)) ∧ «pushLift»(f, p) = q ∧ v = σ(f, p)",
							},
							Derive(func(d *Argument) {
								q := d.FixAs[pointLift]("q")
								active := d.Assume()
								f, p, witness := d.Obtain2As[M, pointLift](
									"choose a lift over a member of the cover",
									"∃f:M. ∃p:prod(I,Z). f∈S ∧ p∈godement_lifts(X, P, C.source(f)) ∧ «pushLift»(f,p)=q",
									By(data[0], data[1], active, reach.At(U, S, q)))
								d.Take(d.TermAs[pointGerm]("σ(f,p)"))
								d.Take(f)
								d.Take(p)
								d.Show(
									"this local value supplies the coordinate",
									By(witness))
							}))
						_, selected := c.ObtainAs[germFamily](
							"choose one local value for each lift",
							"∃u:(prod(I,Z)→set(prod(A,prod(Z,D)))). ∀q:prod(I,Z). "+
								"    q∈godement_lifts(X, P, U) ⇒ "+
								"    ∃f:M. ∃p:prod(I,Z). "+
								"        f∈S ∧ p∈godement_lifts(X, P, C.source(f)) ∧ «pushLift»(f,p)=q ∧ u(q)=σ(f,p)",
							By(available, functions.ChooseOn.At(choice, c.TermAs[Set[pointLift]]("godement_lifts(X, P, U)"))))
						glued := c.TermAs[germFamily](
							"λq:prod(I,Z). COND(q∈godement_lifts(X, P, U),u(q),«germFactors»(q).zero)")
						activeValues := c.Have(
							"each value chosen over a lift belongs to its stalk",
							"∀q:prod(I,Z). q∈godement_lifts(X, P, U) ⇒ u(q)∈«germFactors»(q).carrier",
							Derive(func(d *Argument) {
								q := d.FixAs[pointLift]("q")
								active := d.Assume()
								f, p, witness := d.Obtain2As[M, pointLift](
									"read the chosen value on its covering member",
									"∃f:M. ∃p:prod(I,Z). f∈S ∧ p∈godement_lifts(X, P, C.source(f)) ∧ «pushLift»(f,p)=q ∧ u(q)=σ(f,p)",
									By(active, selected.At(q)))
								membership := GodementFamilyMembership.At(C,
									X,
									P,
									a,
									F,
									res,
									d.TermAs[A]("C.source(f)"),
									d.TermAs[germFamily]("σ(f)"))
								isSection := d.Have(
									"the local family is a section",
									"σ(f)∈«germFamilies»(C.source(f)).carrier",
									By(witness, data[2].At(f)))
								coordinates := d.Have(
									"the local section has values in its active factors",
									"∀v:prod(I,Z). v∈godement_lifts(X, P, C.source(f)) ⇒ σ(f,v)∈«germFactors»(v).carrier",
									By(isSection, membership))
								value := d.Have(
									"the selected local value belongs to its stalk",
									"σ(f,p)∈«germFactors»(p).carrier",
									By(witness, coordinates.At(p)))
								index := d.Have(
									"the lifted coordinate has the same point index",
									"fst(p)=fst(q)",
									By(Normalized, witness, pairs.Fst.At(d.TermAs[I]("fst(p)"), d.TermAs[Z]("a(fst(p),f,snd(p))"))))
								d.Show(
									"the chosen value belongs to the stalk at q",
									By(Normalized, witness, value, index))
							}))
						c.Take(glued)
						c.Show(
							"the normalized family glues all local sections",
							SplitConjAll(
								Case(
									"the glued family is a section over U",
									By(activeValues, GodementFamilyMembership.At(C, X, P, a, F, res, U, glued))),
								Case(
									"the restriction to each covering member is its prescribed local section",
									Derive(func(d *Argument) {
										f := d.FixAs[M]("f")
										onCover := d.Assume()
										fMorph := d.Have(
											"this arrow has target U",
											"f∈C.morphisms ∧ C.target(f)=U",
											By(onCover, arrows.At(f)))
										agree := d.Have(
											"the restrictions agree at every active source lift",
											Statement{
												Binders: "∀q:prod(I, Z).",
												Hypotheses: []string{
													"q ∈ godement_lifts(X, P, C.source(f))",
												},
												Conclusion: "«germRestriction»(f, " +
													"    λv:prod(I, Z). COND(v ∈ godement_lifts(X, P, U), u(v), «germFactors»(v).zero), " +
													"    q) = " +
													"σ(f, q)",
											},
											Derive(func(e *Argument) {
												q := e.FixAs[pointLift]("q")
												active := e.Assume()
												pushQ := e.TermAs[pointLift]("«pushLift»(f,q)")
												qOverU := e.Have(
													"the lift pushes forward to U",
													"«pushLift»(f,q)∈godement_lifts(X, P, U)",
													By(fMorph, active, pushMember.At(f, q)))
												g, p, matching := e.Obtain2As[M, pointLift](
													"read the chosen value of the pushed lift",
													"∃g:M. ∃p:prod(I,Z). "+
														"    g∈S ∧ "+
														"    p∈godement_lifts(X, P, C.source(g)) ∧ "+
														"    «pushLift»(g,p)=«pushLift»(f,q) ∧ "+
														"    u(«pushLift»(f,q))=σ(g,p)",
													By(qOverU, selected.At(pushQ)))
												found := e.Conjuncts(
													matching,
													"g is in the cover",
													"p lifts over the source of g",
													"p and the lift pushed along f agree",
													"the chosen value")
												gArrow := e.Have(
													"g is an arrow into U",
													"g∈C.morphisms ∧ C.target(g)=U",
													By(found[0], arrows.At(g)))
												common := e.Have(
													"f and g have the common target U",
													"C.target(f)=C.target(g)",
													By(Normalized, fMorph, gArrow))
												pushed := e.Have(
													"f and g push the two lifts to one lift",
													"«pushLift»(f,q)=«pushLift»(g,p)",
													By(found[2]))
												r, k, z, overlap := e.Obtain3As[M, M, pointLift](
													"refine the two lifts to one on the overlap",
													"∃r k:M. ∃z:prod(I,Z). "+
														"    r∈C.morphisms ∧ "+
														"    k∈C.morphisms ∧ "+
														"    C.source(r)=C.source(k) ∧ "+
														"    C.target(r)=C.source(f) ∧ "+
														"    C.target(k)=C.source(g) ∧ "+
														"    z∈godement_lifts(X, P, C.source(r)) ∧ "+
														"    «pushLift»(r,z)=q ∧ "+
														"    «pushLift»(k,z)=p ∧ "+
														"    C.compose(f,r)=C.compose(g,k)",
													By(
														h[1],
														fMorph,
														gArrow,
														common,
														active,
														found[1],
														pushed,
														godementLiftOverlap.At(C, J, X, P, a, f, g, q, p)))
												same := e.Have(
													"compatibility equates the two values on the refined lift",
													"σ(f,q)=σ(g,p)",
													By(
														onCover,
														matching,
														overlap,
														data[3].At(f, g, r, k),
														restrictAt.At(r, e.TermAs[germFamily]("σ(f)"), z),
														restrictAt.At(k, e.TermAs[germFamily]("σ(g)"), z)))
												e.Show(
													"the glued restriction reads the same local value",
													By(active, qOverU, matching, same, restrictAt.At(f, glued, q)))
											}))
										member := d.Have(
											"the normalized glued family lies in the carrier over U",
											"(λq:prod(I,Z). COND(q∈godement_lifts(X, P, U),u(q),«germFactors»(q).zero))∈«germFamilies»( "+
												"    U).carrier",
											By(activeValues, GodementFamilyMembership.At(C, X, P, a, F, res, U, glued)))
										d.Show(
											"two sections over the source agree when their lift coordinates agree",
											By(
												fMorph,
												onCover,
												member,
												data[2].At(f),
												agree,
												restrictMember.At(f, glued),
												extensional.At(d.TermAs[A]("C.source(f)"),
													d.TermAs[germFamily](
														"«germRestriction»(f, λq:prod(I,Z). COND(q∈godement_lifts(X, P, U),u(q),«germFactors»(q).zero))"),
													d.TermAs[germFamily]("σ(f)"))))
									})),
							))
					})),
			))
	}),
})}

// godementLiftOverlap — two lifts pushed to one lift over a common target meet over a span: their index
// is one point, and at a point two lifts with a common image are pulled back from one lift over a
// common refinement of their objects.
var godementLiftOverlap = godementLiftOverlapThm{family.Add(registry.ProofEntry{
	Name: "godementLiftOverlap",
	Key:  "prop_3f43f189757397b6",
	Build: family.Theorem(Statement{
		Binders: "∀C:category_ops(A, M). " +
			"∀J:(A → set(set(M))). " +
			"∀X:set(I). " +
			"∀P:(I → A → set(Z)). " +
			"∀a:(I → M → Z → Z). " +
			"∀f g:M. " +
			"∀p q:prod(I, Z).",
		Hypotheses: []string{
			"«sitePoints»",
			"f ∈ C.morphisms",
			"g ∈ C.morphisms",
			"C.target(f) = C.target(g)",
			"p ∈ godement_lifts(X, P, C.source(f))",
			"q ∈ godement_lifts(X, P, C.source(g))",
			"«pushLift»(f, p) = «pushLift»(g, q)",
		},
		Conclusion: "∃h k:M. ∃r:prod(I, Z). " +
			"    h ∈ C.morphisms ∧ " +
			"    k ∈ C.morphisms ∧ " +
			"    C.source(h) = C.source(k) ∧ " +
			"    C.target(h) = C.source(f) ∧ " +
			"    C.target(k) = C.source(g) ∧ " +
			"    r ∈ godement_lifts(X, P, C.source(h)) ∧ " +
			"    «pushLift»(h, r) = p ∧ " +
			"    «pushLift»(k, r) = q ∧ " +
			"    C.compose(f, h) = C.compose(g, k)",
	}, func(
		b *Argument,
		C *Expr[CategoryOps[A, M]],
		J *Arrow2[A, Set[M], Bool],
		X *Expr[Set[I]],
		P *Expr[Fun3[I, A, Z, Bool]],
		a *Expr[Fun3[I, M, Z, Z]],
		points Fact,
		f, g *Expr[M],
		p, q *Expr[Prod[I, Z]],
		given Fact,
	) {
		h := b.Conjuncts(
			given,
			"f is an arrow",
			"g is an arrow",
			"the common target",
			"p lifts over the source of f",
			"q lifts over the source of g",
			"the pushed lifts agree")
		index := b.TermAs[I]("fst(p)")
		pIn := b.Conjuncts(
			b.Have(
				"p is a lift of a point of the family",
				"fst(p) ∈ X ∧ snd(p) ∈ P(fst(p), C.source(f))",
				BySets(h[3], godement_trees.GodementLiftsDef.At(X, P, b.TermAs[A]("C.source(f)")))),
			"the index of p",
			"the lift of p")
		qIn := b.Have(
			"q is a lift of a point of the family",
			"fst(q) ∈ X ∧ snd(q) ∈ P(fst(q), C.source(g))",
			BySets(h[4], godement_trees.GodementLiftsDef.At(X, P, b.TermAs[A]("C.source(g)"))))
		same := b.Have(
			"the two lifts have one index and one image",
			"fst(p) = fst(q) ∧ a(fst(p), f, snd(p)) = a(fst(p), g, snd(q))",
			By(h[5], pairs.PairEq.Inst(TypeBinder.BindA[I](), TypeBinder.BindB[Z]())))
		point := b.Have(
			"the index determines a point",
			"site_point(C, J, P(fst(p)), a(fst(p)))",
			By(pIn[0], points.At(index)))
		Pi, ai := b.TermAs[Fun2[A, Z, Bool]]("P(fst(p))"), b.TermAs[Fun2[M, Z, Z]]("a(fst(p))")
		r, k, z, span := b.Obtain3As[M, M, Z](
			"at the point the two lifts meet over a span",
			"∃r k:M. ∃z:Z. "+
				"    site_point_span(C, "+
				"        P(fst(p)), "+
				"        a(fst(p)), "+
				"        C.source(f), "+
				"        snd(p), "+
				"        C.source(g), "+
				"        snd(q), "+
				"        r, "+
				"        k, "+
				"        z) ∧ "+
				"    C.compose(f, r) = C.compose(g, k)",
			By(
				h[0],
				h[1],
				h[2],
				pIn[1],
				qIn,
				same,
				site_points.SitePointFiltering.Read(point),
				At(site_points.PointSpanRefinement, C, Pi, ai, f, g, b.TermAs[Z]("snd(p)"), b.TermAs[Z]("snd(q)"))))
		legs := b.Conjuncts(
			span,
			"the span",
			"the square commutes")
		spanData := b.Have(
			"the legs of the span and the lift over its apex",
			"r ∈ C.morphisms ∧ "+
				"k ∈ C.morphisms ∧ "+
				"C.source(r) = C.source(k) ∧ "+
				"C.target(r) = C.source(f) ∧ "+
				"C.target(k) = C.source(g) ∧ "+
				"z ∈ P(fst(p), C.source(r)) ∧ "+
				"a(fst(p), r, z) = snd(p) ∧ "+
				"a(fst(p), k, z) = snd(q)",
			By(
				legs[0],
				site_points.SitePointSpanDef.At(C, Pi, ai, b.TermAs[A]("C.source(f)"), b.TermAs[Z]("snd(p)"),
					b.TermAs[A]("C.source(g)"), b.TermAs[Z]("snd(q)"), r, k, z)))
		apex := b.Have(
			"the pair of the index and z lifts over the apex",
			"(fst(p), z) ∈ godement_lifts(X, P, C.source(r))",
			BySets(
				pIn[0],
				spanData,
				godement_trees.GodementLiftsDef.At(X, P, b.TermAs[A]("C.source(r)")),
				pairs.Fst.At(index, z),
				pairs.Snd.At(index, z)))
		b.Take(r)
		b.Take(k)
		b.Take(b.TermAs[Prod[I, Z]]("(fst(p), z)"))
		b.Show(
			"the span pulls back both lifts",
			By(
				Normalized,
				legs[1],
				spanData,
				apex,
				same,
				pairs.Fst.At(index, z),
				pairs.Snd.At(index, z),
				pairs.PairEta.At(p),
				pairs.PairEta.At(q)))
	}),
})}

type godementOverlapTuple = Prod[Nat, Fun[Nat, Prod[M, M]]]

// godementCoverFibreDecomposition transfers the fibre decomposition
// for each point to the disjoint family of all point lifts.
var godementCoverFibreDecomposition = godementCoverFibreDecompositionThm{family.Add(registry.ProofEntry{
	Name: "godementCoverFibreDecomposition",
	Key:  "prop_a491d1a78ad8136b",
	Build: family.Theorem(Statement{
		Binders: "∀C:category_ops(A,M). " +
			"∀J:(A→set(set(M))). " +
			"∀X:set(I). " +
			"∀P:(I→A→set(Z)). " +
			"∀a:(I→M→Z→Z). " +
			"∀U:A. " +
			"∀S:set(M). " +
			"∀n:num. " +
			"∀K:set(prod(num,num→prod(M,M))).",
		Hypotheses: []string{"«sitePoints»", "S ⊆ C.morphisms",
			"∀f:M. f ∈ S ⇒ C.target(f)=U", "overlap_decomposition(C,S,n,K)"},
		Conclusion: "overlap_fibre_decomposition(C,godement_lifts(X,P),«pushLift»,S,n,K)",
	}, func(
		b *Argument,
		C *Expr[CategoryOps[A, M]],
		J *Arrow2[A, Set[M], Bool],
		X *Expr[Set[I]],
		P *Expr[Fun3[I, A, Z, Bool]],
		a *Expr[Fun3[I, M, Z, Z]],
		U *Expr[A],
		S *Expr[Set[M]],
		n *Expr[Nat],
		K *Expr[Set[godementOverlapTuple]],
		given Fact,
	) {
		h := b.Conjuncts(
			given,
			"the family consists of points",
			"the cover consists of arrows",
			"the common target",
			"the overlap decomposition")
		b.Do(Simp(Fwd(pointed_presheaf.OverlapFibreDecompositionDef)), SplitConj(
			Case(
				"the components already decompose the overlap",
				By(h[3])),
			Case(
				"all compatible indexed lifts have one lifted component",
				Derive(func(c *Argument) {
					c.FixAs[Fun[Nat, Prod[M, Prod[I, Z]]]]("y")
					active := c.Conjuncts(
						c.Assume(),
						"the active members",
						"their indexed lifts",
						"their common image")
					index, indexDef := c.LetAs[I]("i", "fst(snd(y(0)))")
					Pi := c.TermAs[Fun2[A, Z, Bool]]("P(i)")
					ai := c.TermAs[Fun2[M, Z, Z]]("a(i)")
					zero := c.Ctx().Nat(0)
					zeroIn := c.Have(
						"the active range contains the zeroth entry",
						"0 ≤ n",
						ByArith())
					inX := c.Have(
						"the common point index belongs to X",
						"i ∈ X",
						BySets(active[1].At(zero), zeroIn, indexDef, godement_trees.GodementLiftsDef))
					point := c.Have(
						"the chosen index is a point",
						"site_point(C,J,P(i),a(i))",
						By(inX, h[0].At(index)))
					indices := c.Have(
						"all active lifts have the chosen index",
						"∀j:num. j ≤ n ⇒ fst(snd(y(j)))=i",
						Derive(func(d *Argument) {
							j := d.FixAs[Nat]("j")
							in := d.Assume()
							eq := d.Have(
								"the pushes have the same first coordinate",
								"«pushLift»(fst(y(j)),snd(y(j))) = «pushLift»(fst(y(0)),snd(y(0)))",
								By(in, active[2].At(j), indexDef))
							d.Show(
								"the push-forward preserves the index",
								By(Normalized, indexDef, d.Simplified(eq, Fwd(pairs.PairEq), Fwd(pairs.Fst), Fwd(pairs.Snd))))
						}))
					projected := c.TermAs[Fun[Nat, Prod[M, Z]]]("λj:num. (fst(y(j)),snd(snd(y(j))))")
					single := c.Have(
						"there is a fibre decomposition at this point",
						"overlap_fibre_decomposition(C,P(i),a(i),S,n,K)",
						By(
							point,
							h[1],
							h[2],
							h[3],
							At(pointed_presheaf.PointPreservesOverlapDecomposition, C, J, Pi, ai, U, S, n, K)))
					projectedData := c.Have(
						"the second coordinates give consistent lifts at the chosen point",
						Statement{
							Binders: "∀j:num.",
							Hypotheses: []string{
								"j ≤ n",
							},
							Conclusion: "fst(y(j)) ∈ S ∧ " +
								"snd(snd(y(j))) ∈ P(i, C.source(fst(y(j)))) ∧ " +
								"a(i, fst(y(j)), snd(snd(y(j)))) = a(i, fst(y(0)), snd(snd(y(0))))",
						},
						Derive(func(d *Argument) {
							j := d.FixAs[Nat]("j")
							in := d.Assume()
							raw := d.Have(
								"the original lifted entries have the same image",
								"fst(y(j)) ∈ S ∧ "+
									"snd(y(j)) ∈ godement_lifts(X,P)(C.source(fst(y(j)))) ∧ "+
									"«pushLift»(fst(y(j)),snd(y(j))) = «pushLift»(fst(y(0)),snd(y(0)))",
								By(in, active[0].At(j), active[1].At(j), active[2].At(j), indexDef))
							d.Show(
								"remove the common index from the two lifts",
								BySets(
									in,
									indices.At(j),
									indexDef,
									d.Simplified(
										raw,
										Fwd(godement_trees.GodementLiftsDef),
										Fwd(pairs.PairEq),
										Fwd(pairs.Fst),
										Fwd(pairs.Snd))))
						}))
					one := c.Conjuncts(
						c.Unfolded(single, pointed_presheaf.OverlapFibreDecompositionDef),
						"the decomposition",
						"the pointwise fibre description")
					componentAtProjected := c.Simplified(one[1].At(projected), Fwd(pairs.Fst), Fwd(pairs.Snd))
					cc, _, rep := c.Obtain2As[godementOverlapTuple, Z](
						"choose the unique lifted component at that point",
						"∃c:prod(num,num→prod(M,M)). ∃z:Z. "+
							"    c ∈ K ∧ "+
							"    z ∈ P(i,overlap_source(C,c)) ∧ "+
							"    (∀j:num. j ≤ n ⇒ fst(snd(c,j))=fst(y(j)) ∧ a(i,snd(snd(c,j)),z)=snd(snd(y(j)))) ∧ "+
							"    (∀c':prod(num,num→prod(M,M)). ∀z':Z. "+
							"        c'∈K ∧ "+
							"        z'∈P(i,overlap_source(C,c')) ∧ "+
							"        (∀j:num. j ≤ n ⇒ fst(snd(c',j))=fst(y(j)) ∧ a(i,snd(snd(c',j)),z')=snd(snd(y(j)))) ⇒ "+
							"        c'=c ∧ z'=z)",
						By(projectedData, componentAtProjected))
					parts := c.Conjuncts(
						rep,
						"the component",
						"the chosen lift at the point",
						"its coordinates",
						"uniqueness at the point")
					pack := c.Have(
						"the indexed lift belongs to the combined set over the component",
						"(i,z) ∈ godement_lifts(X,P,overlap_source(C,c))",
						BySets(inX, parts[1], godement_trees.GodementLiftsDef, pairs.Fst, pairs.Snd))
					reads := c.Have(
						"the component and indexed lift give the original coordinates",
						"∀j:num. j ≤ n ⇒ fst(snd(c,j))=fst(y(j)) ∧ «pushLift»(snd(snd(c,j)),(i,z))=snd(y(j))",
						Derive(func(d *Argument) {
							j := d.FixAs[Nat]("j")
							in := d.Assume()
							q := d.TermAs[Prod[I, Z]]("snd(y(j))")
							d.Show(
								"rejoin the common index and the given second coordinate",
								Simp(Fwd(pairs.Fst), Fwd(pairs.Snd)),
								By(Normalized, in, indices.At(j), parts[2].At(j), pairs.PairEta.At(q)))
						}))
					unique := c.Have(
						"every realizing component and indexed lift agree with the chosen one",
						Statement{
							Binders: "∀c':prod(num, num → prod(M, M)). ∀q:prod(I, Z).",
							Hypotheses: []string{
								"c' ∈ K",
								"q ∈ godement_lifts(X, P, overlap_source(C, c'))",
								"∀j:num. j ≤ n ⇒ fst(snd(c', j)) = fst(y(j)) ∧ «pushLift»(snd(snd(c', j)), q) = snd(y(j))",
							},
							Conclusion: "c' = c ∧ q = (i, z)",
						},
						Derive(func(d *Argument) {
							cPrime, q := d.FixAs[godementOverlapTuple]("c'"), d.FixAs[Prod[I, Z]]("q")
							other := d.Conjuncts(
								d.Assume(),
								"the other component",
								"the other indexed lift",
								"its coordinates")
							otherIndex := d.Have(
								"the other lift has the same index",
								"fst(q)=i",
								By(indexDef, zeroIn, other[2].At(zero), pairs.PairEq, pairs.Fst, pairs.Snd))
							lift := d.Have(
								"its second coordinate is a lift of i",
								"snd(q) ∈ P(i,overlap_source(C,c'))",
								BySets(other[1], otherIndex, godement_trees.GodementLiftsDef))
							otherReads := d.Have(
								"its unindexed coordinates are the same",
								"∀j:num. j ≤ n ⇒ fst(snd(c',j))=fst(y(j)) ∧ a(i,snd(snd(c',j)),snd(q))=snd(snd(y(j)))",
								Derive(func(e *Argument) {
									j := e.FixAs[Nat]("j")
									in := e.Assume()
									e.Show(
										"compare second coordinates of the given equality",
										By(in, otherIndex, other[2].At(j), pairs.PairEq, pairs.Fst, pairs.Snd))
								}))
							uni := d.Have(
								"the realization at index i is unique",
								"c'=c ∧ snd(q)=z",
								By(other[0], lift, otherReads, parts[3].At(cPrime, d.TermAs[Z]("snd(q)"))))
							d.Show(
								"restore the prescribed index to the unique second coordinate",
								By(Normalized, uni, otherIndex, pairs.PairEta.At(q)))
						}))
					c.Take(cc)
					c.Take(c.TermAs[Prod[I, Z]]("(i,z)"))
					c.Show(
						"the indexed lift realizes the tuple uniquely",
						By(parts[0], pack, reads, unique))
				})),
		))
	}),
})}

// GodementCechAcyclic — The sheaf of families of germs of a presheaf of
// modules has no Čech cohomology in positive degrees on any covering family.
var GodementCechAcyclic = godementCechAcyclicThm{family.Add(registry.ProofEntry{
	Name: "GodementCechAcyclic",
	Key:  "prop_6e7472edfe5f9b0d",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀J:(A → set(set(M))). " +
			"∀X:set(I). " +
			"∀P:(I → A → set(Z)). " +
			"∀a:(I → M → Z → Z). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D).",
		Hypotheses: []string{
			"decomposable_coverage(C, J)",
			"«sitePoints»",
			"module_site_presheaf(R, C, F, res)",
		},
		Conclusion: "cech_acyclic(R, " +
			"    C, " +
			"    J, " +
			"    godement_sheaf(C, X, P, a, F, res), " +
			"    godement_sheaf_restriction(C, X, P, a, F, res))",
		Abbrev: Abbrev{
			{Name: "factor", Text: "λq:prod(I,Z). site_stalk(C,P(fst(q)),a(fst(q)),F,res)"},
			{Name: "family", Text: "λW:A. indexed_product_module(godement_lifts(X,P,W),«factor»)"},
			{Name: "restriction", Text: "copresheaf_pullback(C,godement_lifts(X,P),«pushLift»,«factor»)"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		J *Arrow2[A, Set[M], Bool],
		X *Expr[Set[I]],
		P *Expr[Fun3[I, A, Z, Bool]],
		a *Expr[Fun3[I, M, Z, Z]],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		given Fact,
	) {
		type lift = Prod[I, Z]
		type germ = Set[Prod[A, Prod[Z, D]]]
		h := b.Conjuncts(
			given,
			"the coverage has decomposed overlaps",
			"every indexed member is a point",
			"the module presheaf")
		decomposable := b.Conjuncts(
			b.Unfolded(h[0], cech_complex.DecomposableCoverageDef),
			"the coverage",
			"decompositions in all degrees")
		lifts := b.TermAs[Fun2[A, lift, Bool]]("godement_lifts(X,P)")
		push := b.TermAs[Fun2[M, lift, lift]]("«pushLift»")
		factor := b.TermAs[Fun[lift, ModuleOps[B, germ]]]("«factor»")
		cop := b.Have(
			"indexed lifts form a copresheaf",
			"site_copresheaf(C,godement_lifts(X,P),«pushLift»)",
			By(
				site.CoverageCategory.Read(decomposable[0]),
				h[1],
				godement_trees.GodementLiftsCopresheaf.At(C, J, X, P, a)))
		ring := b.Have(
			"the coefficient ring is commutative",
			"comm_ring_on(R)",
			By(h[2], site.ModuleSitePresheafDef.At(R, C, F, res)))
		modules := b.Have(
			"each active lift has a stalk module",
			"∀W:A. ∀q:prod(I,Z). W ∈ C.objects ∧ q ∈ godement_lifts(X,P,W) ⇒ module_on(R,«factor»(q))",
			Derive(func(c *Argument) {
				c.FixAs[A]("W")
				c.FixAs[lift]("q")
				at := c.Assume()
				i := c.TermAs[I]("fst(q)")
				index := c.Have(
					"the point index belongs to X",
					"fst(q) ∈ X",
					BySets(at, godement_trees.GodementLiftsDef))
				point := c.Have(
					"the indexed family member is a site point",
					"site_point(C,J,P(fst(q)),a(fst(q)))",
					By(index, h[1].At(i)))
				c.Show(
					"the stalk at this point is a module",
					By(
						h[2],
						site_points.SitePointFiltering.Read(point),
						At(site_points.StalkModule, R, C, c.TermAs[Fun2[A, Z, Bool]]("P(fst(q))"),
							c.TermAs[Fun2[M, Z, Z]]("a(fst(q))"), F, res)))
			}))
		constant := b.Have(
			"pushforward preserves the coefficient at each lift",
			Statement{
				Binders: "∀f:M. ∀q:prod(I, Z).",
				Hypotheses: []string{
					"f ∈ C.morphisms",
					"q ∈ godement_lifts(X, P, C.source(f))",
				},
				Conclusion: "«factor»(«pushLift»(f, q)) = «factor»(q)",
			},
			StripQuant(),
			StripImp(),
			Simp(Fwd(pairs.Fst)),
			Basic())
		family := b.Have(
			"the Godement sheaf uses the product of the stalks over the lifts",
			"godement_sheaf(C,X,P,a,F,res)=«family»",
			Funext(),
			StripQuant(),
			Simp(Fwd(GodementSheafDef)),
			Basic())
		restriction := b.Have(
			"the Godement restriction is the copresheaf pullback",
			"godement_sheaf_restriction(C,X,P,a,F,res)=«restriction»",
			Simp(Fwd(GodementSheafRestrictionDef)),
			Basic())
		b.Do(Simp(Fwd(CechAcyclicDef), Fwd(family), Fwd(restriction)), Derive(func(c *Argument) {
			U := c.FixAs[A]("U")
			S := c.FixAs[Set[M]]("S")
			n := c.FixAs[Nat]("n")
			cover := c.Conjuncts(
				c.Assume(),
				"the object",
				"the cover of U",
				"the positive degree")
			arrows := c.Have(
				"every member of S is an arrow into U",
				"∀f:M. f ∈ S ⇒ f ∈ C.morphisms ∧ C.target(f)=U",
				Derive(func(d *Argument) {
					f := d.FixAs[M]("f")
					d.Show(
						"read the endpoints from the coverage",
						By(d.Assume(), cover[0], cover[1], site.CoverageArrows.Read(decomposable[0]).AsFact().At(U, S, f)))
				}))
			subset := c.Have(
				"S is a family of morphisms",
				"S ⊆ C.morphisms",
				Simp(Fwd(set_basic.SubsetDef)),
				By(arrows))
			target := c.Have(
				"members of S have the common target U",
				"∀f:M. f ∈ S ⇒ C.target(f)=U",
				By(arrows))
			fibres := c.Have(
				"the cover has a pointed fibre decomposition in every degree",
				"∀p:num. ∃K:set(prod(num,num→prod(M,M))). "+
					"    overlap_fibre_decomposition(C,godement_lifts(X,P),«pushLift»,S,p,K)",
				Derive(func(d *Argument) {
					p := d.FixAs[Nat]("p")
					K, decomp := d.ObtainAs[Set[godementOverlapTuple]](
						"choose overlap components for the cover",
						"∃K:set(prod(num,num→prod(M,M))). overlap_decomposition(C,S,p,K)",
						By(cover[0], cover[1], decomposable[1].At(U, S, p)))
					d.Take(K)
					d.Show(
						"point fibres decompose along the same components",
						By(h[1], subset, target, decomp, godementCoverFibreDecomposition.At(C, J, X, P, a, U, S, p, K)))
				}))
			proof := c.Have(
				"the full function presheaf has zero positive Čech cohomology",
				Statement{
					Binders: "∀m:num.",
					Hypotheses: []string{
						"0 < m",
					},
					Conclusion: "cocycles(site_cech_complex(R, C, «family», «restriction», S), m) = " +
						"coboundaries(site_cech_complex(R, C, «family», «restriction», S), m)",
				},
				By(
					ring,
					cop,
					subset,
					modules,
					constant,
					fibres,
					pointed_presheaf.PointedPresheafCechAcyclic.At(R, C, lifts, push, factor, S)))
			c.Show(
				"apply the contraction at the given positive degree",
				By(cover[2], proof.At(n)))
		}))
	}),
})}

// GodementFamiliesMap — a map of presheaves of modules induces a map of their
// sheaves of families of germs, the stalk map at every lift.
var GodementFamiliesMap = godementFamiliesMapThm{family.Add(registry.ProofEntry{
	Name: "GodementFamiliesMap",
	Key:  "prop_31a37a9c49684e2a",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A,M). " +
			"∀J:(A→set(set(M))). " +
			"∀X:set(I). " +
			"∀P:(I→A→set(Z)). " +
			"∀a:(I→M→Z→Z). " +
			"∀F:(A→module_ops(B,D)). " +
			"∀res:(M→D→D). " +
			"∀G:(A→module_ops(B,E)). " +
			"∀r:(M→E→E). " +
			"∀φ:(A→D→E).",
		Hypotheses: []string{
			"coverage(C,J)",
			"«sitePoints»",
			"module_site_presheaf(R,C,F,res)",
			"module_site_presheaf(R,C,G,r)",
			"site_sheaf_map(R,C,F,res,G,r,φ)",
		},
		Conclusion: "site_sheaf_map( " +
			"    R,C,«germFamilies»,«germRestriction»,«targetFamilies»,«targetRestriction»,«familyMap»)",
		Abbrev: Abbrev{
			{Name: "germFactors", Text: "λq:prod(I,Z). site_stalk(C,P(fst(q)),a(fst(q)),F,res)"},
			{Name: "germFamilies", Text: "godement_sheaf(C,X,P,a,F,res)"},
			{Name: "germRestriction", Text: "godement_sheaf_restriction(C,X,P,a,F,res)"},
			{Name: "targetFactors", Text: "λq:prod(I,Z). site_stalk(C,P(fst(q)),a(fst(q)),G,r)"},
			{Name: "stalkMap", Text: "λq:prod(I,Z). " +
				"    site_stalk_map(C,P(fst(q)),a(fst(q)),λW:A. G(W).carrier,r,φ)"},
			{Name: "targetFamilies", Text: "godement_sheaf(C,X,P,a,G,r)"},
			{Name: "targetRestriction", Text: "godement_sheaf_restriction(C,X,P,a,G,r)"},
			{Name: "familyMap", Text: "λU:A. " +
				"    indexed_module_map(godement_lifts(X, P, U),«targetFactors»,«stalkMap»)"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		J *Arrow2[A, Set[M], Bool],
		X *Expr[Set[I]],
		P *Expr[Fun3[I, A, Z, Bool]],
		a *Expr[Fun3[I, M, Z, Z]],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		G *Arrow[A, ModuleOps[B, E]],
		r *Arrow2[M, E, E],
		φ *Arrow2[A, D, E],
		given Fact,
	) {
		h := b.Conjuncts(
			given,
			"the coverage",
			"each index is a point",
			"the source presheaf",
			"the target presheaf",
			"the map of presheaves")
		category := b.Have(
			"the site has an underlying category",
			"category(C)",
			By(h[0], site.CoverageCategory.At(C, J)))
		points := h[1]
		ring := b.Have(
			"the coefficients form a commutative ring",
			"comm_ring_on(R)",
			By(h[2], site.ModuleSitePresheafDef.At(R, C, F, res)))
		lifts := b.Have(
			"the lifts form a copresheaf",
			"site_copresheaf(C,godement_lifts(X, P),«pushLift»)",
			By(category, points, godement_trees.GodementLiftsCopresheaf.At(C, J, X, P, a)))
		push := b.Have(
			"an arrow carries every lift into its target",
			Statement{
				Binders: "∀f:M. ∀q:prod(I, Z).",
				Hypotheses: []string{
					"f ∈ C.morphisms",
					"q ∈ godement_lifts(X, P, C.source(f))",
				},
				Conclusion: "«pushLift»(f, q) ∈ godement_lifts(X, P, C.target(f))",
			},
			By(
				lifts,
				site_points.SiteCopresheafDef.At(
					C,
					b.TermAs[Fun[A, Set[pointLift]]]("godement_lifts(X, P)"),
					b.TermAs[Fun2[M, pointLift, pointLift]]("«pushLift»"))))
		linear := b.Have(
			"each object has a linear map of germ families",
			"∀U:A. U∈C.objects ⇒ module_homomorphism(R,«germFamilies»(U),«targetFamilies»(U),«familyMap»(U))",
			Derive(func(c *Argument) {
				U := c.FixAs[A]("U")
				c.Assume()
				components := c.Have(
					"at an active lift the induced stalk map is linear",
					Statement{
						Binders: "∀q:prod(I, Z).",
						Hypotheses: []string{
							"q ∈ godement_lifts(X, P, U)",
						},
						Conclusion: "module_homomorphism(R, «germFactors»(q), «targetFactors»(q), «stalkMap»(q))",
					},
					Derive(func(d *Argument) {
						d.FixAs[pointLift]("q")
						active := d.Assume()
						idx := d.TermAs[I]("fst(q)")
						index := d.Have(
							"the lift belongs to a point in the family",
							"fst(q)∈X",
							BySets(active, godement_trees.GodementLiftsDef.At(X, P, U)))
						point := d.Have(
							"the first coordinate specifies a site point",
							"site_point(C,J,P(fst(q)),a(fst(q)))",
							By(index, points.At(idx)))
						p := d.TermAs[Fun[A, Set[Z]]]("P(fst(q))")
						aq := d.TermAs[Fun2[M, Z, Z]]("a(fst(q))")
						laws := d.Have(
							"the stalk module provides its functor on morphisms",
							Statement{
								Binders: "∀K:(A → module_ops(B, E)). ∀v:(M → E → E). ∀ψ:(A → D → E).",
								Hypotheses: []string{
									"module_site_presheaf(R, C, K, v)",
									"site_sheaf_map(R, C, F, res, K, v, ψ)",
								},
								Conclusion: "module_homomorphism(R, " +
									"    «germFactors»(q), " +
									"    site_stalk(C, P(fst(q)), a(fst(q)), K, v), " +
									"    site_stalk_map(C, P(fst(q)), a(fst(q)), λW:A. K(W).carrier, v, ψ))",
							},
							By(
								site_points.SitePointFiltering.Read(point),
								h[2],
								site_points.StalkModule.At[B, A, M, Z, D, E](R, C, p, aq, F, res)))
						d.Show(
							"apply the stalk construction to the given map",
							By(h[3], h[4], laws.At(G, r, φ)))
					}))
				c.Show(
					"the normalized product of stalk maps is linear",
					Simp(Fwd(GodementSheafDef)),
					By(
						ring,
						components,
						function_module.IndexedMapHom.At(
							R,
							c.TermAs[Set[pointLift]]("godement_lifts(X, P, U)"),
							c.TermAs[Fun[pointLift, ModuleOps[B, pointGerm]]]("«germFactors»"),
							c.TermAs[Fun[pointLift, ModuleOps[B, targetPointGerm]]]("«targetFactors»"),
							c.TermAs[Fun2[pointLift, pointGerm, targetPointGerm]]("«stalkMap»"))))
			}))
		compatible := b.Have(
			"the map of families commutes with restriction",
			Statement{
				Binders: "∀f:M. ∀s:(prod(I, Z) → set(prod(A, prod(Z, D)))).",
				Hypotheses: []string{
					"f ∈ C.morphisms",
					"s ∈ «germFamilies»(C.target(f)).carrier",
				},
				Conclusion: "«familyMap»(C.source(f), «germRestriction»(f, s)) = " +
					"«targetRestriction»(f, «familyMap»(C.target(f), s))",
			},
			Derive(func(c *Argument) {
				f := c.FixAs[M]("f")
				c.FixAs[germFamily]("s")
				arrow := c.Conjuncts(
					c.Assume(),
					"the morphism",
					"the given section")[0]
				c.Do(Funext())
				q := c.FixAs[pointLift]("q")
				c.Cases(c.Term("q∈godement_lifts(X, P, C.source(f))"))
				c.When(
					"on an active lift, both ways apply its stalk map",
					func(d *Argument, active Fact) {
						carried := d.Have(
							"the pushed lift is active in the target",
							"«pushLift»(f,q)∈godement_lifts(X, P, C.target(f))",
							By(arrow, active, push.At(f, q)))
						d.Show(
							"the stalk map depends only on the retained point index",
							Simp(
								Fwd(GodementSheafRestrictionDef),
								Fwd(pointed_presheaf.CopresheafPullbackDef),
								Fwd(registry.Definer("indexed_module_map")),
								Fwd(active),
								Fwd(carried),
								Fwd(pairs.Fst)),
							Basic())
					})
				c.Otherwise(
					"off the set of lifts both maps return the prescribed target zero",
					func(d *Argument, off Fact) {
						d.Show(
							"both maps are normalized at the inactive coordinate",
							Simp(
								Fwd(GodementSheafRestrictionDef),
								Fwd(pointed_presheaf.CopresheafPullbackDef),
								Fwd(registry.Definer("indexed_module_map")),
								Fwd(off)),
							Basic())
					})
			}))
		b.Show(
			"taking families of germs gives a map of presheaves",
			Simp(Fwd(site.SiteSheafMapDef)),
			By(linear, compatible))
	}),
})}

// GodementFamiliesMapIsomorphism — when the components of a map of presheaves
// are isomorphisms, so are the induced maps of families of germs.
var GodementFamiliesMapIsomorphism = godementFamiliesMapIsomorphismThm{family.Add(registry.ProofEntry{
	Name: "GodementFamiliesMapIsomorphism", Key: "prop_b3116d7b06405738",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A,M). " +
			"∀X:set(I). " +
			"∀P:(I→A→set(Z)). " +
			"∀a:(I→M→Z→Z). " +
			"∀F:(A→module_ops(B,D)). " +
			"∀res:(M→D→D). " +
			"∀G:(A→module_ops(B,E)). " +
			"∀res':(M→E→E). " +
			"∀φ:(A→D→E). " +
			"∀J:(A→set(set(M))). " +
			"∀U:A.",
		Hypotheses: []string{
			"coverage(C,J)",
			"«sitePoints»",
			"module_site_presheaf(R,C,F,res)",
			"module_site_presheaf(R,C,G,res')",
			"site_sheaf_map(R,C,F,res,G,res',φ)",
			"∀W:A. W∈C.objects ⇒ module_isomorphism(R,F(W),G(W),φ(W))",
		},
		Conclusion: "module_isomorphism(R,«sourceFamilies»(U),«targetFamilies»(U),«leafProductMap»)",
		Abbrev: Abbrev{
			{Name: "sourceGermFactors", Text: "λq:prod(I,Z). site_stalk(C,P(fst(q)),a(fst(q)),F,res)"},
			{Name: "sourceFamilies", Text: "godement_sheaf(C,X,P,a,F,res)"},
			{Name: "targetGermFactors", Text: "λq:prod(I,Z). site_stalk(C,P(fst(q)),a(fst(q)),G,res')"},
			{Name: "targetFamilies", Text: "godement_sheaf(C,X,P,a,G,res')"},
			{Name: "coordinateStalkMap", Text: "λq:prod(I,Z). " +
				"    site_stalk_map(C,P(fst(q)),a(fst(q)),λW:A. G(W).carrier,res',φ)"},
			{Name: "leafProductMap", Text: "indexed_module_map( " +
				"    godement_lifts(X,P,U),«targetGermFactors»,«coordinateStalkMap»)"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		X *Expr[Set[I]],
		P *Expr[Fun3[I, A, Z, Bool]],
		a *Expr[Fun3[I, M, Z, Z]],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		G *Arrow[A, ModuleOps[B, E]],
		resPrime *Arrow2[M, E, E],
		φ *Arrow2[A, D, E],
		J *Arrow2[A, Set[M], Bool],
		U *Expr[A],
		given Fact,
	) {
		h := b.Conjuncts(
			given,
			"the coverage",
			"each index is a point",
			"the source module presheaf",
			"the target module presheaf",
			"the natural coefficient map",
			"the pointwise coefficient isomorphisms")
		ring := b.Have(
			"the coefficient ring is commutative",
			"comm_ring_on(R)",
			By(h[2], site.ModuleSitePresheafDef.At(R, C, F, res)))
		stalks := b.Have(
			"each active stalk map is an isomorphism",
			Statement{
				Binders: "∀q:prod(I, Z).",
				Hypotheses: []string{
					"q ∈ godement_lifts(X, P, U)",
				},
				Conclusion: "module_isomorphism(R, " +
					"    «sourceGermFactors»(q), " +
					"    «targetGermFactors»(q), " +
					"    «coordinateStalkMap»(q))",
			},
			Derive(func(c *Argument) {
				c.FixAs[pointLift]("q")
				in := c.Assume()
				active := c.Have(
					"the first coordinate of q belongs to X",
					"fst(q)∈X",
					BySets(c.Unfolded(in, godement_trees.GodementLiftsDef)))
				point := c.Have(
					"the coordinates come from a point of the site",
					"site_point(C,J,P(fst(q)),a(fst(q)))",
					By(active, h[1]))
				c.Show(
					"a componentwise coefficient isomorphism gives a stalk isomorphism",
					By(
						site_points.SitePointFiltering.Read(point),
						h[2],
						h[3],
						h[4],
						h[5],
						site.SiteSheafIsomorphismDef.At(R, C, F, res, G, resPrime, φ),
						At(site_points.SiteStalkMapIsomorphism, R, C, c.TermAs[Fun2[A, Z, Bool]]("P(fst(q))"),
							c.TermAs[Fun2[M, Z, Z]]("a(fst(q))"), F, res, G, resPrime, φ)))
			}))
		active := b.TermAs[Set[pointLift]]("godement_lifts(X,P,U)")
		source := b.TermAs[Fun[pointLift, ModuleOps[B, Set[Prod[A, Prod[Z, D]]]]]]("«sourceGermFactors»")
		target := b.TermAs[Fun[pointLift, ModuleOps[B, targetPointGerm]]]("«targetGermFactors»")
		maps := b.TermAs[Fun2[pointLift, Set[Prod[A, Prod[Z, D]]], targetPointGerm]]("«coordinateStalkMap»")
		b.Show(
			"the coordinatewise product of stalk isomorphisms is an isomorphism",
			Simp(Fwd(GodementSheafDef)),
			By(ring, stalks, function_module.IndexedMapIsomorphism.At(R, active, source, target, maps)))
	}),
})}

// GodementFamilyProjection — reading a family of germs at a lift to U is
// linear onto the stalk there: the germ families are a product of stalk
// modules, and evaluation at a factor is linear
// (function_module.IndexedProductEvaluation).
var GodementFamilyProjection = godementFamilyProjectionThm{family.Add(registry.ProofEntry{
	Name: "GodementFamilyProjection",
	Key:  "prop_7ab1a4c80246a4c3",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A,M). " +
			"∀J:(A→set(set(M))). " +
			"∀X:set(I). " +
			"∀P:(I→A→set(Z)). " +
			"∀a:(I→M→Z→Z). " +
			"∀F:(A→module_ops(B,D)). " +
			"∀res:(M→D→D). " +
			"∀U:A. " +
			"∀q:prod(I,Z).",
		Hypotheses: []string{
			"coverage(C,J)",
			"«sitePoints»",
			"module_site_presheaf(R,C,F,res)",
			"U∈C.objects",
			"q∈godement_lifts(X,P,U)",
		},
		Conclusion: "module_homomorphism( " +
			"    R,godement_sheaf(C,X,P,a,F,res,U),«stalkAt»(q),λg:(prod(I,Z)→set(prod(A,prod(Z,D)))). g(q))",
		Abbrev: Abbrev{
			{Name: "stalkAt", Text: "λq:prod(I,Z). site_stalk(C,P(fst(q)),a(fst(q)),F,res)"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		J *Arrow2[A, Set[M], Bool],
		X *Expr[Set[I]],
		P *Expr[Fun3[I, A, Z, Bool]],
		a *Expr[Fun3[I, M, Z, Z]],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		U *Expr[A],
		q *Expr[pointLift],
		given Fact,
	) {
		h := b.Conjuncts(
			given,
			"the coverage",
			"each index is a point",
			"the module presheaf",
			"the object",
			"the lift")
		stalks := b.Have(
			"the stalk at each lift to U is a module",
			"∀p:prod(I,Z). p∈godement_lifts(X,P,U) ⇒ module_on(R,«stalkAt»(p))",
			Derive(func(c *Argument) {
				c.FixAs[pointLift]("p")
				index := c.Have(
					"the lift names a point of the family",
					"fst(p)∈X",
					BySets(c.Assume(), godement_trees.GodementLiftsDef.At(X, P, U)))
				point := c.Have(
					"the named index is a site point",
					"site_point(C,J,P(fst(p)),a(fst(p)))",
					By(index, h[1].At(c.TermAs[I]("fst(p)"))))
				c.Show(
					"the stalk of a module presheaf at a point is a module",
					By(
						site_points.SitePointFiltering.Read(point),
						h[2],
						site_points.StalkModule.At[B, A, M, Z, D, D](R, C, c.TermAs[Fun[A, Set[Z]]]("P(fst(p))"),
							c.TermAs[Fun2[M, Z, Z]]("a(fst(p))"), F, res)))
			}))
		b.Show(
			"evaluation at a factor of a product is linear",
			Unfold(GodementSheafDef),
			By(
				h[4],
				stalks,
				site.ModulePresheafRing.Read(h[2]),
				function_module.IndexedProductEvaluation.At(R, b.TermAs[Set[pointLift]]("godement_lifts(X,P,U)"),
					b.TermAs[Fun[pointLift, ModuleOps[B, pointGerm]]]("«stalkAt»"), q)))
	}),
})}
