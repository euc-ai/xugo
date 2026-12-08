// The nonempty families of arrows into an object cover it, and they form a
// coverage: a covering family pulls back along an arrow to the one leg of a
// common refinement at the point of the site.

package field_etale_site

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/category/category"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/category/site/site_points"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// FieldEtaleCoverMembers — a family covers U exactly when it has a member
// and every member is an arrow into U.
var FieldEtaleCoverMembers = fieldEtaleCoverMembersThm{family.Add(registry.ProofEntry{
	Name: "FieldEtaleCoverMembers", Key: "prop_833a172c01caa564",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_ops(A). ∀K U:set(A). ∀S:set(morphism_triple(set(A), A → A)).",
		Conclusion: "S ∈ field_etale_coverage(M, K, U) ⇔ " +
			"(∃f:morphism_triple(set(A), A → A). f ∈ S) ∧ " +
			"(∀f:morphism_triple(set(A), A → A). " +
			"    f ∈ S ⇒ f ∈ field_etale_site(M, K).morphisms ∧ field_etale_site(M, K).target(f) = U)",
	}, func(a *Argument, M *Expr[FieldOps[A]], K, U *Expr[Set[A]], S *Expr[Set[fieldEtaleArrow]]) {
		a.Iff()
		a.Forward(
			"members of a covering family target the covered object",
			func(b *Argument, cover Fact) {
				unpacked := b.Unfolded(cover, FieldEtaleCoverageDef)
				b.Show(
					"unpack nonemptiness and the target condition",
					BySets(Normalized, unpacked, set_basic.MemberNotEmpty.At(S)))
			})
		a.Backward(
			"an inhabited family of arrows with target U covers U",
			func(b *Argument, arrows Fact) {
				inhabited := b.Have(
					"the family has a member",
					"¬(S = ∅)",
					By(arrows, set_basic.MemberNotEmpty.At(S)))
				b.Show(
					"these are the defining conditions of the field coverage",
					Simp(Fwd(FieldEtaleCoverageDef)),
					BySets(Normalized, arrows, inhabited))
			})
	}),
})}

// FieldEtaleCoverArrow — each member of a covering family of U is an arrow
// into U.
var FieldEtaleCoverArrow = fieldEtaleCoverArrowThm{family.Add(registry.ProofEntry{
	Name: "FieldEtaleCoverArrow", Key: "prop_f43cbbeba4bd6c38",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_ops(A). " +
			"∀K U:set(A). " +
			"∀S:set(morphism_triple(set(A), A → A)). " +
			"∀f:morphism_triple(set(A), A → A).",
		Hypotheses: []string{"S ∈ field_etale_coverage(M, K, U)", "f ∈ S"},
		Conclusion: "f ∈ field_etale_site(M, K).morphisms ∧ field_etale_site(M, K).target(f) = U",
	}, func(
		a *Argument,
		M *Expr[FieldOps[A]],
		K, U *Expr[Set[A]],
		S *Expr[Set[fieldEtaleArrow]],
		f *Expr[fieldEtaleArrow],
		cover, member Fact,
	) {
		a.Show(
			"the definition of coverage fixes the arrow's target",
			BySets(Normalized, member, a.Unfolded(cover, FieldEtaleCoverageDef)))
	}),
})}

// FieldEtaleSingletonCover — one arrow into U alone covers U.
var FieldEtaleSingletonCover = fieldEtaleSingletonCoverThm{family.Add(registry.ProofEntry{
	Name: "FieldEtaleSingletonCover", Key: "prop_e81a5af2de93cd1",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_ops(A). ∀K U:set(A). ∀f:morphism_triple(set(A), A → A).",
		Hypotheses: []string{
			"f ∈ field_etale_site(M, K).morphisms",
			"field_etale_site(M, K).target(f) = U",
		},
		Conclusion: "{f} ∈ field_etale_coverage(M, K, U)",
	}, func(
		a *Argument,
		M *Expr[FieldOps[A]],
		K, U *Expr[Set[A]],
		f *Expr[fieldEtaleArrow],
		arrow, target Fact,
	) {
		exists := a.Have(
			"the singleton contains f",
			"∃h:morphism_triple(set(A), A → A). h ∈ {f}",
			Witness(f),
			BySets())
		typed := a.Have(
			"every member is the arrow f into U",
			Statement{
				Binders: "∀h:morphism_triple(set(A), A → A).",
				Hypotheses: []string{
					"h ∈ {f}",
				},
				Conclusion: "h ∈ field_etale_site(M, K).morphisms ∧ field_etale_site(M, K).target(h) = U",
			},
			Derive(func(b *Argument) {
				b.FixAs[fieldEtaleArrow]("h")
				member := b.Assume()
				same := b.Have(
					"h equals the unique member f",
					"h = f",
					BySets(member))
				b.Show(
					"f is an arrow into U",
					same.Rw(),
					By(arrow, target))
			}))
		a.Show(
			"the singleton is a covering family",
			By(exists, typed, At(FieldEtaleCoverMembers, M, K, U, a.TermAs[Set[fieldEtaleArrow]]("{f}"))))
	}),
})}

// FieldEtaleCoverageOn — over an algebraically closed M the nonempty
// families form a coverage of the field site; a covering family pulls back
// along g by the common refinement of the inclusion of the source of g with
// a lift of it to a member.
var FieldEtaleCoverageOn = fieldEtaleCoverageOnThm{family.Add(registry.ProofEntry{
	Name: "FieldEtaleCoverageOn", Key: "prop_9eaeb99c5c67d23d",
	Build: family.Theorem(Statement{
		Binders:    "∀M:field_on(A). ∀K:set(A).",
		Hypotheses: []string{"algebraically_closed_field(M)", "subfield(M, K)"},
		Conclusion: "coverage(field_etale_site(M, K), field_etale_coverage(M, K))",
	}, func(a *Argument, ambient field.FieldFact[on.M], K *Expr[Set[A]], closed, base Fact) {
		M := a.TermAs[FieldOps[A]]("M")
		C := a.TermAs[category.CategoryOps[Set[A], fieldEtaleArrow]]("field_etale_site(M, K)")
		P := a.TermAs[Fun2[Set[A], Fun[A, A], Bool]]("field_etale_lifts(M, K)")
		push := a.TermAs[Fun2[fieldEtaleArrow, Fun[A, A], Fun[A, A]]]("field_etale_push")
		cat := a.Have(
			"the field site is a category",
			"category(field_etale_site(M, K))",
			By(FieldEtaleCategory.Read(ambient).At(K)))
		point := a.Have(
			"the embeddings into M are a point of the site",
			"site_point(field_etale_site(M, K), "+
				"    field_etale_coverage(M, K), "+
				"    field_etale_lifts(M, K), "+
				"    field_etale_push)",
			By(closed, base, FieldEtaleSitePointOn.Read(ambient).At(K)))
		laws := a.Conjuncts(
			a.Unfolded(FieldEtaleCopresheaf.Read(ambient).At(K), site_points.SiteCopresheafDef),
			"the site is a category",
			"a pushed lift lies over the target",
			"the identity pushes a lift to itself",
			"pushing along a composite pushes twice")
		pushIn := laws[1]
		endpoints := At(FieldEtaleEndpoints, M, K)
		a.Show(
			"the nonempty families of arrows form a coverage",
			Simp(Fwd(site.CoverageDef)),
			SplitConjAll(
				Case(
					"the site is a category",
					By(cat)),
				Case(
					"each member of a covering family is an arrow",
					By(FieldEtaleCoverArrow)),
				Case(
					"each member of a covering family targets the covered object",
					By(FieldEtaleCoverArrow)),
				Case(
					"the identity arrow alone covers its object",
					Derive(func(b *Argument) {
						U := b.FixAs[Set[A]]("U")
						object := b.Assume()
						identity := category.IdentityMorphism.Read(cat).AsFact().At(U)
						b.Show(
							"the identity is an arrow into U",
							By(
								object,
								identity,
								At(
									FieldEtaleSingletonCover,
									M,
									K,
									U,
									b.TermAs[fieldEtaleArrow]("field_etale_site(M, K).identity(U)"))))
					})),
				Case(
					"a covering family pulls back along an arrow into its object",
					Derive(func(b *Argument) {
						U := b.FixAs[Set[A]]("U")
						S := b.FixAs[Set[fieldEtaleArrow]]("S")
						g := b.FixAs[fieldEtaleArrow]("g")
						given := b.Assume()
						f, member := b.ObtainAs[fieldEtaleArrow](
							"choose an arrow in the nonempty cover",
							"∃f:morphism_triple(set(A), A → A). "+
								"    f ∈ S ∧ f ∈ field_etale_site(M, K).morphisms ∧ field_etale_site(M, K).target(f) = U",
							By(given, At(FieldEtaleCoverMembers, M, K, U, S)))
						V := b.TermAs[Set[A]]("field_etale_site(M, K).source(g)")
						x := b.TermAs[Fun[A, A]]("«inclusion of»(field_etale_site(M, K).source(g))")
						lift := b.Have(
							"the inclusion of the source of g is a lift there",
							"«inclusion of»(field_etale_site(M, K).source(g)) ∈ "+
								"field_etale_lifts(M, K, field_etale_site(M, K).source(g))",
							By(
								given,
								category.MorphismEnds.Read(cat).AsFact().At(g),
								FieldEtaleInclusionLift.Read(ambient).At(K, V)))
						w := b.TermAs[Fun[A, A]]("field_etale_push(g, «inclusion of»(field_etale_site(M, K).source(g)))")
						pushed := b.Have(
							"pushed along g it is a lift on the target of f",
							"field_etale_push(g, «inclusion of»(field_etale_site(M, K).source(g))) ∈ "+
								"field_etale_lifts(M, K, f.target)",
							By(given, member, lift, endpoints.At(f), pushIn.At(g, x)))
						y, lifted := b.ObtainAs[Fun[A, A]](
							"lift it back along f",
							"∃y:(A → A). "+
								"    y ∈ field_etale_lifts(M, K, f.source) ∧ "+
								"    field_etale_push(f, y) = "+
								"    field_etale_push(g, «inclusion of»(field_etale_site(M, K).source(g)))",
							By(closed, base, member, pushed, FieldEtaleLiftAlongArrow.Read(ambient).At(K, f, w)))
						r, k, _, square := b.Obtain3As[fieldEtaleArrow, fieldEtaleArrow, Fun[A, A]](
							"refine the two lifts to one, along which g and f agree",
							"∃r k:morphism_triple(set(A), A → A). ∃z:(A → A). "+
								"    site_point_span(field_etale_site(M, K), "+
								"        field_etale_lifts(M, K), "+
								"        field_etale_push, "+
								"        field_etale_site(M, K).source(g), "+
								"        «inclusion of»(field_etale_site(M, K).source(g)), "+
								"        field_etale_site(M, K).source(f), "+
								"        y, "+
								"        r, "+
								"        k, "+
								"        z) ∧ "+
								"    field_etale_site(M, K).compose(g, r) = field_etale_site(M, K).compose(f, k)",
							By(
								site_points.SitePointFiltering.Read(point),
								given,
								member,
								lift,
								lifted,
								endpoints.At(f),
								site_points.PointSpanRefinement.At(C, P, push, g, f, x, y)))
						legs := b.Unfolded(square, site_points.SitePointSpanDef)
						b.Take(b.TermAs[Set[fieldEtaleArrow]]("{r}"))
						b.Show(
							"the one leg r covers the source of g and factors through f",
							SplitConj(
								Case(
									"the leg r alone covers the source of g",
									By(legs, At(FieldEtaleSingletonCover, M, K, V, r))),
								Case(
									"r completes a square with f",
									Derive(func(c *Argument) {
										c.FixAs[fieldEtaleArrow]("h")
										inside := c.Assume()
										same := c.Have(
											"the only leg is r",
											"h = r",
											BySets(inside))
										c.Take(f)
										c.Take(k)
										c.Show(
											"k carries the source of r into the source of f",
											By(member, legs, same))
									}))))
					})),
				Case(
					"composites of nonempty covers form a nonempty cover",
					Derive(func(b *Argument) {
						U := b.FixAs[Set[A]]("U")
						S := b.FixAs[Set[fieldEtaleArrow]]("S")
						b.FixAs[Fun[fieldEtaleArrow, Set[fieldEtaleArrow]]]("T")
						given := b.Assume()
						W, composites := b.LetAs[Set[fieldEtaleArrow]](
							"W",
							"{field_etale_site(M, K).compose(f, h):morphism_triple(set(A), A → A) | "+
								"    f:morphism_triple(set(A), A → A), "+
								"    h:morphism_triple(set(A), A → A) | "+
								"    f ∈ S ∧ h ∈ T(f)}")
						inhabited := b.Have(
							"there is a composite of a cover member and one of its refinements",
							"∃w:morphism_triple(set(A), A → A). w ∈ W",
							Derive(func(r *Argument) {
								_, fMember := r.ObtainAs[fieldEtaleArrow](
									"choose a member of the original family",
									"∃f:morphism_triple(set(A), A → A). f ∈ S",
									By(given, At(FieldEtaleCoverMembers, M, K, U, S)))
								_, hMember := r.ObtainAs[fieldEtaleArrow](
									"choose a member of its covering family",
									"∃h:morphism_triple(set(A), A → A). h ∈ T(f)",
									By(
										given,
										fMember,
										At(
											FieldEtaleCoverMembers,
											M,
											K,
											r.TermAs[Set[A]]("field_etale_site(M, K).source(f)"),
											r.TermAs[Set[fieldEtaleArrow]]("T(f)"))))
								r.Take(r.TermAs[fieldEtaleArrow]("field_etale_site(M, K).compose(f, h)"))
								r.Show(
									"their composite belongs to the composed family",
									BySets(composites, fMember, hMember))
							}))
						typed := b.Have(
							"each member of the composed family is an arrow to U",
							Statement{
								Binders: "∀w:morphism_triple(set(A), A → A).",
								Hypotheses: []string{
									"w ∈ W",
								},
								Conclusion: "w ∈ field_etale_site(M, K).morphisms ∧ field_etale_site(M, K).target(w) = U",
							},
							Derive(func(r *Argument) {
								r.FixAs[fieldEtaleArrow]("w")
								inW := r.Assume()
								f, h, factors := r.Obtain2As[fieldEtaleArrow, fieldEtaleArrow](
									"read both factors of w",
									"∃f h:morphism_triple(set(A), A → A). f ∈ S ∧ h ∈ T(f) ∧ w = field_etale_site(M, K).compose(f, h)",
									BySets(composites, inW))
								first := r.Have(
									"the first factor is a site arrow into U",
									"f ∈ field_etale_site(M, K).morphisms ∧ field_etale_site(M, K).target(f) = U",
									By(given, factors, At(FieldEtaleCoverArrow, M, K, U, S, f)))
								second := r.Have(
									"the second factor is a site arrow into the source of the first",
									"h ∈ field_etale_site(M, K).morphisms ∧ "+
										"field_etale_site(M, K).target(h) = field_etale_site(M, K).source(f)",
									By(
										given,
										factors,
										At(
											FieldEtaleCoverArrow,
											M,
											K,
											r.TermAs[Set[A]]("field_etale_site(M, K).source(f)"),
											r.TermAs[Set[fieldEtaleArrow]]("T(f)"),
											h)))
								composed := r.Have(
									"the two arrows compose with the same target as f",
									"field_etale_site(M, K).compose(f, h) ∈ field_etale_site(M, K).morphisms ∧ "+
										"field_etale_site(M, K).target(field_etale_site(M, K).compose(f, h)) = "+
										"field_etale_site(M, K).target(f)",
									By(first, second, category.CompositeMorphism.Read(cat).AsFact().At(h, f)))
								equality := r.Have(
									"w is this composite",
									"w = field_etale_site(M, K).compose(f, h)",
									By(factors))
								r.Show(
									"composition gives an arrow into the target of the first family",
									equality.Rw(),
									By(composed, first))
							}))
						b.Show(
							"nonempty composites into U form a cover",
							By(composites, inhabited, typed, At(FieldEtaleCoverMembers, M, K, U, W)))
					}))))
	}),
})}
