// The tuples of a family form a presheaf, and a decomposition of it can be
// chosen class by class.
//
// A morphism into the object a tuple lives over pulls the tuple back, so the
// tuples of one degree are a presheaf on the category. A decomposition is a
// set of components through exactly one of which every tuple factors, by
// exactly one morphism. Given a class R of tuples into which every tuple
// factors, uniquely, and such that two members of R a tuple factors into are
// linked by a factor, the members of R reached from one tuple are the
// members reached from any of them, and choosing one member of each class by
// ε gives a decomposition.

package cech_complex

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/category/category"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// OverlapTuplesPresheaf — the tuples of one degree over a family of
// morphisms form a presheaf on the category: over an object, the tuples that
// live over it, restricted along a morphism by composing every leg with it.
var OverlapTuplesPresheaf = overlapTuplesPresheafThm{family.Add(registry.ProofEntry{
	Name: "OverlapTuplesPresheaf",
	Key:  "prop_7ba9ff81adfe1e58",
	Build: family.Theorem(Statement{
		Binders:    "∀C:category_ops(A, M). ∀S:set(M). ∀n:num.",
		Hypotheses: []string{"category(C)", "S ⊆ C.morphisms"},
		Conclusion: "site_presheaf(C, «tuples over», «pull»)",
		Abbrev: Abbrev{
			{Name: "tuples over", Text: "λU:A. " +
				"    {t:prod(num, num → prod(M, M)) | t ∈ overlap_tuples(C, S, n) ∧ overlap_source(C, t) = U}"},
			{Name: "pull", Text: "λh:M. λt:prod(num, num → prod(M, M)). overlap_pull(C, t, h)"},
		},
	}, func(b *Argument, C *Expr[CategoryOps[A, M]], S *Expr[Set[M]], n *Expr[Nat], cat, members Fact) {
		b.Show(
			"pulling back restricts, trivially along an identity and twice along a composite",
			Simp(Fwd(site.SitePresheafDef)),
			SplitConjAll(
				Case(
					"the base is a category",
					By(cat)),
				Case(
					"a tuple pulled back along f lives over the source of f",
					Derive(func(c *Argument) {
						f := c.FixAs[M]("f")
						t := c.FixAs[overlapTuple]("s")
						given := c.Assume()
						c.Show(
							"pulling back keeps the degree and moves the tuple to the source of f",
							BySets(given, cat, members, OverlapPullTuple.At(C, S, n, t, f)))
					})),
				Case(
					"pulling back along the identity of its object leaves a tuple as it is",
					Derive(func(c *Argument) {
						c.FixAs[A]("U")
						t := c.FixAs[overlapTuple]("s")
						given := c.Assume()
						c.Show(
							"the identity is a right unit for every leg",
							BySets(given, cat, OverlapPullIdentity.At(C, S, n, t)))
					})),
				Case(
					"pulling back along a composite pulls back twice",
					Derive(func(c *Argument) {
						f := c.FixAs[M]("f")
						g := c.FixAs[M]("g")
						t := c.FixAs[overlapTuple]("s")
						given := c.Assume()
						c.Show(
							"composition associates with every leg",
							BySets(given, cat, OverlapPullCompose.At(C, S, n, t, g, f)))
					}))))
	}),
})}

// OverlapDecompositionCriterion — a class R of tuples of one degree into
// which every tuple factors, by a unique morphism into each member it
// reaches, and whose members reached from one tuple are linked by a factor,
// gives a decomposition: one member of R for each class, picked by ε.
var OverlapDecompositionCriterion = overlapDecompositionCriterionThm{family.Add(registry.ProofEntry{
	Name: "OverlapDecompositionCriterion",
	Key:  "prop_a32184c2ea967ce4",
	Build: family.Sections(Statement{
		Binders: "∀C:category_ops(A, M). ∀S:set(M). ∀p:num. ∀R:set(prod(num, num → prod(M, M))).",
		Hypotheses: []string{
			"category(C)",
			"R ⊆ overlap_tuples(C, S, p)",
			"∀t:prod(num, num → prod(M, M)). " +
				"    t ∈ overlap_tuples(C, S, p) ⇒ " +
				"    (∃c:prod(num, num → prod(M, M)). ∃k:M. c ∈ R ∧ «factor»(t, c, k))",
			"∀t c:prod(num, num → prod(M, M)). ∀k l:M. " +
				"    t ∈ overlap_tuples(C, S, p) ∧ c ∈ R ∧ «factor»(t, c, k) ∧ «factor»(t, c, l) ⇒ k = l",
			"∀t c d:prod(num, num → prod(M, M)). ∀k l:M. " +
				"    t ∈ overlap_tuples(C, S, p) ∧ c ∈ R ∧ d ∈ R ∧ «factor»(t, c, k) ∧ «factor»(t, d, l) ⇒ " +
				"    (∃n:M. «factor»(c, d, n))",
		},
		Conclusion: "overlap_decomposition(C, " +
			"    S, " +
			"    p, " +
			"    {c:prod(num, num → prod(M, M)) | c ∈ R ∧ «pick»(c) = c})",
		Abbrev: Abbrev{
			{Name: "factor", Text: "λt:prod(num, num → prod(M, M)). λc:prod(num, num → prod(M, M)). λk:M. " +
				"    k ∈ C.morphisms ∧ " +
				"    C.source(k) = overlap_source(C, t) ∧ " +
				"    C.target(k) = overlap_source(C, c) ∧ " +
				"    t = overlap_pull(C, c, k)"},
			{Name: "candidates", Text: "λt:prod(num, num → prod(M, M)). " +
				"    {u:prod(num, num → prod(M, M)) | u ∈ R ∧ (∃k:M. «factor»(t, u, k))}"},
			// The pick is a choice applied to the class, so that two tuples
			// with one class have one pick by congruence.
			{Name: "choose", Text: "λE:set(prod(num, num → prod(M, M))). εe:prod(num, num → prod(M, M)). " +
				"    e ∈ E"},
			{Name: "pick", Text: "λt:prod(num, num → prod(M, M)). «choose»(«candidates»(t))"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		class := ctx.Lemma(Statement{
			Binders: "∀C:category_ops(A, M). " +
				"∀S:set(M). " +
				"∀p:num. " +
				"∀R:set(prod(num, num → prod(M, M))). " +
				"∀t c:prod(num, num → prod(M, M)).",
			Hypotheses: []string{
				"category(C)",
				"R ⊆ overlap_tuples(C, S, p)",
				"∀t c d:prod(num, num → prod(M, M)). ∀k l:M. " +
					"    t ∈ overlap_tuples(C, S, p) ∧ c ∈ R ∧ d ∈ R ∧ «factor»(t, c, k) ∧ «factor»(t, d, l) ⇒ " +
					"    (∃n:M. «factor»(c, d, n))",
				"t ∈ overlap_tuples(C, S, p)",
				"c ∈ «candidates»(t)",
			},
			Conclusion: "«candidates»(t) = «candidates»(c)",
		}, func(
			a *Argument,
			C *Expr[CategoryOps[A, M]],
			S *Expr[Set[M]],
			p *Expr[Nat],
			R *Expr[Set[overlapTuple]],
			t, c *Expr[overlapTuple],
			cat, inTuples, linked, tuple, candidate Fact,
		) {
			inR := a.Have(
				"c is a member of R",
				"c ∈ R",
				BySets(candidate))
			k, kFactor := a.ObtainAs[M](
				"choose a factor of t into c",
				"∃k:M. «factor»(t, c, k)",
				BySets(candidate))
			a.Show(
				"a member of R reached from one is reached from the other",
				Simp(Fwd(set_basic.Extension.Inst[overlapTuple]())),
				Derive(func(b *Argument) {
					d := b.FixAs[overlapTuple]("d")
					b.Iff()
					b.Forward(
						"a member reached from t is reached from c",
						func(q *Argument, member Fact) {
							data := q.Have(
								"d is a member of R that t factors into",
								"d ∈ R ∧ (∃l:M. «factor»(t, d, l))",
								BySets(member))
							l, lFactor := q.ObtainAs[M](
								"choose the factor of t into d",
								"∃l:M. «factor»(t, d, l)",
								By(data))
							link := q.Have(
								"c and d are linked by a factor",
								"∃n:M. «factor»(c, d, n)",
								By(tuple, inR, data, kFactor, lFactor, linked.At(t, c, d, k, l)))
							q.Show(
								"so d is reached from c",
								BySets(data, link))
						})
					b.Backward(
						"a member reached from c is reached from t through c",
						func(q *Argument, member Fact) {
							data := q.Have(
								"d is a member of R that c factors into",
								"d ∈ R ∧ (∃l:M. «factor»(c, d, l))",
								BySets(member))
							l, lFactor := q.ObtainAs[M](
								"choose the factor of c into d",
								"∃l:M. «factor»(c, d, l)",
								By(data))
							dTuple := q.Have(
								"d is a tuple",
								"d ∈ overlap_tuples(C, S, p)",
								BySets(inTuples, data))
							through := q.Have(
								"t factors into d through c",
								"«factor»(t, d, C.compose(l, k))",
								By(
									cat,
									dTuple,
									kFactor,
									lFactor,
									category.CompositeMorphism.Read(cat).AsFact().At(k, l),
									OverlapPullCompose.At(C, S, p, d, l, k)))
							reachedD := q.Have(
								"so t factors into d",
								"∃n:M. «factor»(t, d, n)",
								Witness(q.TermAs[M]("C.compose(l, k)")),
								By(through))
							q.Show(
								"and d is reached from t",
								BySets(data, reachedD))
						})
				}))
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			C *Expr[CategoryOps[A, M]],
			S *Expr[Set[M]],
			p *Expr[Nat],
			R *Expr[Set[overlapTuple]],
			cat, inTuples, reached, unique, linked Fact,
		) {
			_, representatives := a.LetAs[Set[overlapTuple]](
				"N",
				"{c:prod(num, num → prod(M, M)) | c ∈ R ∧ «pick»(c) = c}")
			choose := a.Term("«choose»")
			a.Show(
				"each tuple factors through the pick of its class and through no other representative",
				Simp(Fwd(OverlapDecompositionDef)),
				SplitConj(
					Case(
						"the representatives are tuples",
						BySets(representatives, inTuples)),
					Case(
						"every tuple factors through exactly one representative, by exactly one morphism",
						Derive(func(b *Argument) {
							t := b.FixAs[overlapTuple]("t")
							tuple := b.Assume()
							e, _, some := b.Obtain2As[overlapTuple, M](
								"t factors into a member of R",
								"∃e:prod(num, num → prod(M, M)). ∃m:M. e ∈ R ∧ «factor»(t, e, m)",
								By(tuple, reached.At(t)))
							inhabited := b.Have(
								"so the class of t is not empty",
								"∃c:prod(num, num → prod(M, M)). c ∈ «candidates»(t)",
								Witness(e),
								BySets(some))
							_, chosen := b.ObtainChosen(
								"the pick of t lies in its class",
								"∃c:prod(num, num → prod(M, M)). c ∈ «candidates»(t)",
								inhabited)
							c, designation := b.LetAs[overlapTuple]("c", "«pick»(t)")
							inR := b.Have(
								"the pick is a member of R",
								"c ∈ R",
								BySets(chosen))
							sameClass := b.Have(
								"t and its pick have one class",
								"«candidates»(t) = «candidates»(c)",
								By(cat, inTuples, linked, tuple, chosen, At(class, C, S, p, R, t, c)))
							samePick := b.Have(
								"one class has one pick",
								"«pick»(t) = «pick»(c)",
								sameClass.CongrArg(choose),
								Basic())
							fixed := b.Have(
								"so the pick of the pick is itself",
								"«pick»(c) = c",
								By(samePick, designation))
							member := b.Have(
								"the pick is a representative",
								"c ∈ N",
								BySets(representatives, inR, fixed))
							k, factor := b.ObtainAs[M](
								"choose the factor of t into its pick",
								"∃k:M. «factor»(t, c, k)",
								BySets(chosen))
							b.Take(c)
							b.Take(k)
							only := b.Have(
								"a representative t factors through is its pick, by the same factor",
								"∀d:prod(num, num → prod(M, M)). ∀l:M. d ∈ N ∧ «factor»(t, d, l) ⇒ d = c ∧ l = k",
								Derive(func(q *Argument) {
									d := q.FixAs[overlapTuple]("d")
									l := q.FixAs[M]("l")
									given := q.Assume()
									representative := q.Have(
										"d is a member of R that picks itself",
										"d ∈ R ∧ «pick»(d) = d",
										BySets(representatives, given))
									reachedD := q.Have(
										"d is in the class of t",
										"d ∈ «candidates»(t)",
										BySets(representative, given))
									classD := q.Have(
										"t and d have one class",
										"«candidates»(t) = «candidates»(d)",
										By(cat, inTuples, linked, tuple, reachedD, At(class, C, S, p, R, t, d)))
									pickD := q.Have(
										"one class has one pick",
										"«pick»(t) = «pick»(d)",
										classD.CongrArg(choose),
										Basic())
									same := q.Have(
										"so d is the pick of t",
										"d = c",
										By(Normalized, representative, designation, pickD))
									q.Show(
										"and the factor into the pick is unique",
										By(tuple, inR, given, same, factor, unique.At(t, c, l, k)))
								}))
							b.Show(
								"the pick and its factor are the unique representative and morphism",
								By(member, factor, only))
						}))))
		})
	}),
})}
