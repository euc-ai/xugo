// point_coverage.go — the coverage the points of a covariant functor to
// sets define: finitely many morphisms into an object cover it when every
// point over the object lifts along one of them.

package pointed_presheaf

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/category/category"
	"github.com/euc-ai/xugo/library/proofs/category/site/cech/cech_complex"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/category/site/site_points"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/registry"
)

// PointSurjectiveCoverage — for a covariant functor P to sets on C under
// which every finite family of morphisms into an object has a finite
// fibre decomposition in every degree, the finite families into an object
// that reach every point over it form a decomposable coverage. The
// identity reaches every point; a composite family reaches a point by
// lifting it twice; a covering family pulls back along g to the second
// legs of the components of a fibre decomposition of degree one of the
// family with g adjoined, a point over the source of g being carried,
// with a lift of its image along a member, by one component.
var PointSurjectiveCoverage = pointSurjectiveCoverageThm{family.Add(registry.ProofEntry{
	Name: "PointSurjectiveCoverage",
	Key:  "prop_9613f2e231b68f04",
	Build: family.Sections(Statement{
		Binders: "∀C:category_ops(A, M). ∀P:(A → set(Z)). ∀a:(M → Z → Z).",
		Hypotheses: []string{
			"site_copresheaf(C, P, a)",
			"∀U:A. ∀S:set(M). ∀p:num. " +
				"    U ∈ C.objects ∧ finite(S) ∧ (∀f:M. f ∈ S ⇒ f ∈ C.morphisms ∧ C.target(f) = U) ⇒ " +
				"    (∃N:set(prod(num, num → prod(M, M))). " +
				"        finite(N) ∧ overlap_fibre_decomposition(C, P, a, S, p, N))",
		},
		Conclusion: "decomposable_coverage(C, «pointCoverage»)",
		Abbrev: Abbrev{
			{Name: "pointCoverage", Text: "λU:A. " +
				"    {S:set(M) | " +
				"        finite(S) ∧ " +
				"        (∀f:M. f ∈ S ⇒ f ∈ C.morphisms ∧ C.target(f) = U) ∧ " +
				"        (∀x:Z. x ∈ P(U) ⇒ (∃f:M. ∃y:Z. f ∈ S ∧ y ∈ P(C.source(f)) ∧ a(f, y) = x))}"},
			{Name: "secondLegs", Text: "{snd(snd(c, 1)):M | " +
				"    c:prod(num, num → prod(M, M)) | " +
				"    c ∈ N ∧ fst(snd(c, 0)) ∈ S ∧ fst(snd(c, 1)) = g}"},
			{Name: "composites", Text: "{C.compose(f, h):M | f:M, h:M | f ∈ S ∧ h ∈ T(f)}"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		pullback := ctx.Lemma(Statement{
			Binders: "∀C:category_ops(A, M). " +
				"∀P:(A → set(Z)). " +
				"∀a:(M → Z → Z). " +
				"∀U:A. " +
				"∀S:set(M). " +
				"∀g:M. " +
				"∀N:set(prod(num, num → prod(M, M))).",
			Hypotheses: []string{
				"site_copresheaf(C, P, a)",
				"S ∈ «pointCoverage»(U)",
				"g ∈ C.morphisms",
				"C.target(g) = U",
				"finite(N)",
				"overlap_fibre_decomposition(C, P, a, insert(g, S), 1, N)",
			},
			Conclusion: "«secondLegs» ∈ «pointCoverage»(C.source(g)) ∧ " +
				"(∀h:M. " +
				"    h ∈ «secondLegs» ⇒ " +
				"    (∃f k:M. " +
				"        f ∈ S ∧ " +
				"        k ∈ C.morphisms ∧ " +
				"        C.source(k) = C.source(h) ∧ " +
				"        C.target(k) = C.source(f) ∧ " +
				"        C.compose(f, k) = C.compose(g, h)))",
		}, func(
			arg *Argument,
			C *Expr[CategoryOps[A, M]],
			P *Arrow[A, Set[Z]],
			a *Arrow2[M, Z, Z],
			U *Expr[A],
			S *Expr[Set[M]],
			g *Expr[M],
			N *Expr[Set[overlapTuple]],
			given Fact,
		) {
			assumptions := arg.Conjuncts(
				given,
				"P is a covariant functor to sets",
				"S covers U",
				"g is a morphism",
				"into U",
				"N is finite",
				"N decomposes the pairs of S with g adjoined fibrewise")
			push := arg.Conjuncts(
				arg.Unfolded(assumptions[0], site_points.SiteCopresheafDef),
				"C is a category",
				"pushing forward lands over the target",
				"the identity pushes each point to itself",
				"pushing forward along a composite pushes twice")
			fibre := arg.Conjuncts(
				arg.Unfolded(assumptions[5], OverlapFibreDecompositionDef),
				"N decomposes the tuples of degree one",
				"one component carries any two lifts of one point")
			tuples := arg.Conjuncts(
				arg.Unfolded(fibre[0], cech_complex.OverlapDecompositionDef),
				"the components are tuples",
				"every tuple factors uniquely through a component")
			squares := arg.Have(
				"each component is a commuting square over two members",
				Statement{
					Binders: "∀c:prod(num, num → prod(M, M)).",
					Hypotheses: []string{
						"c ∈ N",
					},
					Conclusion: "snd(snd(c, 0)) ∈ C.morphisms ∧ " +
						"snd(snd(c, 1)) ∈ C.morphisms ∧ " +
						"C.target(snd(snd(c, 0))) = C.source(fst(snd(c, 0))) ∧ " +
						"C.target(snd(snd(c, 1))) = C.source(fst(snd(c, 1))) ∧ " +
						"C.source(snd(snd(c, 1))) = C.source(snd(snd(c, 0))) ∧ " +
						"C.compose(fst(snd(c, 1)), snd(snd(c, 1))) = C.compose(fst(snd(c, 0)), snd(snd(c, 0)))",
				},
				Derive(func(b *Argument) {
					b.FixAs[overlapTuple]("c")
					component := b.Assume()
					tuple := b.Have(
						"a component is a tuple of degree one",
						"c ∈ overlap_tuples(C, insert(g, S), 1)",
						BySets(tuples[0], component))
					b.Show(
						"its two entries are the sides of the square",
						By(b.Simplified(tuple, Fwd(cech_complex.OverlapTuplesDef))))
				}))
			within := arg.Have(
				"the second legs are among the second legs of all components",
				"«secondLegs» ⊆ image(λc:prod(num, num → prod(M, M)). snd(snd(c, 1)), N)",
				BySets())
			finitelyMany := arg.Have(
				"there are finitely many second legs",
				"finite(«secondLegs»)",
				By(
					assumptions[4],
					within,
					finite_set.FiniteImage.At(
						arg.TermAs[Fun[overlapTuple, M]]("λc:prod(num, num → prod(M, M)). snd(snd(c, 1))"), N),
					finite_set.FiniteSubset))
			intoSource := arg.Have(
				"the second legs are morphisms into the source of g",
				"∀h:M. h ∈ «secondLegs» ⇒ h ∈ C.morphisms ∧ C.target(h) = C.source(g)",
				BySets(squares))
			reach := arg.Have(
				"every point over the source of g lifts along a second leg",
				"∀x:Z. x ∈ P(C.source(g)) ⇒ (∃h:M. ∃z:Z. h ∈ «secondLegs» ∧ z ∈ P(C.source(h)) ∧ a(h, z) = x)",
				Derive(func(b *Argument) {
					x := b.FixAs[Z]("x")
					over := b.Assume()
					pushed := b.Have(
						"x pushed along g lies over U",
						"a(g, x) ∈ P(U)",
						By(Normalized, push[1].At(g, x), assumptions[2], assumptions[3], over))
					_, _, lift := b.Obtain2As[M, Z](
						"the pushed point lifts along a member f of S",
						"∃f:M. ∃y:Z. f ∈ S ∧ y ∈ P(C.source(f)) ∧ a(f, y) = a(g, x)",
						By(assumptions[1], pushed))
					w, wDef := b.LetAs[Fun[Nat, Prod[M, Z]]]("w", "λj:num. COND(j = 0, (f, y), (g, x))")
					values := b.Have(
						"w lists the two lifts",
						"fst(w(0)) = f ∧ snd(w(0)) = y ∧ fst(w(1)) = g ∧ snd(w(1)) = x",
						ByArith(wDef, pairs.Fst, pairs.Snd))
					oneFibre := b.Have(
						"the two lifts lie over one point of U",
						Statement{
							Binders: "∀j:num.",
							Hypotheses: []string{
								"j ≤ 1",
							},
							Conclusion: "fst(w(j)) ∈ insert(g, S) ∧ " +
								"snd(w(j)) ∈ P(C.source(fst(w(j)))) ∧ " +
								"a(fst(w(j)), snd(w(j))) = a(fst(w(0)), snd(w(0)))",
						},
						Derive(func(c *Argument) {
							c.FixAs[Nat]("j")
							bound := c.Assume()
							c.Cases(c.Term("j = 0"))
							c.When(
								"the lift along f",
								func(d *Argument, zero Fact) {
									d.Show(
										"f is a member of S",
										zero.Rw(),
										BySets(values, lift))
								})
							c.Otherwise(
								"the lift along g",
								func(d *Argument, nonzero Fact) {
									one := d.Have(
										"the other index is one",
										"j = 1",
										ByArith(bound, nonzero))
									d.Show(
										"g is the adjoined member",
										one.Rw(),
										BySets(values, lift, over))
								})
						}))
					c, z, carried := b.Obtain2As[overlapTuple, Z](
						"one component carries a point to both lifts",
						"∃c:prod(num, num → prod(M, M)). ∃z:Z. "+
							"    c ∈ N ∧ "+
							"    z ∈ P(overlap_source(C, c)) ∧ "+
							"    (∀j:num. j ≤ 1 ⇒ fst(snd(c, j)) = fst(w(j)) ∧ a(snd(snd(c, j)), z) = snd(w(j)))",
						By(fibre[1].At(w), oneFibre))
					entries := b.Conjuncts(
						carried,
						"c is a component",
						"z lies over its object",
						"its entries carry z to the two lifts")
					indices := b.Have(
						"the pair has the indices zero and one",
						"0 ≤ 1 ∧ 1 ≤ 1",
						ByArith())
					b.Take(b.TermAs[M]("snd(snd(c, 1))"))
					b.Take(z)
					b.Show(
						"the second leg of c carries z to x",
						By(
							entries[0],
							entries[1],
							entries[2].At(b.TermAs[Nat]("0")),
							entries[2].At(b.TermAs[Nat]("1")),
							indices,
							values,
							lift,
							squares.At(c),
							cech_complex.OverlapSourceDef))
				}))
			refine := arg.Have(
				"each second leg composed with g factors through a member of S",
				Statement{
					Binders: "∀h:M.",
					Hypotheses: []string{
						"h ∈ «secondLegs»",
					},
					Conclusion: "∃f k:M. " +
						"    f ∈ S ∧ " +
						"    k ∈ C.morphisms ∧ " +
						"    C.source(k) = C.source(h) ∧ " +
						"    C.target(k) = C.source(f) ∧ " +
						"    C.compose(f, k) = C.compose(g, h)",
				},
				Derive(func(b *Argument) {
					b.FixAs[M]("h")
					leg := b.Assume()
					c, component := b.UnpackAs[overlapTuple](leg, "c")
					b.Take(b.TermAs[M]("fst(snd(c, 0))"))
					b.Take(b.TermAs[M]("snd(snd(c, 0))"))
					b.Show(
						"through the first entry of c",
						By(Normalized, component, squares.At(c)))
				}))
			arg.Show(
				"the second legs cover the source of g and refine S along g",
				By(finitelyMany, intoSource, reach, refine))
		})
		return ctx.Theorem(headline, func(
			arg *Argument,
			C *Expr[CategoryOps[A, M]],
			P *Arrow[A, Set[Z]],
			a *Arrow2[M, Z, Z],
			copresheaf, fibres Fact,
		) {
			laws := arg.Conjuncts(
				arg.Unfolded(copresheaf, site_points.SiteCopresheafDef),
				"C is a category",
				"pushing forward lands over the target",
				"the identity pushes each point to itself",
				"pushing forward along a composite pushes twice")
			siteCategory, identityLaw, compositionLaw := laws[0], laws[2], laws[3]
			arg.Show(
				"the point-surjective families satisfy the clauses of a decomposable coverage",
				Simp(Fwd(cech_complex.DecomposableCoverageDef), Fwd(site.CoverageDef)),
				SplitConjAll(
					Case(
						"C is a category",
						By(siteCategory)),
					Case(
						"a covering family consists of morphisms",
						BySets()),
					Case(
						"whose target is the object covered",
						BySets()),
					Case(
						"the identity of an object covers it",
						Derive(func(b *Argument) {
							U := b.FixAs[A]("U")
							object := b.Assume()
							b.Show(
								"the identity carries each point over U to itself",
								BySets(
									object,
									identityLaw,
									category.IdentityMorphism.Read(siteCategory).AsFact().At(U),
									finite_set.FiniteSing))
						})),
					Case(
						"a covering family pulls back along every morphism into its object",
						Derive(func(b *Argument) {
							U := b.FixAs[A]("U")
							S := b.FixAs[Set[M]]("S")
							g := b.FixAs[M]("g")
							given := b.Assume()
							N, decomposition := b.ObtainAs[Set[overlapTuple]](
								"S with g adjoined has a finite fibre decomposition of degree one",
								"∃N:set(prod(num, num → prod(M, M))). "+
									"    finite(N) ∧ overlap_fibre_decomposition(C, P, a, insert(g, S), 1, N)",
								BySets(
									fibres.At(U, b.TermAs[Set[M]]("insert(g, S)"), b.TermAs[Nat]("1")),
									given,
									finite_set.FiniteInsert))
							b.Take(b.TermAs[Set[M]]("«secondLegs»"))
							b.Show(
								"the second legs of its components",
								By(copresheaf, given, decomposition, At(pullback, C, P, a, U, S, g, N)))
						})),
					Case(
						"covering families of the members of a covering family compose",
						Derive(func(b *Argument) {
							b.FixAs[A]("U")
							S := b.FixAs[Set[M]]("S")
							T := b.FixAs[Fun[M, Set[M]]]("T")
							parts := b.Conjuncts(
								b.Assume(),
								"U is an object",
								"S covers U",
								"T(f) covers the source of each member f")
							finitelyMany := b.Have(
								"there are finitely many composites",
								"finite(«composites»)",
								BySets(
									parts[1],
									parts[2],
									finite_set.FiniteProductDependent.At(
										b.TermAs[Fun2[M, M, M]]("λf:M. λh:M. C.compose(f, h)"), S, T)))
							intoU := b.Have(
								"the composites are morphisms into U",
								"∀k:M. k ∈ «composites» ⇒ k ∈ C.morphisms ∧ C.target(k) = U",
								BySets(parts[1], parts[2], category.CompositeMorphism.Read(siteCategory)))
							reach := b.Have(
								"every point over U lifts along a composite",
								"∀x:Z. x ∈ P(U) ⇒ (∃k:M. ∃z:Z. k ∈ «composites» ∧ z ∈ P(C.source(k)) ∧ a(k, z) = x)",
								Derive(func(c *Argument) {
									c.FixAs[Z]("x")
									over := c.Assume()
									f, _, first := c.Obtain2As[M, Z](
										"x lifts along a member f of S",
										"∃f:M. ∃y:Z. f ∈ S ∧ y ∈ P(C.source(f)) ∧ a(f, y) = x",
										By(parts[1], over))
									h, z, second := c.Obtain2As[M, Z](
										"y lifts along a member h of T(f)",
										"∃h:M. ∃z:Z. h ∈ T(f) ∧ z ∈ P(C.source(h)) ∧ a(h, z) = y",
										By(parts[2].At(f), first))
									c.Take(c.TermAs[M]("C.compose(f, h)"))
									c.Take(z)
									c.Show(
										"pushing z along f ∘ h pushes it along h, then along f",
										By(
											first,
											second,
											parts[1],
											parts[2].At(f),
											compositionLaw.At(h, f, z),
											category.CompositeMorphism.Read(siteCategory).AsFact().At(h, f)))
								}))
							b.Show(
								"the composites cover U",
								By(finitelyMany, intoU, reach))
						})),
					Case(
						"a covering family has a decomposition of its overlaps in each degree",
						Derive(func(b *Argument) {
							U := b.FixAs[A]("U")
							S := b.FixAs[Set[M]]("S")
							p := b.FixAs[Nat]("p")
							given := b.Assume()
							N, decomposition := b.ObtainAs[Set[overlapTuple]](
								"S has a finite fibre decomposition of degree p",
								"∃N:set(prod(num, num → prod(M, M))). finite(N) ∧ overlap_fibre_decomposition(C, P, a, S, p, N)",
								By(fibres.At(U, S, p), given))
							b.Take(N)
							b.Show(
								"a fibre decomposition is a decomposition",
								By(decomposition, OverlapFibreDecompositionDef))
						}))))
		})
	}),
	Reading: "The coverage is the one the points of P define: finitely many morphisms into U " +
		"cover U when every point over U lifts along one of them. The hypothesis asks finite fibre " +
		"decompositions only of finite families into an object; finiteness of N is what makes the " +
		"family pulled back along g finite. The empty family covers an object over which P is empty.",
})}
