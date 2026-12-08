// filtering_refinements.go — refinements a filtering copresheaf provides
// for finitely many lifts at once. Finitely many lifts of one image factor
// through one lift, and finitely many parallel pairs that agree at a lift
// are equalized along one arrow: FilteringSpan and FilteringEqualize for
// n + 1 lifts or pairs.

package site_points

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/category/category"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/registry"
)

// FilteringFiniteRefinement — finitely many lifts x(0), …, x(n) along
// morphisms f(j) into U, all with one image, have a common refinement: one
// lift z along one morphism k into U through which every f(j) factors, its
// factor carrying z to x(j). It is FilteringSpan for n + 1 lifts, by
// induction on n through PointSpanRefinement.
var FilteringFiniteRefinement = filteringFiniteRefinementThm{family.Add(registry.ProofEntry{
	Name: "FilteringFiniteRefinement",
	Key:  "prop_1f10c7f1581ad00c",
	Build: family.Theorem(Statement{
		Binders: "∀C:category_ops(A,M). " +
			"∀P:(A→set(Z)). " +
			"∀a:(M→Z→Z). " +
			"∀U:A. " +
			"∀f:(num→M). " +
			"∀x:(num→Z). " +
			"∀n:num.",
		Hypotheses: []string{"filtering_copresheaf(C, P, a)", "«family»(n)"},
		Conclusion: "«refinement»(n)",
		Abbrev: Abbrev{
			{Name: "family", Text: "λm:num. ∀j:num. " +
				"    j ≤ m ⇒ " +
				"    f(j) ∈ C.morphisms ∧ " +
				"    C.target(f(j)) = U ∧ " +
				"    x(j) ∈ P(C.source(f(j))) ∧ " +
				"    a(f(j),x(j)) = a(f(0),x(0))"},
			{Name: "factor", Text: "λk:M. λz:Z. λj:num. ∃g:M. " +
				"    g ∈ C.morphisms ∧ " +
				"    C.target(g) = C.source(f(j)) ∧ " +
				"    C.source(g) = C.source(k) ∧ " +
				"    C.compose(f(j),g) = k ∧ " +
				"    a(g,z) = x(j)"},
			{Name: "refinement", Text: "λm:num. ∃k:M. ∃z:Z. " +
				"    k ∈ C.morphisms ∧ C.target(k) = U ∧ z ∈ P(C.source(k)) ∧ (∀j:num. j ≤ m ⇒ «factor»(k,z,j))"},
		},
	}, func(
		b *Argument,
		C *Expr[CategoryOps[A, M]],
		P *Arrow2[A, Z, Bool],
		a *Arrow2[M, Z, Z],
		U *Expr[A],
		f *Arrow[Nat, M],
		x *Arrow[Nat, Z],
		point Fact,
	) {
		cop := b.Have(
			"the point is a copresheaf",
			"site_copresheaf(C,P,a)",
			By(FilteringFunctor.Read(point)))
		laws := b.Conjuncts(
			b.Unfolded(cop, SiteCopresheafDef),
			"the category",
			"pushforward",
			"identities",
			"composition")
		composite := category.CompositeMorphism.Read(laws[0]).AsFact()
		ends := category.MorphismEnds.Read(laws[0]).AsFact()
		rightIdentity := category.RightUnit.Read(laws[0]).AsFact()
		identity := category.IdentityMorphism.Read(laws[0]).AsFact()
		assoc := category.Assoc.Read(laws[0]).AsFact()
		zero := b.Ctx().Nat(0)
		f0, x0 := f.Apply(zero), x.Apply(zero)
		b.Induct("n")
		b.Base(
			"the sole member at zero refines itself",
			func(c *Argument) {
				in := c.Assume()
				row := c.Have(
					"the row at index zero is valid",
					"f(0) ∈ C.morphisms ∧ C.target(f(0)) = U ∧ x(0) ∈ P(C.source(f(0)))",
					ByArith(in.At(zero)))
				factors := c.Have(
					"the identity provides the factor at the sole index",
					"∀j:num. j ≤ 0 ⇒ «factor»(f(0),x(0),j)",
					Derive(func(d *Argument) {
						d.FixAs[Nat]("j")
						j0 := d.Have(
							"the index is zero",
							"j = 0",
							ByArith(d.Assume()))
						d.Take(d.TermAs[M]("C.identity(C.source(f(0)))"))
						d.Show(
							"the identity gives the lift and the required composite",
							By(
								j0,
								row,
								ends.At(f0),
								identity.At(d.TermAs[A]("C.source(f(0))")),
								rightIdentity.At(f0),
								laws[2].At(d.TermAs[A]("C.source(f(0))"), x0)))
					}))
				c.Take(f0)
				c.Take(x0)
				c.Show(
					"the first lift provides the entire refinement",
					By(row, factors))
			})
		b.Step(
			"refine the previously synchronized lifts and one more",
			func(c *Argument, ih Fact) {
				c.Do(Simp(Fwd(nat_arith.Add1)))
				valid := c.Assume()
				next := c.TermAs[Nat]("n+1")
				old := c.Have(
					"the shorter family is also compatible",
					"«family»(n)",
					Derive(func(d *Argument) {
						j := d.FixAs[Nat]("j")
						d.Show(
							"indices at most n are at most its successor",
							ByArith(d.Assume(), valid.At(j)))
					}))
				k, y, previous := c.Obtain2As[M, Z](
					"synchronize the first n plus one lifts",
					"«refinement»(n)",
					By(ih, old))
				rOld := c.Conjuncts(
					previous,
					"the old common arrow",
					"it has target U",
					"the old common lift",
					"its factorizations")
				part := c.Have(
					"the appended member is valid",
					"f(n+1) ∈ C.morphisms ∧ "+
						"C.target(f(n+1))=U ∧ "+
						"x(n+1) ∈ P(C.source(f(n+1))) ∧ "+
						"a(f(n+1),x(n+1)) = a(f(0),x(0))",
					ByArith(valid.At(next)))
				g0, base := c.ObtainAs[M](
					"use the factor at index zero",
					"«factor»(k,z,0)",
					ByArith(rOld[3].At(zero)))
				zeroIn := c.Have(
					"zero lies in the old range",
					"0 ≤ n",
					ByArith())
				image := c.Have(
					"the old common lift and the appended lift agree in U",
					"a(k,z) = a(f(n+1),x(n+1))",
					By(base, rOld[2], part, zeroIn, old.At(zero), laws[3].At(g0, f0, y)))
				rr, ss, w, span := c.Obtain3As[M, M, Z](
					"refine the two lifts over U",
					"∃r s:M. ∃w:Z. "+
						"    site_point_span(C,P,a,C.source(k),z,C.source(f(n+1)),x(n+1),r,s,w) ∧ "+
						"    C.compose(k,r) = C.compose(f(n+1),s)",
					By(
						point,
						rOld[0],
						rOld[1],
						rOld[2],
						part,
						image,
						PointSpanRefinement.At(C, P, a, k, f.Apply(next), y, x.Apply(next))))
				data := c.Have(
					"the span has the stated arrows and pushes forward to both lifts",
					"r ∈ C.morphisms ∧ "+
						"s ∈ C.morphisms ∧ "+
						"C.target(r)=C.source(k) ∧ "+
						"C.target(s)=C.source(f(n+1)) ∧ "+
						"C.source(r)=C.source(s) ∧ "+
						"w ∈ P(C.source(r)) ∧ "+
						"a(r,w)=z ∧ "+
						"a(s,w)=x(n+1)",
					By(
						span,
						SitePointSpanDef.At(
							C, P, a, c.TermAs[A]("C.source(k)"), y, c.TermAs[A]("C.source(f(n+1))"), x.Apply(next), rr, ss, w)))
				common := c.Have(
					"the refined composite is still an arrow into U",
					"C.compose(k,r) ∈ C.morphisms ∧ "+
						"C.target(C.compose(k,r))=U ∧ "+
						"C.source(C.compose(k,r))=C.source(r) ∧ "+
						"w ∈ P(C.source(C.compose(k,r)))",
					By(previous, data, composite.At(rr, k)))
				factors := c.Have(
					"all members admit a factor from the common lift",
					"∀j:num. j ≤ n+1 ⇒ «factor»(C.compose(k,r),w,j)",
					Derive(func(d *Argument) {
						j := d.FixAs[Nat]("j")
						bound := d.Assume()
						d.Cases(d.Term("j ≤ n"))
						d.When(
							"an original member",
							func(e *Argument, oldIndex Fact) {
								g, factor := e.ObtainAs[M](
									"take its original factor",
									"∃q:M. "+
										"    q ∈ C.morphisms ∧ "+
										"    C.target(q)=C.source(f(j)) ∧ "+
										"    C.source(q)=C.source(k) ∧ "+
										"    C.compose(f(j),q)=k ∧ "+
										"    a(q,z)=x(j)",
									By(oldIndex, rOld[3].At(j)))
								e.Take(e.TermAs[M]("C.compose(q,r)"))
								e.Show(
									"compose the original factor with the new refinement",
									By(
										oldIndex,
										factor,
										data,
										common,
										old.At(j),
										rOld[0],
										composite.At(rr, g),
										assoc.At(rr, g, f.Apply(j)),
										laws[3].At(rr, g, w)))
							})
						d.Otherwise(
							"the appended member",
							func(e *Argument, off Fact) {
								jLast := e.Have(
									"the last index is n plus one",
									"j = n+1",
									ByArith(bound, off))
								e.Take(ss)
								e.Show(
									"the second leg of the span is its factor",
									By(Normalized, jLast, span, data, common))
							})
					}))
				c.Take(c.TermAs[M]("C.compose(k,r)"))
				c.Take(w)
				c.Show(
					"the refined common lift has all the required factors",
					By(common, factors))
			})
	}),
})}

// FilteringFiniteEqualize — finitely many parallel pairs f(j), g(j) out of W
// that agree at a lift z over W are equalized, all of them, along one
// morphism k into W carrying a lift to z. It is FilteringEqualize for n + 1
// pairs, by induction on n: the next pair is equalized along a further
// refinement of the last one's arrow.
var FilteringFiniteEqualize = filteringFiniteEqualizeThm{family.Add(registry.ProofEntry{
	Name: "FilteringFiniteEqualize",
	Key:  "prop_1cf2d92cb4972955",
	Build: family.Theorem(Statement{
		Binders:    "∀C:category_ops(A,M). ∀P:(A→set(Z)). ∀a:(M→Z→Z). ∀W:A. ∀z:Z. ∀f g:(num→M). ∀n:num.",
		Hypotheses: []string{"filtering_copresheaf(C, P, a)", "z ∈ P(W)", "«family»(n)"},
		Conclusion: "«equalize»(n)",
		Abbrev: Abbrev{
			{Name: "parallel", Text: "λj:num. " +
				"    f(j) ∈ C.morphisms ∧ " +
				"    g(j) ∈ C.morphisms ∧ " +
				"    C.source(f(j)) = W ∧ " +
				"    C.source(g(j)) = W ∧ " +
				"    C.target(f(j)) = C.target(g(j)) ∧ " +
				"    a(f(j),z) = a(g(j),z)"},
			{Name: "family", Text: "λn:num. ∀j:num. j ≤ n ⇒ «parallel»(j)"},
			{Name: "equal along", Text: "λk:M. λj:num. C.compose(f(j),k) = C.compose(g(j),k)"},
			{Name: "equalize", Text: "λn:num. ∃k:M. ∃v:Z. " +
				"    site_point_arrow(C, P, a, W, z, k, v) ∧ (∀j:num. j ≤ n ⇒ «equal along»(k,j))"},
		},
	}, func(
		b *Argument,
		C *Expr[CategoryOps[A, M]],
		P *Arrow2[A, Z, Bool],
		a *Arrow2[M, Z, Z],
		W *Expr[A],
		z *Expr[Z],
		f, g *Arrow[Nat, M],
		given Fact,
	) {
		h := b.Conjuncts(
			given,
			"the filtering copresheaf",
			"the given lift over W")
		lifts := h[0]
		equalize := FilteringEqualize.Read(lifts).AsFact()
		cop := b.Conjuncts(
			b.Unfolded(FilteringFunctor.Read(lifts).AsFact(), SiteCopresheafDef),
			"the category",
			"pushforward",
			"identities",
			"composition")
		composite := category.CompositeMorphism.Read(cop[0]).AsFact()
		assoc := category.Assoc.Read(cop[0]).AsFact()
		zero := b.Ctx().Nat(0)
		b.Induct("n")
		b.Base(
			"equalize the pair at index zero",
			func(c *Argument) {
				input := c.Assume()
				valid := c.Have(
					"the pair at zero is parallel and has equal images",
					"«parallel»(0)",
					ByArith(input.At(zero)))
				k, v, pointed := c.Obtain2As[M, Z](
					"equalize the first pair along a pointed arrow into the lift",
					"∃k:M. ∃v:Z. site_point_arrow(C,P,a,W,z,k,v) ∧ «equal along»(k,0)",
					By(h[1], valid, equalize.At(f.Apply(zero), g.Apply(zero), z)))
				eq := c.Unfolded(pointed, SitePointArrowDef)
				each := c.Have(
					"every index in degree zero is zero",
					"∀j:num. j ≤ 0 ⇒ «equal along»(k,j)",
					Derive(func(d *Argument) {
						d.FixAs[Nat]("j")
						j0 := d.Have(
							"j equals zero",
							"j=0",
							ByArith(d.Assume()))
						d.Show(
							"the chosen equalizer identifies the one pair",
							By(Normalized, eq, j0))
					}))
				c.Take(k)
				c.Take(v)
				c.Show(
					"use the lift and the equalizer of the sole pair",
					By(pointed, each))
			})
		b.Step(
			"keep the previous equalities while equalizing one additional pair",
			func(c *Argument, ih Fact) {
				c.Do(Simp(Fwd(nat_arith.Add1)))
				input := c.Assume()
				short := c.Have(
					"the previous parallel pairs satisfy the same conditions",
					"«family»(n)",
					Derive(func(d *Argument) {
						j := d.FixAs[Nat]("j")
						d.Show(
							"a previous index is still in the range",
							ByArith(d.Assume(), input.At(j)))
					}))
				k, v, found := c.Obtain2As[M, Z](
					"equalize the previous pairs",
					"«equalize»(n)",
					By(ih, short))
				old := c.Unfolded(found, SitePointArrowDef)
				next := c.TermAs[Nat]("n+1")
				latest := c.Have(
					"the added pair is parallel with equal images",
					"«parallel»(n+1)",
					ByArith(input.At(next)))
				fk := c.TermAs[M]("C.compose(f(n+1),k)")
				gk := c.TermAs[M]("C.compose(g(n+1),k)")
				pull := c.Have(
					"the two composites are parallel and agree on the lift at the old source",
					"C.compose(f(n+1),k) ∈ C.morphisms ∧ "+
						"C.compose(g(n+1),k) ∈ C.morphisms ∧ "+
						"C.source(C.compose(f(n+1),k)) = C.source(k) ∧ "+
						"C.source(C.compose(g(n+1),k)) = C.source(k) ∧ "+
						"C.target(C.compose(f(n+1),k)) = C.target(C.compose(g(n+1),k)) ∧ "+
						"a(C.compose(f(n+1),k),v) = a(C.compose(g(n+1),k),v)",
					By(
						old,
						latest,
						composite.At(k, f.Apply(next)),
						composite.At(k, g.Apply(next)),
						cop[3].At(k, f.Apply(next), v),
						cop[3].At(k, g.Apply(next), v)))
				l, w, pointed := c.Obtain2As[M, Z](
					"equalize the added pair along a pointed arrow into the old lift",
					"∃l:M. ∃w:Z. "+
						"    site_point_arrow(C,P,a,C.source(k),v,l,w) ∧ "+
						"    C.compose(C.compose(f(n+1),k),l) = C.compose(C.compose(g(n+1),k),l)",
					By(old, pull, equalize.At(fk, gk, v)))
				newEq := c.Unfolded(pointed, SitePointArrowDef)
				lift := c.Have(
					"the successive refinement lifts the original point",
					"site_point_arrow(C, P, a, W, z, C.compose(k,l), w)",
					Simp(Fwd(SitePointArrowDef)),
					By(old, newEq, composite.At(l, k), cop[3].At(l, k, w)))
				laws := c.Conjuncts(
					old,
					"the old arrow",
					"its target",
					"the old lift",
					"pushforward to the original point",
					"old equalities")
				each := c.Have(
					"the composite equalizes all the pairs",
					"∀j:num. j ≤ n+1 ⇒ «equal along»(C.compose(k,l),j)",
					Derive(func(d *Argument) {
						j := d.FixAs[Nat]("j")
						bound := d.Assume()
						d.Cases(d.Term("j ≤ n"))
						d.When(
							"a previous pair",
							func(e *Argument, in Fact) {
								e.Show(
									"associate both sides and use the earlier equality",
									By(
										in,
										laws[0],
										laws[1],
										laws[4].At(j),
										short.At(j),
										newEq,
										assoc.At(l, k, f.Apply(j)),
										assoc.At(l, k, g.Apply(j))))
							})
						d.Otherwise(
							"the added pair",
							func(e *Argument, off Fact) {
								last := e.Have(
									"j equals n plus one",
									"j = n+1",
									ByArith(bound, off))
								e.Show(
									"associate both sides and use the additional equality",
									By(last, old, latest, newEq, assoc.At(l, k, f.Apply(next)), assoc.At(l, k, g.Apply(next))))
							})
					}))
				c.Take(c.TermAs[M]("C.compose(k,l)"))
				c.Take(w)
				c.Show(
					"the composite arrow and its lift meet all the equalities",
					By(lift, each))
			})
	}),
})}
