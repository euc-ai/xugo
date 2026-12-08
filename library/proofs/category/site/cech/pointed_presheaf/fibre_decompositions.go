// fibre_decompositions.go — a point gives fibre decompositions: the
// components of a decomposition, read through the lifts of a point, meet each
// lift tuple once. Equal coordinates come from one component by one arrow,
// and finitely many parallel pairs of arrows that a point equalizes, or
// finitely many factorizations, are equalized or refined over one lift.

package pointed_presheaf

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/category/category"
	"github.com/euc-ai/xugo/library/proofs/category/site/cech/cech_complex"
	"github.com/euc-ai/xugo/library/proofs/category/site/site_points"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

type overlapTuple = Prod[Nat, Fun[Nat, Prod[M, M]]]

// componentLiftTupleEntries — the lift tuple of a tuple t of degree n
// at a point z is a sequence y padded past n exactly when, entry by entry,
// y has the member of t and the leg of t carrying z.
var componentLiftTupleEntries = componentLiftTupleEntriesThm{family.Add(registry.ProofEntry{
	Name: "componentLiftTupleEntries",
	Key:  "prop_467dcdad3212a5f8",
	Build: family.Theorem(Statement{
		Binders: "∀C:category_ops(A, M). " +
			"∀a:(M → Z → Z). " +
			"∀S:set(M). " +
			"∀n:num. " +
			"∀t:prod(num, num → prod(M, M)). " +
			"∀z:Z. " +
			"∀y:(num → prod(M, Z)).",
		Hypotheses: []string{
			"t ∈ overlap_tuples(C, S, n)",
			"∀j:num. n < j ⇒ y(j) = junk",
		},
		Conclusion: "component_lift_tuple(a, t, z) = y ⇔ " +
			"(∀j:num. j ≤ n ⇒ fst(snd(t, j)) = fst(y(j)) ∧ a(snd(snd(t, j)), z) = snd(y(j)))",
	}, func(
		b *Argument,
		C *Expr[CategoryOps[A, M]],
		a *Arrow2[M, Z, Z],
		S *Expr[Set[M]],
		n *Expr[Nat],
		t *Expr[overlapTuple],
		z *Expr[Z],
		y *Arrow[Nat, Prod[M, Z]],
		tuple, padded Fact,
	) {
		degree := b.Have(
			"the tuple has degree n",
			"fst(t) = n",
			BySets(tuple, cech_complex.OverlapTuplesDef.At(C, S, n)))
		b.Iff()
		b.Forward(
			"read the coordinates at each active index",
			func(c *Argument, equal Fact) {
				c.FixAs[Nat]("j")
				active := c.Assume()
				pointwise := c.Have(
					"the two sequences agree at j",
					"component_lift_tuple(a, t, z, j) = y(j)",
					By(Normalized, equal))
				pair := c.Have(
					"the active pair is the corresponding pair of y",
					"(fst(snd(t, j)), a(snd(snd(t, j)), z)) = y(j)",
					By(c.Simplified(pointwise, Fwd(componentLiftTupleDef), Fwd(degree), Fwd(active))))
				first := c.TermAs[M]("fst(snd(t, j))")
				second := c.TermAs[Z]("a(snd(snd(t, j)), z)")
				c.Show(
					"compare both projections of the active pair",
					By(pair, pairs.Fst.At(first, second), pairs.Snd.At(first, second)))
			})
		b.Backward(
			"the active coordinates and the padding determine the sequence",
			func(c *Argument, entries Fact) {
				c.Do(Funext())
				j := c.FixAs[Nat]("j")
				c.Cases(c.Term("j ≤ n"))
				c.When(
					"an active entry",
					func(d *Argument, active Fact) {
						d.Show(
							"both projections are the prescribed ones",
							Simp(Fwd(componentLiftTupleDef), Fwd(degree), Fwd(active)),
							By(Normalized, active, entries.At(j), pairs.PairEta.At(y.Apply(j))))
					})
				c.Otherwise(
					"past the degree both entries are junk",
					func(d *Argument, inactive Fact) {
						past := d.Have(
							"the index is past n",
							"n < j",
							ByArith(inactive))
						d.Show(
							"y is padded there",
							Simp(Fwd(componentLiftTupleDef), Fwd(degree), Fwd(inactive)),
							By(past, padded.At(j)))
					})
			})
	}),
})}

// pointPreservesOverlapDecomposition identifies the fibre of a
// decomposed overlap at a point with the product of its lifts.
var PointPreservesOverlapDecomposition = pointPreservesOverlapDecompositionThm{family.Add(registry.ProofEntry{
	Name: "PointPreservesOverlapDecomposition",
	Key:  "prop_c20150e7f897993b",
	Build: family.Theorem(Statement{
		Binders: "∀C:category_ops(A,M). " +
			"∀J:(A→set(set(M))). " +
			"∀P:(A→set(Z)). " +
			"∀a:(M→Z→Z). " +
			"∀U:A. " +
			"∀S:set(M). " +
			"∀n:num. " +
			"∀K:set(prod(num,num→prod(M,M))).",
		Hypotheses: []string{
			"site_point(C,J,P,a)",
			"S ⊆ C.morphisms",
			"∀f:M. f ∈ S ⇒ C.target(f)=U",
			"overlap_decomposition(C,S,n,K)",
		},
		Conclusion: "overlap_fibre_decomposition(C,P,a,S,n,K)",
		Abbrev: Abbrev{
			{Name: "normalize", Text: "λy:(num→prod(M,Z)). λj:num. COND(j ≤ n,y(j),junk)"},
			{Name: "reads", Text: "λt:prod(num,num→prod(M,M)). λz:Z. λy:(num→prod(M,Z)). ∀j:num. " +
				"    j ≤ n ⇒ fst(snd(t,j))=fst(y(j)) ∧ a(snd(snd(t,j)),z)=snd(y(j))"},
		},
	}, func(
		b *Argument,
		C *Expr[CategoryOps[A, M]],
		J *Arrow2[A, Set[M], Bool],
		P *Arrow2[A, Z, Bool],
		a *Arrow2[M, Z, Z],
		U *Expr[A],
		S *Expr[Set[M]],
		n *Expr[Nat],
		K *Expr[Set[overlapTuple]],
		given Fact,
	) {
		hypotheses := b.Conjuncts(
			given,
			"the point",
			"the cover arrows",
			"their common target",
			"the overlap decomposition")
		point, coverArrows, commonTarget, overlapDecomposition :=
			hypotheses[0], hypotheses[1], hypotheses[2], hypotheses[3]
		cop := b.Have(
			"the point is a copresheaf",
			"site_copresheaf(C,P,a)",
			By(site_points.FilteringFunctor.Read(site_points.SitePointFiltering.Read(point))))
		laws := b.Conjuncts(
			b.Unfolded(cop, site_points.SiteCopresheafDef),
			"the category",
			"pushforward",
			"identity law",
			"composition law")
		pushforward := laws[1]
		decomp := b.Conjuncts(
			b.Unfolded(overlapDecomposition, cech_complex.OverlapDecompositionDef),
			"each component is an overlap tuple",
			"unique factorization")
		b.Do(Simp(Fwd(OverlapFibreDecompositionDef)), SplitConj(
			Case(
				"the components already form a decomposition",
				By(overlapDecomposition)),
			Case(
				"a compatible family of lifts has a unique lifted component",
				Derive(func(c *Argument) {
					c.FixAs[Fun[Nat, Prod[M, Z]]]("y")
					good := c.Conjuncts(
						c.Assume(),
						"the members",
						"the lifts",
						"the equal common images")
					normal := c.TermAs[Fun[Nat, Prod[M, Z]]]("«normalize»(y)")
					normData := c.Have(
						"the normalized tuple has the given active entries",
						Statement{
							Binders: "∀j:num.",
							Hypotheses: []string{
								"j ≤ n",
							},
							Conclusion: "fst(«normalize»(y, j)) ∈ S ∧ " +
								"snd(«normalize»(y, j)) ∈ P(C.source(fst(«normalize»(y, j)))) ∧ " +
								"a(fst(«normalize»(y, j)), snd(«normalize»(y, j))) = " +
								"a(fst(«normalize»(y, 0)), snd(«normalize»(y, 0)))",
						},
						Derive(func(d *Argument) {
							j := d.FixAs[Nat]("j")
							in := d.Assume()
							zero := d.Have(
								"zero is within the degree",
								"0 ≤ n",
								ByArith())
							d.Show(
								"the active j-th and zeroth entries are unchanged",
								Simp(Fwd(in), Fwd(zero)),
								By(in, good[0].At(j), good[1].At(j), good[2].At(j)))
						}))
					normPad := c.Have(
						"inactive entries of the normalized tuple are junk",
						"∀j:num. n < j ⇒ «normalize»(y,j)=junk",
						Derive(func(d *Argument) {
							d.FixAs[Nat]("j")
							d.Show(
								"the defining conditional gives junk",
								ByArith(d.Assume()))
						}))
					valid := c.Have(
						"the normalized lift list is a lift tuple",
						"«normalize»(y) ∈ lift_tuples(C,P,a,S,n)",
						Simp(Fwd(liftTuplesDef)),
						BySets(normData, normPad))
					t, z, rep := c.Obtain2As[overlapTuple, Z](
						"take a lifted tuple representing the given coordinates",
						"∃t:prod(num,num→prod(M,M)). ∃z:Z. "+
							"    t ∈ overlap_tuples(C,S,n) ∧ "+
							"    z ∈ P(overlap_source(C,t)) ∧ "+
							"    component_lift_tuple(a,t,z)=«normalize»(y)",
						By(
							point,
							coverArrows,
							commonTarget,
							valid,
							liftTupleRepresentative.At(C, J, P, a, U, S, n, normal)))
					cc, k, fac := c.Obtain2As[overlapTuple, M](
						"factor the representing tuple through a component",
						"∃c:prod(num,num→prod(M,M)). ∃k:M. "+
							"    c ∈ K ∧ "+
							"    k ∈ C.morphisms ∧ "+
							"    C.source(k)=overlap_source(C,t) ∧ "+
							"    C.target(k)=overlap_source(C,c) ∧ "+
							"    t=overlap_pull(C,c,k)",
						By(rep, decomp[1].At(t)))
					w := c.TermAs[Z]("a(k,z)")
					active := c.Have(
						"the component belongs to the overlap tuples",
						"c ∈ overlap_tuples(C,S,n)",
						BySets(fac, decomp[0]))
					lift := c.Have(
						"the pushed lift lies over the component",
						"a(k,z) ∈ P(overlap_source(C,c))",
						By(rep, fac, pushforward.At(k, z)))
					coordinates := c.Have(
						"the component and pushed lift give the given coordinates",
						"component_lift_tuple(a,c,a(k,z))=«normalize»(y)",
						By(cop, rep, fac, active, componentLiftTuplePull.At(C, P, a, S, n, cc, k, z)))
					reads := c.Have(
						"the component realizes the active coordinates",
						"«reads»(c,a(k,z),y)",
						By(active, coordinates, normPad, componentLiftTupleEntries.At(C, a, S, n, cc, w, normal)))
					unique := c.Have(
						"every other realization is the same lifted component",
						Statement{
							Binders: "∀c':prod(num, num → prod(M, M)). ∀z':Z.",
							Hypotheses: []string{
								"c' ∈ K",
								"z' ∈ P(overlap_source(C, c'))",
								"«reads»(c', z', y)",
							},
							Conclusion: "c' = c ∧ z' = a(k, z)",
						},
						Derive(func(d *Argument) {
							ccPrime, zPrime := d.FixAs[overlapTuple]("c'"), d.FixAs[Z]("z'")
							in := d.Assume()
							validPrime := d.Have(
								"the other component is an overlap tuple",
								"c' ∈ overlap_tuples(C,S,n)",
								BySets(in, decomp[0]))
							same := d.Have(
								"the other normalized coordinates are those of the chosen component",
								"component_lift_tuple(a,c',z')=component_lift_tuple(a,c,a(k,z))",
								By(
									in,
									validPrime,
									coordinates,
									normPad,
									componentLiftTupleEntries.At(C, a, S, n, ccPrime, zPrime, normal)))
							d.Show(
								"common refinement and unique factorization identify the components",
								By(given, fac, lift, in, same, componentLiftUnique.At(C, J, P, a, S, n, K, ccPrime, cc, zPrime, w)))
						}))
					c.Take(cc)
					c.Take(w)
					c.Show(
						"this is a unique lifted component with the prescribed coordinates",
						By(fac, lift, reads, unique))
				})),
		))
	}),
})}

// equalLiftTuplesCommonPull — two tuples whose lift tuples at two points
// agree come, over a lift where the point equalizes their legs, from one
// tuple.
var equalLiftTuplesCommonPull = equalLiftTuplesCommonPullThm{family.Add(registry.ProofEntry{
	Name: "equalLiftTuplesCommonPull",
	Key:  "prop_9918562c9ff0953c",
	Build: family.Theorem(Statement{
		Binders: "∀C:category_ops(A,M). " +
			"∀J:(A→set(set(M))). " +
			"∀P:(A→set(Z)). " +
			"∀a:(M→Z→Z). " +
			"∀S:set(M). " +
			"∀n:num. " +
			"∀t u:prod(num,num→prod(M,M)). " +
			"∀x y:Z.",
		Hypotheses: []string{
			"site_point(C,J,P,a)",
			"t ∈ overlap_tuples(C,S,n)",
			"u ∈ overlap_tuples(C,S,n)",
			"x ∈ P(overlap_source(C,t))",
			"y ∈ P(overlap_source(C,u))",
			"component_lift_tuple(a,t,x) = component_lift_tuple(a,u,y)",
		},
		Conclusion: "∃r s:M. ∃z:Z. " +
			"    site_point_span(C,P,a,overlap_source(C,t),x,overlap_source(C,u),y,r,s,z) ∧ " +
			"    overlap_pull(C,t,r) = overlap_pull(C,u,s)",
		Abbrev: Abbrev{
			{Name: "ft", Text: "λj:num. fst(snd(t,j))"},
			{Name: "gt", Text: "λj:num. snd(snd(t,j))"},
			{Name: "fu", Text: "λj:num. fst(snd(u,j))"},
			{Name: "gu", Text: "λj:num. snd(snd(u,j))"},
		},
	}, func(
		b *Argument,
		C *Expr[CategoryOps[A, M]],
		J *Arrow2[A, Set[M], Bool],
		P *Arrow2[A, Z, Bool],
		a *Arrow2[M, Z, Z],
		S *Expr[Set[M]],
		n *Expr[Nat],
		t, u *Expr[overlapTuple],
		x, y *Expr[Z],
		given Fact,
	) {
		hypotheses := b.Conjuncts(
			given,
			"the point",
			"the first overlap tuple",
			"the second overlap tuple",
			"the first lift",
			"the second lift",
			"the two lifts have the same coordinates")
		point2, firstOverlapTuple, secondOverlapTuple, firstLift, secondLift, twoLiftsHave :=
			hypotheses[0], hypotheses[1], hypotheses[2], hypotheses[3], hypotheses[4], hypotheses[5]
		point := b.Conjuncts(
			b.Unfolded(site_points.SitePointFiltering.Read(point2).AsFact(), site_points.FilteringCopresheaf),
			"the copresheaf",
			"a lift exists",
			"common neighbourhoods",
			"equalizers")
		cop := b.Conjuncts(
			b.Unfolded(point[0], site_points.SiteCopresheafDef),
			"the category",
			"pushforward",
			"identities",
			"composition")
		siteCategory, compositionLaw := cop[0], cop[3]
		composite := category.CompositeMorphism.Read(siteCategory).AsFact()
		assoc := category.Assoc.Read(siteCategory).AsFact()
		Wt, Wu := b.TermAs[A]("overlap_source(C,t)"), b.TermAs[A]("overlap_source(C,u)")
		objects := b.Have(
			"the tuple sources are objects",
			"overlap_source(C,t) ∈ C.objects ∧ overlap_source(C,u) ∈ C.objects",
			By(
				siteCategory,
				firstOverlapTuple,
				secondOverlapTuple,
				cech_complex.OverlapSourceObject.At(C, S, n, t),
				cech_complex.OverlapSourceObject.At(C, S, n, u)))
		r, s, z, span := b.Obtain3As[M, M, Z](
			"choose a pointed common neighbourhood",
			"∃r s:M. ∃z:Z. site_point_span(C,P,a,overlap_source(C,t),x,overlap_source(C,u),y,r,s,z)",
			By(objects, firstLift, secondLift, point[2].At(Wt, Wu, x, y)))
		legs := b.Have(
			"the arrows r and s carry z to the prescribed lifts",
			"r ∈ C.morphisms ∧ "+
				"s ∈ C.morphisms ∧ "+
				"C.target(r) = overlap_source(C,t) ∧ "+
				"C.target(s) = overlap_source(C,u) ∧ "+
				"C.source(r)=C.source(s) ∧ "+
				"z ∈ P(C.source(r)) ∧ "+
				"a(r,z)=x ∧ "+
				"a(s,z)=y",
			By(span, site_points.SitePointSpanDef.At(C, P, a, Wt, x, Wu, y, r, s, z)))
		atT := b.Conjuncts(
			b.Unfolded(firstOverlapTuple, cech_complex.OverlapTuplesDef),
			"the first degree",
			"the first active entries",
			"the first padding")
		atU := b.Conjuncts(
			b.Unfolded(secondOverlapTuple, cech_complex.OverlapTuplesDef),
			"the second degree",
			"the second active entries",
			"the second padding")
		coordinates := b.Have(
			"the active members and the images of lift coordinates agree",
			"∀j:num. j ≤ n ⇒ «ft»(j) = «fu»(j) ∧ a(«gt»(j),x) = a(«gu»(j),y)",
			Derive(func(c *Argument) {
				c.FixAs[Nat]("j")
				in := c.Assume()
				matching := c.Have(
					"the two active pairs of coordinates agree",
					"component_lift_tuple(a,t,x,j) = component_lift_tuple(a,u,y,j)",
					By(twoLiftsHave))
				c.Show(
					"read the member and point image from the common pair",
					By(c.Simplified(
						matching,
						Fwd(componentLiftTupleDef),
						Fwd(atT[0]),
						Fwd(atU[0]),
						Fwd(in),
						Fwd(pairs.PairEq),
						Fwd(pairs.Fst),
						Fwd(pairs.Snd))))
			}))
		pairsAgree := b.Have(
			"the two lists of composed legs are parallel and agree on z",
			Statement{
				Binders: "∀j:num.",
				Hypotheses: []string{
					"j ≤ n",
				},
				Conclusion: "C.compose(«gt»(j), r) ∈ C.morphisms ∧ " +
					"C.compose(«gu»(j), s) ∈ C.morphisms ∧ " +
					"C.source(C.compose(«gt»(j), r)) = C.source(r) ∧ " +
					"C.source(C.compose(«gu»(j), s)) = C.source(r) ∧ " +
					"C.target(C.compose(«gt»(j), r)) = C.target(C.compose(«gu»(j), s)) ∧ " +
					"a(C.compose(«gt»(j), r), z) = a(C.compose(«gu»(j), s), z)",
			},
			Derive(func(c *Argument) {
				j := c.FixAs[Nat]("j")
				in := c.Assume()
				gt, gu := c.TermAs[M]("«gt»(j)"), c.TermAs[M]("«gu»(j)")
				c.Show(
					"precomposed legs share their member's source and carry z to the matching lifts",
					By(
						in,
						legs,
						atT[1].At(j),
						atU[1].At(j),
						coordinates.At(j),
						cech_complex.OverlapSourceDef.At(C, t),
						cech_complex.OverlapSourceDef.At(C, u),
						composite.At(r, gt),
						composite.At(s, gu),
						compositionLaw.At(r, gt, z),
						compositionLaw.At(s, gu, z)))
			}))
		f := b.TermAs[Fun[Nat, M]]("λj:num. C.compose(«gt»(j),r)")
		g := b.TermAs[Fun[Nat, M]]("λj:num. C.compose(«gu»(j),s)")
		k, w, eq := b.Obtain2As[M, Z](
			"equalize the two lists on a common refinement",
			"∃k:M. ∃w:Z. "+
				"    site_point_arrow(C,P,a,C.source(r),z,k,w) ∧ "+
				"    (∀j:num. j ≤ n ⇒ C.compose(C.compose(«gt»(j),r),k)=C.compose(C.compose(«gu»(j),s),k))",
			By(
				site_points.SitePointFiltering.Read(point2),
				legs,
				pairsAgree,
				site_points.FilteringFiniteEqualize.At(C, P, a, b.TermAs[A]("C.source(r)"), z, f, g, n)))
		arrow := b.Unfolded(eq, site_points.SitePointArrowDef)
		equal := b.Conjuncts(
			arrow,
			"the equalizing arrow",
			"its target",
			"the lift",
			"its pushforward",
			"the equalized legs")
		refinedSpan := b.Have(
			"compose the two pointed arrows with the equalizer",
			"site_point_span( "+
				"    C,P,a,overlap_source(C,t),x,overlap_source(C,u),y,C.compose(r,k),C.compose(s,k),w)",
			Simp(Fwd(site_points.SitePointSpanDef)),
			By(
				legs,
				arrow,
				composite.At(k, r),
				composite.At(k, s),
				compositionLaw.At(k, r, w),
				compositionLaw.At(k, s, w)))
		pulled := b.Have(
			"the two tuples agree after the refined pullbacks",
			"overlap_pull(C,t,C.compose(r,k)) = overlap_pull(C,u,C.compose(s,k))",
			Simp(
				Fwd(cech_complex.OverlapPullDef),
				Fwd(atT[0]),
				Fwd(atU[0]),
				Fwd(pairs.PairEq),
				Fwd(pairs.Fst),
				Fwd(pairs.Snd)),
			SplitConj(
				Case(
					"the degrees remain the same",
					Basic()),
				Case(
					"the two lists have the same entries",
					Funext(),
					Derive(func(c *Argument) {
						j := c.FixAs[Nat]("j")
						c.Cases(c.Term("j ≤ n"))
						c.When(
							"an active entry",
							func(d *Argument, in Fact) {
								gt, gu := d.TermAs[M]("«gt»(j)"), d.TermAs[M]("«gu»(j)")
								d.Show(
									"the members agree and the equalizer identifies both legs",
									Simp(Fwd(in), Fwd(pairs.PairEq), Fwd(pairs.Fst), Fwd(pairs.Snd)),
									By(
										in,
										legs,
										equal[0],
										equal[1],
										equal[4].At(j),
										atT[1].At(j),
										atU[1].At(j),
										coordinates.At(j),
										cech_complex.OverlapSourceDef.At(C, t),
										cech_complex.OverlapSourceDef.At(C, u),
										assoc.At(k, r, gt),
										assoc.At(k, s, gu)))
							})
						c.Otherwise(
							"past the degree",
							func(d *Argument, off Fact) {
								d.Show(
									"both tuples are padded with junk",
									Simp(Fwd(off)),
									Basic())
							})
					})),
			))
		b.Take(b.TermAs[M]("C.compose(r,k)"))
		b.Take(b.TermAs[M]("C.compose(s,k)"))
		b.Take(w)
		b.Show(
			"the refined span induces one common tuple",
			By(refinedSpan, pulled))
	}),
})}

// componentLiftUnique — under a fibre decomposition the component
// and the point over it that give a lift tuple are unique.
var componentLiftUnique = componentLiftUniqueThm{family.Add(registry.ProofEntry{
	Name: "componentLiftUnique",
	Key:  "prop_f032f68c058a4208",
	Build: family.Theorem(Statement{
		Binders: "∀C:category_ops(A,M). " +
			"∀J:(A→set(set(M))). " +
			"∀P:(A→set(Z)). " +
			"∀a:(M→Z→Z). " +
			"∀S:set(M). " +
			"∀n:num. " +
			"∀K:set(prod(num,num→prod(M,M))). " +
			"∀t u:prod(num,num→prod(M,M)). " +
			"∀x y:Z.",
		Hypotheses: []string{
			"site_point(C,J,P,a)",
			"S ⊆ C.morphisms",
			"overlap_decomposition(C,S,n,K)",
			"t ∈ K",
			"u ∈ K",
			"x ∈ P(overlap_source(C,t))",
			"y ∈ P(overlap_source(C,u))",
			"component_lift_tuple(a,t,x) = component_lift_tuple(a,u,y)",
		},
		Conclusion: "t=u ∧ x=y",
	}, func(
		b *Argument,
		C *Expr[CategoryOps[A, M]],
		J *Arrow2[A, Set[M], Bool],
		P *Arrow2[A, Z, Bool],
		a *Arrow2[M, Z, Z],
		S *Expr[Set[M]],
		n *Expr[Nat],
		K *Expr[Set[overlapTuple]],
		t, u *Expr[overlapTuple],
		x, y *Expr[Z],
		given Fact,
	) {
		hypotheses := b.Conjuncts(
			given,
			"the point",
			"the cover arrows",
			"the overlap decomposition",
			"the first component",
			"the second component",
			"the first lift",
			"the second lift",
			"equality of the lift tuple")
		point, coverArrows, overlapDecomposition, firstComponent, secondComponent, firstLift, secondLift, equalityLiftTuple :=
			hypotheses[0],
			hypotheses[1],
			hypotheses[2],
			hypotheses[3],
			hypotheses[4],
			hypotheses[5],
			hypotheses[6],
			hypotheses[7]
		base := b.Conjuncts(
			b.Unfolded(overlapDecomposition, cech_complex.OverlapDecompositionDef),
			"components are overlap tuples",
			"unique factorization")
		tuples := b.Have(
			"the two components are overlap tuples",
			"t ∈ overlap_tuples(C,S,n) ∧ u ∈ overlap_tuples(C,S,n)",
			BySets(firstComponent, secondComponent, base[0]))
		cat := b.Have(
			"the site has a category",
			"category(C)",
			By(
				site_points.FilteringFunctor.Read(site_points.SitePointFiltering.Read(point)),
				site_points.SiteCopresheafDef.At(C, P, a)))
		r, s, z, span := b.Obtain3As[M, M, Z](
			"find a common pointed refinement of both representatives",
			"∃r s:M. ∃z:Z. "+
				"    site_point_span(C,P,a,overlap_source(C,t),x,overlap_source(C,u),y,r,s,z) ∧ "+
				"    overlap_pull(C,t,r)=overlap_pull(C,u,s)",
			By(
				point,
				firstLift,
				secondLift,
				equalityLiftTuple,
				tuples,
				equalLiftTuplesCommonPull.At(C, J, P, a, S, n, t, u, x, y)))
		legs := b.Have(
			"both arrows carry the common lift to the given lifts",
			"r ∈ C.morphisms ∧ "+
				"s ∈ C.morphisms ∧ "+
				"C.target(r)=overlap_source(C,t) ∧ "+
				"C.target(s)=overlap_source(C,u) ∧ "+
				"C.source(r)=C.source(s) ∧ "+
				"a(r,z)=x ∧ "+
				"a(s,z)=y",
			By(
				span,
				site_points.SitePointSpanDef.At(
					C, P, a, b.TermAs[A]("overlap_source(C,t)"), x, b.TermAs[A]("overlap_source(C,u)"), y, r, s, z)))
		pulled := b.Have(
			"the common pulled tuple is valid over the common source",
			"overlap_pull(C,t,r) ∈ overlap_tuples(C,S,n) ∧ overlap_source(C,overlap_pull(C,t,r))=C.source(r)",
			By(cat, coverArrows, tuples, legs, cech_complex.OverlapPullTuple.At(C, S, n, t, r)))
		w := b.TermAs[overlapTuple]("overlap_pull(C,t,r)")
		_, _, fact := b.Obtain2As[overlapTuple, M](
			"factor the common tuple through its unique component",
			"∃c:prod(num,num→prod(M,M)). ∃k:M. "+
				"    c ∈ K ∧ "+
				"    k ∈ C.morphisms ∧ "+
				"    C.source(k)=overlap_source(C,overlap_pull(C,t,r)) ∧ "+
				"    C.target(k)=overlap_source(C,c) ∧ "+
				"    overlap_pull(C,t,r)=overlap_pull(C,c,k) ∧ "+
				"    (∀c':prod(num,num→prod(M,M)). ∀k':M. "+
				"        c' ∈ K ∧ "+
				"        k' ∈ C.morphisms ∧ "+
				"        C.source(k')=overlap_source(C,overlap_pull(C,t,r)) ∧ "+
				"        C.target(k')=overlap_source(C,c') ∧ "+
				"        overlap_pull(C,t,r)=overlap_pull(C,c',k') ⇒ "+
				"        c'=c ∧ k'=k)",
			By(pulled, base[1].At(w)))
		unique := b.Conjuncts(
			fact,
			"the chosen component",
			"the arrow",
			"its source",
			"its target",
			"its factorization",
			"the uniqueness")
		b.Show(
			"both factorizations use the same component and the same arrow, hence the lifts agree",
			By(firstComponent, secondComponent, legs, pulled, span, unique[5].At(t, r), unique[5].At(u, s)))
	}),
})}

// liftTupleRepresentative turns synchronized point lifts into the
// corresponding overlap tuple and a lift to its source.
var liftTupleRepresentative = liftTupleRepresentativeThm{family.Add(registry.ProofEntry{
	Name: "liftTupleRepresentative",
	Key:  "prop_f075cf41195b17bb",
	Build: family.Theorem(Statement{
		Binders: "∀C:category_ops(A,M). " +
			"∀J:(A→set(set(M))). " +
			"∀P:(A→set(Z)). " +
			"∀a:(M→Z→Z). " +
			"∀U:A. " +
			"∀S:set(M). " +
			"∀n:num. " +
			"∀y:(num→prod(M,Z)).",
		Hypotheses: []string{"site_point(C,J,P,a)", "S ⊆ C.morphisms", "∀f:M. f ∈ S ⇒ C.target(f) = U",
			"y ∈ lift_tuples(C,P,a,S,n)"},
		Conclusion: "∃t:prod(num,num→prod(M,M)). ∃z:Z. " +
			"    t ∈ overlap_tuples(C,S,n) ∧ z ∈ P(overlap_source(C,t)) ∧ component_lift_tuple(a,t,z) = y",
		Abbrev: Abbrev{
			{Name: "f", Text: "λj:num. fst(y(j))"},
			{Name: "x", Text: "λj:num. snd(y(j))"},
			{Name: "image", Text: "a(«f»(0),«x»(0))"},
		},
	}, func(
		b *Argument,
		C *Expr[CategoryOps[A, M]],
		J *Arrow2[A, Set[M], Bool],
		P *Arrow2[A, Z, Bool],
		a *Arrow2[M, Z, Z],
		U *Expr[A],
		S *Expr[Set[M]],
		n *Expr[Nat],
		y *Arrow[Nat, Prod[M, Z]],
		given Fact,
	) {
		hypotheses := b.Conjuncts(
			given,
			"the point",
			"all cover members are arrows",
			"their common target",
			"the lift tuple")
		point, allCoverMembers, commonTarget, liftTuple :=
			hypotheses[0], hypotheses[1], hypotheses[2], hypotheses[3]
		shape := b.Have(
			"read all entries of the lift tuple",
			"(∀j:num. j ≤ n ⇒ «f»(j) ∈ S ∧ «x»(j) ∈ P(C.source(«f»(j))) ∧ a(«f»(j),«x»(j)) = «image») ∧ "+
				"(∀j:num. n < j ⇒ y(j) = junk)",
			BySets(b.Simplified(liftTuple, Fwd(liftTuplesDef))))
		row := b.Conjuncts(
			shape,
			"the active lifts",
			"padding")
		f := b.TermAs[Fun[Nat, M]]("«f»")
		x := b.TermAs[Fun[Nat, Z]]("«x»")
		members := b.Unfolded(allCoverMembers, set_basic.SubsetDef)
		data := b.Have(
			"the active arrows and lifts make a compatible family",
			Statement{
				Binders: "∀j:num.",
				Hypotheses: []string{
					"j ≤ n",
				},
				Conclusion: "«f»(j) ∈ C.morphisms ∧ " +
					"C.target(«f»(j)) = U ∧ " +
					"«x»(j) ∈ P(C.source(«f»(j))) ∧ " +
					"a(«f»(j), «x»(j)) = «image»",
			},
			Derive(func(c *Argument) {
				j := c.FixAs[Nat]("j")
				fj := c.TermAs[M]("«f»(j)")
				c.Show(
					"all arrows have the common target and their lifts have one image",
					By(c.Assume(), row[0].At(j), members.At(fj), commonTarget.At(fj)))
			}))
		_, z, packed := b.Obtain2As[M, Z](
			"take a common refinement of the lift tuples",
			"∃k:M. ∃z:Z. "+
				"    k ∈ C.morphisms ∧ "+
				"    C.target(k) = U ∧ "+
				"    z ∈ P(C.source(k)) ∧ "+
				"    (∀j:num. "+
				"        j ≤ n ⇒ "+
				"        ∃g:M. "+
				"            g ∈ C.morphisms ∧ "+
				"            C.target(g) = C.source(«f»(j)) ∧ "+
				"            C.source(g) = C.source(k) ∧ "+
				"            C.compose(«f»(j),g) = k ∧ "+
				"            a(g,z) = «x»(j))",
			By(
				site_points.SitePointFiltering.Read(point),
				data,
				site_points.FilteringFiniteRefinement.At(C, P, a, U, f, x, n)))
		shared := b.Conjuncts(
			packed,
			"the common arrow",
			"the common target",
			"the common lift",
			"each member has a factor")
		witness := "λj:num. εg:M. g ∈ C.morphisms ∧ C.target(g) = C.source(«f»(j)) " +
			"∧ C.source(g) = C.source(k) ∧ C.compose(«f»(j),g) = k ∧ a(g,z) = «x»(j)"
		_, gDef := b.LetAs[Fun[Nat, M]]("g", witness)
		chosen := b.Have(
			"the chosen factors carry the common lift to each entry",
			Statement{
				Binders: "∀j:num.",
				Hypotheses: []string{
					"j ≤ n",
				},
				Conclusion: "g(j) ∈ C.morphisms ∧ " +
					"C.target(g(j)) = C.source(«f»(j)) ∧ " +
					"C.source(g(j)) = C.source(k) ∧ " +
					"C.compose(«f»(j), g(j)) = k ∧ " +
					"a(g(j), z) = «x»(j)",
			},
			Derive(func(c *Argument) {
				j := c.FixAs[Nat]("j")
				c.Show(
					"choice supplies a factor",
					Simp(Fwd(gDef)),
					By(HilbertDenoted, c.Assume(), shared[3].At(j)))
			}))
		t, tDef := b.LetAs[overlapTuple]("t", "(n,λj:num. COND(j ≤ n,(«f»(j),g(j)),junk))")
		proj := pairs.Snd.Inst(TypeBinder.BindA[Nat](), TypeBinder.BindB[Fun[Nat, Prod[M, M]]]())
		degree := b.Have(
			"the recorded tuple has degree n",
			"fst(t)=n",
			Simp(Fwd(tDef), Fwd(pairs.Fst)),
			Basic())
		read := b.Have(
			"the active entry is the member and its chosen factor",
			"∀j:num. j ≤ n ⇒ snd(t,j) = («f»(j),g(j))",
			Derive(func(c *Argument) {
				c.FixAs[Nat]("j")
				c.Show(
					"read the chosen factor in the tuple",
					Simp(Fwd(tDef), Fwd(proj), Fwd(c.Assume())),
					Basic())
			}))
		rows := b.Have(
			"the factors share the same source and composite",
			Statement{
				Binders: "∀j:num.",
				Hypotheses: []string{
					"j ≤ n",
				},
				Conclusion: "fst(snd(t, j)) ∈ S ∧ " +
					"snd(snd(t, j)) ∈ C.morphisms ∧ " +
					"C.target(snd(snd(t, j))) = C.source(fst(snd(t, j))) ∧ " +
					"C.source(snd(snd(t, j))) = C.source(snd(snd(t, 0))) ∧ " +
					"C.compose(fst(snd(t, j)), snd(snd(t, j))) = C.compose(fst(snd(t, 0)), snd(snd(t, 0)))",
			},
			Derive(func(c *Argument) {
				j := c.FixAs[Nat]("j")
				zero := c.Ctx().Nat(0)
				zeroIn := c.Have(
					"zero lies in the active range",
					"0 ≤ n",
					ByArith())
				c.Show(
					"compare each chosen factor with the first",
					By(
						c.Assume(),
						zeroIn,
						row[0].At(j),
						chosen.At(j),
						chosen.At(zero),
						read.At(j),
						read.At(zero),
						pairs.Fst,
						pairs.Snd))
			}))
		padding := b.Have(
			"the list is padded after n",
			"∀j:num. n < j ⇒ snd(t,j) = junk",
			Derive(func(c *Argument) {
				c.FixAs[Nat]("j")
				c.Show(
					"the defining guard selects junk",
					Simp(Fwd(tDef), Fwd(proj)),
					ByArith(c.Assume()))
			}))
		tuple := b.Have(
			"the common refinement is an overlap tuple",
			"t ∈ overlap_tuples(C,S,n)",
			BySets(degree, rows, padding, cech_complex.OverlapTuplesDef.At(C, S, n)))
		lift := b.Have(
			"the common point lift lies over the overlap source",
			"z ∈ P(overlap_source(C,t))",
			Derive(func(c *Argument) {
				zero := c.Ctx().Nat(0)
				inside := c.Have(
					"zero lies in the active range",
					"0 ≤ n",
					ByArith())
				c.Show(
					"the first factor has the common source",
					Simp(Fwd(cech_complex.OverlapSourceDef)),
					By(inside, shared[2], chosen.At(zero), read.At(zero), pairs.Snd))
			}))
		coords := b.Have(
			"the overlap tuple with its lift has precisely the prescribed coordinates",
			"component_lift_tuple(a,t,z) = y",
			Funext(),
			Derive(func(c *Argument) {
				j := c.FixAs[Nat]("j")
				c.Cases(c.Term("j ≤ n"))
				c.When(
					"an active lift",
					func(d *Argument, in Fact) {
						entry := d.Have(
							"the tuple entry is the member and its chosen factor",
							"snd(t,j) = («f»(j),g(j))",
							By(in, read.At(j)))
						push := d.Have(
							"the chosen factor pushes to the specified lift",
							"a(g(j),z) = «x»(j)",
							By(in, chosen.At(j)))
						d.Show(
							"the chosen factor pushes the common lift to this entry",
							Simp(
								Fwd(componentLiftTupleDef),
								Fwd(degree),
								Fwd(in),
								Fwd(entry),
								Fwd(pairs.Fst),
								Fwd(pairs.Snd),
								Fwd(push)),
							By(pairs.PairEta.At(y.Apply(j))))
					})
				c.Otherwise(
					"an inactive index",
					func(d *Argument, off Fact) {
						d.Show(
							"both coordinates are junk",
							Simp(Fwd(componentLiftTupleDef), Fwd(degree), Fwd(off)),
							ByArith(off, row[1].At(j)))
					})
			}))
		b.Take(t)
		b.Take(z)
		b.Show(
			"the chosen overlap and lift realize the lift tuple",
			By(tuple, lift, coords))
	}),
})}
