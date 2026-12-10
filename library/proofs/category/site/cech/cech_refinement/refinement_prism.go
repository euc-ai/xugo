// refinement_prism.go — the prism between two refinements ρ and τ of S by
// S'. Its i-th tuple over a tuple t of degree n has degree n + 1: the
// entries of t up to i refined by τ, then the entries of t from i on
// refined by ρ. Deleting an entry of a prism tuple gives t refined by ρ or
// τ at the two ends, agrees for adjacent prisms in the middle, and
// otherwise is a prism tuple of a face of t; reading cochains at the prism
// tuples, these are the cosimplicial homotopy identities, so the
// alternating sum of the faces is a homotopy between the two refinement
// maps.

package cech_refinement

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/chain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/cartesian/carrier"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/category/category"
	"github.com/euc-ai/xugo/library/proofs/category/site/cech/cech_complex"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// RefinementPrismTupleDef — the i-th prism tuple over a tuple t of degree n:
// degree n + 1, the entries 0 .. i of t refined by τ, then the entries i .. n
// of t refined by ρ.
var RefinementPrismTupleDef = refinementPrismTupleDefThm{family.Define(registry.DefEntry{
	Name: "RefinementPrismTupleDef",
	Key:  "prop_4d1f1b3977a4a667", Const: "refinement_prism_tuple",
	Type: "category_ops(A, M) → " +
		"(M → prod(M, M)) → " +
		"(M → prod(M, M)) → " +
		"num → " +
		"prod(num, num → prod(M, M)) → " +
		"prod(num, num → prod(M, M))",
	Equations: []string{
		"∀C:category_ops(A, M). ∀ρ τ:(M → prod(M, M)). ∀i:num. ∀t:prod(num, num → prod(M, M)). " +
			"    refinement_prism_tuple(C, ρ, τ, i, t) = " +
			"    (fst(t) + 1, " +
			"        tuple_cat(i + 1, " +
			"            snd(overlap_refine(C, τ, t)), " +
			"            tuple_drop(i, snd(overlap_refine(C, ρ, t)))))",
	},
	Deps: []registry.EntryLike{OverlapRefineDef},
	Reading: "The entries are carrier's concatenation at the cut i + 1 of the τ-refined entries of " +
		"t and the ρ-refined entries of t from i on, so entry i of t appears twice. A refined tuple is " +
		"junk past the degree of t, and so is the concatenation past n + 1: it needs no cut of its own.",
})}

// RefinementPrismTupleMembers — the members of the i-th prism tuple of t are the
// members of t read through τ up to i, and from there on the members of t
// read through ρ, one index back.
var RefinementPrismTupleMembers = refinementPrismTupleMembersThm{family.Add(registry.ProofEntry{
	Name: "RefinementPrismTupleMembers",
	Key:  "prop_84ffc5f57bd8d446",
	Build: family.Theorem(Statement{
		Binders: "∀C:category_ops(A, M). " +
			"∀ρ τ:(M → prod(M, M)). " +
			"∀i j:num. " +
			"∀t:prod(num, num → prod(M, M)).",
		Hypotheses: []string{
			"i ≤ fst(t)",
			"j ≤ fst(t) + 1",
		},
		Conclusion: "fst(snd(refinement_prism_tuple(C, ρ, τ, i, t), j)) = " +
			"COND(j ≤ i, fst(τ(fst(snd(t, j)))), fst(ρ(fst(snd(t, j - 1)))))",
	}, func(
		a *Argument,
		C *Expr[CategoryOps[A, M]],
		ρ, τ *Arrow[M, Prod[M, M]],
		i, j *Expr[Nat],
		t *Expr[overlapTuple],
		face, index Fact,
	) {
		cut := a.Have(
			"the cut at i + 1 keeps the entries up to i",
			"∀k:num. k < i + 1 ⇔ k ≤ i",
			ByArith())
		a.Do(Simp(
			Fwd(RefinementPrismTupleDef),
			Fwd(carrier.TupleCatDef),
			Fwd(carrier.TupleDropDef),
			Fwd(cut),
			Fwd(OverlapRefineDef),
			Fwd(pairs.Snd),
			Fwd(pairs.Fst)))
		a.Cases(a.Term("j ≤ i"))
		a.When(
			"an entry up to i, read through τ",
			func(b *Argument, low Fact) {
				b.Show(
					"the entry lies within the degree of t",
					By(
						low,
						pairs.Fst,
						b.Have(
							"j is within the degree of t",
							"j ≤ fst(t)",
							ByArith(face, low))))
			})
		a.Otherwise(
			"an entry past i, read through ρ one index back",
			func(b *Argument, high Fact) {
				back := b.Have(
					"past the cut the dropped block reads entry j - 1",
					"(j - (i + 1)) + i = j - 1",
					ByArith(high))
				b.Show(
					"the index before it lies within the degree of t",
					back.Rw(),
					By(
						high,
						pairs.Fst,
						b.Have(
							"j - 1 is within the degree of t",
							"j - 1 ≤ fst(t)",
							ByArith(index))))
			})
	}),
})}

// RefinementPrismEndFaces — deleting the first entry of the first prism tuple
// gives t refined by ρ, deleting the last entry of the last gives t refined
// by τ.
var RefinementPrismEndFaces = refinementPrismEndFacesThm{family.Add(registry.ProofEntry{
	Name: "RefinementPrismEndFaces",
	Key:  "prop_977f587c9df82fd1",
	Build: family.Theorem(Statement{
		Binders:    "∀C:category_ops(A, M). ∀ρ τ:(M → prod(M, M)). ∀n:num. ∀t:prod(num, num → prod(M, M)).",
		Hypotheses: []string{"fst(t) = n"},
		Conclusion: "overlap_delete(refinement_prism_tuple(C, ρ, τ, 0, t), 0) = " +
			"overlap_refine(C, ρ, t) ∧ " +
			"overlap_delete(refinement_prism_tuple(C, ρ, τ, n, t), n + 1) = overlap_refine(C, τ, t)",
	}, func(
		b *Argument,
		C *Expr[CategoryOps[A, M]],
		ρ, τ *Arrow[M, Prod[M, M]],
		n *Expr[Nat],
		t *Expr[overlapTuple],
		deg Fact,
	) {
		projection := pairs.Snd.Inst(TypeBinder.BindA[Nat](), TypeBinder.BindB[Fun[Nat, Prod[M, M]]]())
		check := func(c *Argument) {
			c.Do(Simp(
				Fwd(cech_complex.OverlapDeleteDef),
				Fwd(carrier.TupleTakeDef),
				Fwd(carrier.TupleDeleteDef),
				Fwd(RefinementPrismTupleDef),
				Fwd(carrier.TupleCatDef),
				Fwd(carrier.TupleDropDef),
				Fwd(OverlapRefineDef),
				Fwd(pairs.PairEq),
				Fwd(pairs.Fst),
				Fwd(projection),
				Fwd(deg)),
				SplitConj(
					Case(
						"the face has the original degree",
						ByArith()),
					Case(
						"the retained entries belong to the same refinement",
						Funext(),
						Derive(func(d *Argument) {
							d.FixAs[Nat]("j")
							d.Cases(d.Term("j ≤ n"))
							d.When(
								"an active entry",
								func(e *Argument, bound Fact) {
									e.Show(
										"read the entry of the endpoint refinement",
										ByArith(bound))
								})
							d.Otherwise(
								"a padded index",
								func(e *Argument, bound Fact) {
									e.Show(
										"the endpoint and the deleted prism are both padded",
										ByArith(bound))
								})
						})),
				))
		}
		b.Do(SplitConj(
			Case(
				"deleting the initial first entry gives the first refinement",
				Derive(func(c *Argument) { check(c) })),
			Case(
				"deleting the final last entry gives the second refinement",
				Derive(func(c *Argument) { check(c) })),
		))
	}),
})}

// RefinementPrismAdjacentFaces — the i-th and (i + 1)-th prism tuples agree
// once their entry i + 1 is deleted.
var RefinementPrismAdjacentFaces = refinementPrismAdjacentFacesThm{family.Add(registry.ProofEntry{
	Name: "RefinementPrismAdjacentFaces",
	Key:  "prop_9cc4b328919fdb84",
	Build: family.Theorem(Statement{
		Binders: "∀C:category_ops(A, M). " +
			"∀ρ τ:(M → prod(M, M)). " +
			"∀n i:num. " +
			"∀t:prod(num, num → prod(M, M)).",
		Hypotheses: []string{"fst(t) = n", "i < n"},
		Conclusion: "overlap_delete(refinement_prism_tuple(C, ρ, τ, i, t), i + 1) = " +
			"overlap_delete(refinement_prism_tuple(C, ρ, τ, i + 1, t), i + 1)",
	}, func(
		b *Argument,
		C *Expr[CategoryOps[A, M]],
		ρ, τ *Arrow[M, Prod[M, M]],
		n, i *Expr[Nat],
		t *Expr[overlapTuple],
		given Fact,
	) {
		hypotheses := b.Conjuncts(
			given,
			"the degree",
			"the prism index has a successor")
		degree, prismIndexHas := hypotheses[0], hypotheses[1]
		projection := pairs.Snd.Inst(TypeBinder.BindA[Nat](), TypeBinder.BindB[Fun[Nat, Prod[M, M]]]())
		b.Do(Simp(
			Fwd(cech_complex.OverlapDeleteDef),
			Fwd(carrier.TupleTakeDef),
			Fwd(carrier.TupleDeleteDef),
			Fwd(RefinementPrismTupleDef),
			Fwd(carrier.TupleCatDef),
			Fwd(carrier.TupleDropDef),
			Fwd(pairs.PairEq),
			Fwd(pairs.Fst),
			Fwd(projection),
			Fwd(degree)),
			SplitConj(
				Case(
					"the same degree remains",
					Basic()),
				Case(
					"the same parts of both refinements remain",
					Funext(),
					Derive(func(c *Argument) {
						c.FixAs[Nat]("j")
						c.Cases(c.Term("j ≤ n"))
						c.When(
							"an active coordinate",
							func(d *Argument, in Fact) {
								d.Cases(d.Term("j ≤ i"))
								d.When(
									"before the deleted entry",
									func(e *Argument, left Fact) {
										e.Show(
											"both tuples use the first part of the prism",
											ByArith(in, left, prismIndexHas))
									})
								d.Otherwise(
									"after the deleted entry",
									func(e *Argument, right Fact) {
										e.Show(
											"both tuples use the second part of the prism",
											ByArith(in, right, prismIndexHas))
									})
							})
						c.Otherwise(
							"past the degree",
							func(d *Argument, off Fact) {
								d.Show(
									"both tuples are padded",
									ByArith(off))
							})
					})),
			))
	}),
})}

// RefinementPrismOuterFaces — deleting entry j of the i-th prism tuple of a
// tuple of degree n + 1 is the (i − 1)-th prism tuple of the face j when
// j < i, and the i-th prism tuple of the face j − 1 when i + 1 < j.
var RefinementPrismOuterFaces = refinementPrismOuterFacesThm{family.Add(registry.ProofEntry{
	Name: "RefinementPrismOuterFaces",
	Key:  "prop_92d38ba28f3ddfc0",
	Build: family.Theorem(Statement{
		Binders: "∀C:category_ops(A, M). " +
			"∀ρ τ:(M → prod(M, M)). " +
			"∀n i j:num. " +
			"∀t:prod(num, num → prod(M, M)).",
		Hypotheses: []string{"fst(t) = n + 1", "i ≤ n + 1", "j ≤ (n + 1) + 1"},
		Conclusion: "(j < i ⇒ " +
			"    overlap_delete(refinement_prism_tuple(C, ρ, τ, i, t), j) = " +
			"    refinement_prism_tuple(C, ρ, τ, i - 1, overlap_delete(t, j))) ∧ " +
			"(i + 1 < j ⇒ " +
			"    overlap_delete(refinement_prism_tuple(C, ρ, τ, i, t), j) = " +
			"    refinement_prism_tuple(C, ρ, τ, i, overlap_delete(t, j - 1)))",
	}, func(
		b *Argument,
		C *Expr[CategoryOps[A, M]],
		ρ, τ *Arrow[M, Prod[M, M]],
		n, i, j *Expr[Nat],
		t *Expr[overlapTuple],
		given Fact,
	) {
		hypotheses := b.Conjuncts(
			given,
			"the degree",
			"the prism index",
			"the deleted index")
		degree, prismIndex, deletedIndex := hypotheses[0], hypotheses[1], hypotheses[2]
		projection := pairs.Snd.Inst(TypeBinder.BindA[Nat](), TypeBinder.BindB[Fun[Nat, Prod[M, M]]]())
		check := func(c *Argument, before bool) {
			order := c.Assume()
			c.Do(Simp(
				Fwd(cech_complex.OverlapDeleteDef),
				Fwd(carrier.TupleTakeDef),
				Fwd(carrier.TupleDeleteDef),
				Fwd(RefinementPrismTupleDef),
				Fwd(carrier.TupleCatDef),
				Fwd(carrier.TupleDropDef),
				Fwd(OverlapRefineDef),
				Fwd(pairs.PairEq),
				Fwd(pairs.Fst),
				Fwd(projection),
				Fwd(degree)),
				SplitConj(
					Case(
						"deleting once and inserting once restores the degree",
						ByArith()),
					Case(
						"the same entry survives at each index",
						Funext(),
						Derive(func(d *Argument) {
							d.FixAs[Nat]("q")
							d.Cases(d.Term("q ≤ n + 1"))
							d.When(
								"an active entry",
								func(e *Argument, in Fact) {
									if before {
										e.Cases(e.Term("q < i"))
									} else {
										e.Cases(e.Term("q ≤ i"))
									}
									e.When(
										"the retained entry belongs to the prefix",
										func(f *Argument, pref Fact) {
											f.Cases(f.Term("q < j"))
											f.When(
												"the entry precedes the deletion",
												func(g *Argument, l Fact) {
													g.Show(
														"the common prefix uses the original index",
														ByArith(in, pref, l, order, prismIndex, deletedIndex))
												})
											f.Otherwise(
												"the deleted index precedes this entry",
												func(g *Argument, r Fact) {
													g.Show(
														"the common prefix uses the next index",
														ByArith(in, pref, r, order, prismIndex, deletedIndex))
												})
										})
									e.Otherwise(
										"the retained entry belongs to the suffix",
										func(f *Argument, suff Fact) {
											nonzero := f.Have(
												"a suffix index is positive",
												"0 < q",
												ByArith(suff, order))
											f.Cases(f.Term("q < j"))
											f.When(
												"the entry precedes the deletion",
												func(g *Argument, l Fact) {
													g.Show(
														"the common suffix uses the predecessor index",
														ByArith(in, suff, nonzero, l, order, prismIndex, deletedIndex))
												})
											f.Otherwise(
												"the deleted index precedes this entry",
												func(g *Argument, r Fact) {
													g.Show(
														"the common suffix uses the original index",
														ByArith(in, suff, nonzero, r, order, prismIndex, deletedIndex))
												})
										})
								})
							d.Otherwise(
								"past the degree",
								func(e *Argument, out Fact) {
									e.Show(
										"both padded values are junk",
										ByArith(out))
								})
						})),
				))
		}
		b.Do(SplitConj(
			Case(
				"deleting before the duplicated member",
				Derive(func(c *Argument) { check(c, true) })),
			Case(
				"deleting after the duplicated member",
				Derive(func(c *Argument) { check(c, false) })),
		))
	}),
})}

// RefinementPrismOverlap — a prism tuple of a tuple of degree n of S' is a
// tuple of degree n + 1 of S over the same object.
var RefinementPrismOverlap = refinementPrismOverlapThm{family.Add(registry.ProofEntry{
	Name: "RefinementPrismOverlap",
	Key:  "prop_3c5df7bd906f585c",
	Build: family.Theorem(Statement{
		Binders: "∀C:category_ops(A, M). " +
			"∀S S':set(M). " +
			"∀ρ τ:(M → prod(M, M)). " +
			"∀n i:num. " +
			"∀t:prod(num, num → prod(M, M)).",
		Hypotheses: []string{
			"category(C)",
			"S ⊆ C.morphisms",
			"site_refinement(C, S, S', ρ)",
			"site_refinement(C, S, S', τ)",
			"t ∈ overlap_tuples(C, S', n)",
			"i ≤ n",
		},
		Conclusion: "«prism» ∈ overlap_tuples(C, S, n + 1) ∧ " +
			"overlap_source(C, «prism») = overlap_source(C, t)",
		Abbrev: Abbrev{
			{Name: "prism", Text: "refinement_prism_tuple(C, ρ, τ, i, t)"},
			{Name: "f", Text: "λj:num. fst(snd(«prism»,j))"},
			{Name: "g", Text: "λj:num. snd(snd(«prism»,j))"},
			{Name: "composite", Text: "C.compose(fst(snd(t,0)), snd(snd(t,0)))"},
		},
	}, func(
		b *Argument,
		C *Expr[CategoryOps[A, M]],
		S, SPrime *Expr[Set[M]],
		ρ, τ *Arrow[M, Prod[M, M]],
		n, i *Expr[Nat],
		t *Expr[overlapTuple],
		given Fact,
	) {
		hypotheses := b.Conjuncts(
			given,
			"the category",
			"the original arrows",
			"the first refinement",
			"the second refinement",
			"the overlap tuple",
			"the prism index")
		category, originalArrows, firstRefinement, secondRefinement, overlapTuple2, prismIndex :=
			hypotheses[0], hypotheses[1], hypotheses[2], hypotheses[3], hypotheses[4], hypotheses[5]
		deg := b.Have(
			"the old tuple has degree n",
			"fst(t) = n",
			BySets(overlapTuple2, cech_complex.OverlapTuplesDef.At(C, SPrime, n)))
		prismDegree := b.Have(
			"the prism has degree n plus one",
			"fst(«prism») = n + 1",
			Simp(Fwd(RefinementPrismTupleDef), Fwd(pairs.Fst), Fwd(deg)),
			Basic())
		next := b.TermAs[Nat]("n + 1")
		cut := b.Have(
			"the cut at i + 1 keeps the entries up to i",
			"∀k:num. k < i + 1 ⇔ k ≤ i",
			ByArith())
		data := b.Have(
			"every prism entry has the old source and composite",
			Statement{
				Binders: "∀j:num.",
				Hypotheses: []string{
					"j ≤ n + 1",
				},
				Conclusion: "«f»(j) ∈ S ∧ " +
					"«g»(j) ∈ C.morphisms ∧ " +
					"C.target(«g»(j)) = C.source(«f»(j)) ∧ " +
					"C.source(«g»(j)) = overlap_source(C, t) ∧ " +
					"C.compose(«f»(j), «g»(j)) = «composite»",
			},
			Derive(func(c *Argument) {
				j := c.FixAs[Nat]("j")
				in := c.Assume()
				c.Cases(c.Term("j ≤ i"))
				c.When(
					"the initial entries come from the second refinement",
					func(d *Argument, prefix Fact) {
						old := d.Have(
							"the prefix index is active in t",
							"j ≤ n",
							ByArith(prefix, prismIndex))
						d.Show(
							"read an entry of the second refinement",
							Simp(
								Fwd(RefinementPrismTupleDef),
								Fwd(carrier.TupleCatDef),
								Fwd(carrier.TupleDropDef),
								Fwd(pairs.Snd),
								Fwd(cut),
								Fwd(prefix)),
							By(
								category,
								originalArrows,
								secondRefinement,
								overlapTuple2,
								old,
								refinedOverlapEntry.At(C, S, SPrime, τ, n, j, t)))
					})
				c.Otherwise(
					"the final entries come from the first refinement",
					func(d *Argument, suffix Fact) {
						old := d.Have(
							"the predecessor index is active in t",
							"j - 1 ≤ n",
							ByArith(in))
						back := d.Have(
							"past the cut the dropped block reads entry j - 1",
							"(j - (i + 1)) + i = j - 1",
							ByArith(suffix))
						d.Show(
							"read an entry of the first refinement",
							Simp(
								Fwd(RefinementPrismTupleDef),
								Fwd(carrier.TupleCatDef),
								Fwd(carrier.TupleDropDef),
								Fwd(pairs.Snd),
								Fwd(cut),
								Fwd(suffix),
								Fwd(back)),
							By(
								category,
								originalArrows,
								firstRefinement,
								overlapTuple2,
								old,
								refinedOverlapEntry.At(C, S, SPrime, ρ, n, d.TermAs[Nat]("j - 1"), t)))
					})
			}))
		entries := b.Have(
			"the entries agree with the first prism entry",
			Statement{
				Binders: "∀j:num.",
				Hypotheses: []string{
					"j ≤ n + 1",
				},
				Conclusion: "«f»(j) ∈ S ∧ " +
					"«g»(j) ∈ C.morphisms ∧ " +
					"C.target(«g»(j)) = C.source(«f»(j)) ∧ " +
					"C.source(«g»(j)) = C.source(«g»(0)) ∧ " +
					"C.compose(«f»(j), «g»(j)) = C.compose(«f»(0), «g»(0))",
			},
			Derive(func(c *Argument) {
				j := c.FixAs[Nat]("j")
				zero := c.Have(
					"zero is a prism index",
					"0 ≤ n + 1",
					ByArith())
				c.Show(
					"both entries have the original source and composite",
					By(c.Assume(), zero, data.At(j), data.At(c.Ctx().Nat(0))))
			}))
		padding := b.Have(
			"the prism entries after n plus one are junk",
			"∀j:num. n + 1 < j ⇒ snd(«prism»,j) = junk",
			Derive(func(c *Argument) {
				c.FixAs[Nat]("j")
				c.Show(
					"past n + 1 both refined blocks are padded",
					Simp(
						Fwd(RefinementPrismTupleDef),
						Fwd(carrier.TupleCatDef),
						Fwd(carrier.TupleDropDef),
						Fwd(cut),
						Fwd(OverlapRefineDef),
						Fwd(pairs.Snd),
						Fwd(deg)),
					ByArith(c.Assume(), prismIndex))
			}))
		prism := b.Have(
			"the prism is an overlap tuple",
			"«prism» ∈ overlap_tuples(C, S, n + 1)",
			BySets(prismDegree, entries, padding, cech_complex.OverlapTuplesDef.At(C, S, next)))
		source := b.Have(
			"the zeroth leg still has the source of t",
			"overlap_source(C, «prism») = overlap_source(C,t)",
			Derive(func(c *Argument) {
				zero := c.Have(
					"zero is a prism index",
					"0 ≤ n + 1",
					ByArith())
				c.Show(
					"read the source of the zeroth leg",
					By(
						zero,
						data.At(c.Ctx().Nat(0)),
						cech_complex.OverlapSourceDef.At(C, c.TermAs[overlapTuple]("«prism»"))))
			}))
		b.Show(
			"all mixed entries define a tuple over the same object",
			By(prism, source))
	}),
})}

// RefinementPrismPull — taking a prism tuple commutes with pulling back.
var RefinementPrismPull = refinementPrismPullThm{family.Add(registry.ProofEntry{
	Name: "RefinementPrismPull",
	Key:  "prop_df0f7b65732b856e",
	Build: family.Theorem(Statement{
		Binders: "∀C:category_ops(A, M). " +
			"∀S S':set(M). " +
			"∀ρ τ:(M → prod(M, M)). " +
			"∀n i:num. " +
			"∀t:prod(num, num → prod(M, M)). " +
			"∀h:M.",
		Hypotheses: []string{"category(C)", "site_refinement(C, S, S', ρ)", "site_refinement(C, S, S', τ)",
			"t ∈ overlap_tuples(C, S', n)", "h ∈ C.morphisms", "C.target(h) = overlap_source(C,t)", "i ≤ n"},
		Conclusion: "refinement_prism_tuple(C, ρ, τ, i, overlap_pull(C,t,h)) = " +
			"overlap_pull(C, refinement_prism_tuple(C,ρ,τ,i,t), h)",
		Abbrev: Abbrev{
			{Name: "prism", Text: "refinement_prism_tuple(C, ρ, τ, i, t)"},
			{Name: "left", Text: "refinement_prism_tuple(C,ρ,τ,i,overlap_pull(C,t,h))"},
			{Name: "right", Text: "overlap_pull(C,«prism»,h)"},
		},
	}, func(
		b *Argument,
		C *Expr[CategoryOps[A, M]],
		S, SPrime *Expr[Set[M]],
		ρ, τ *Arrow[M, Prod[M, M]],
		n, i *Expr[Nat],
		t *Expr[overlapTuple],
		h *Expr[M],
		given Fact,
	) {
		a := b.Conjuncts(
			given,
			"the category",
			"the first refinement",
			"the second refinement",
			"the tuple",
			"the precomposing morphism",
			"its target is the common source",
			"the prism index")
		degree := b.Have(
			"the tuple degree is n",
			"fst(t) = n",
			BySets(a[3], cech_complex.OverlapTuplesDef.At(C, SPrime, n)))
		proj := pairs.Snd.Inst(TypeBinder.BindA[Nat](), TypeBinder.BindB[Fun[Nat, Prod[M, M]]]())
		commuteRho := b.Have(
			"the first refinement commutes with pulling the tuple",
			"overlap_refine(C,ρ,overlap_pull(C,t,h)) = overlap_pull(C,overlap_refine(C,ρ,t),h)",
			By(a[0], a[1], a[3], a[4], a[5], OverlapRefinePull.At(C, S, SPrime, ρ, n, t, h)))
		commuteTau := b.Have(
			"the second refinement commutes with pulling the tuple",
			"overlap_refine(C,τ,overlap_pull(C,t,h)) = overlap_pull(C,overlap_refine(C,τ,t),h)",
			By(a[0], a[2], a[3], a[4], a[5], OverlapRefinePull.At(C, S, SPrime, τ, n, t, h)))
		b.Do(
			Simp(
				Fwd(RefinementPrismTupleDef),
				Fwd(carrier.TupleCatDef),
				Fwd(carrier.TupleDropDef),
				Fwd(commuteRho),
				Fwd(commuteTau)),
			Simp(
				Fwd(cech_complex.OverlapPullDef),
				Fwd(OverlapRefineDef),
				Fwd(pairs.PairEq),
				Fwd(pairs.Fst),
				Fwd(proj),
				Fwd(degree)),
			SplitConj(
				Case(
					"both tuples have degree n plus one",
					Basic()),
				Case(
					"the legs are composed in the same way",
					Funext(),
					Derive(func(c *Argument) {
						c.FixAs[Nat]("j")
						c.Cases(c.Term("j ≤ n + 1"))
						c.When(
							"an active prism coordinate",
							func(d *Argument, in Fact) {
								d.Cases(d.Term("j ≤ i"))
								d.When(
									"the second refinement supplies the entry",
									func(e *Argument, prefix Fact) {
										e.Show(
											"precomposing the prefix leg gives the prefix of the pulled tuple",
											ByArith(in, prefix, a[6]))
									})
								d.Otherwise(
									"the first refinement supplies the entry",
									func(e *Argument, suffix Fact) {
										e.Show(
											"precomposing the suffix leg gives the suffix of the pulled tuple",
											ByArith(in, suffix, a[6]))
									})
							})
						c.Otherwise(
							"past the last prism coordinate",
							func(d *Argument, out Fact) {
								d.Show(
									"both tuples have junk here",
									ByArith(out))
							})
					})),
			))
	}),
})}

// refinedOverlapEntry records the source and composite of one entry.
var refinedOverlapEntry = refinedOverlapEntryThm{family.Add(registry.ProofEntry{
	Name: "refinedOverlapEntry",
	Key:  "prop_5f1fbfecc084e2b3",
	Build: family.Theorem(Statement{
		Binders: "∀C:category_ops(A, M). " +
			"∀S S':set(M). " +
			"∀ρ:(M → prod(M, M)). " +
			"∀n j:num. " +
			"∀t:prod(num, num → prod(M, M)).",
		Hypotheses: []string{
			"category(C)",
			"S ⊆ C.morphisms",
			"site_refinement(C, S, S', ρ)",
			"t ∈ overlap_tuples(C, S', n)",
			"j ≤ n",
		},
		Conclusion: "«member» ∈ S ∧ " +
			"«leg» ∈ C.morphisms ∧ " +
			"C.target(«leg») = C.source(«member») ∧ " +
			"C.source(«leg») = overlap_source(C, t) ∧ " +
			"C.compose(«member», «leg») = C.compose(fst(snd(t,0)), snd(snd(t,0)))",
		Abbrev: Abbrev{
			{Name: "member", Text: "fst(snd(overlap_refine(C, ρ, t),j))"},
			{Name: "leg", Text: "snd(snd(overlap_refine(C, ρ, t),j))"},
			{Name: "old member", Text: "fst(snd(t,j))"},
			{Name: "old leg", Text: "snd(snd(t,j))"},
			{Name: "chosen member", Text: "fst(ρ(«old member»))"},
			{Name: "factor", Text: "snd(ρ(«old member»))"},
		},
	}, func(
		b *Argument,
		C *Expr[CategoryOps[A, M]],
		S, SPrime *Expr[Set[M]],
		ρ *Arrow[M, Prod[M, M]],
		n, j *Expr[Nat],
		t *Expr[overlapTuple],
		given Fact,
	) {
		hypotheses := b.Conjuncts(
			given,
			"the category",
			"the original arrows",
			"the refinement",
			"the refining tuple",
			"the active index")
		category2, originalArrows, refinement, refiningTuple, activeIndex :=
			hypotheses[0], hypotheses[1], hypotheses[2], hypotheses[3], hypotheses[4]
		tuple := b.Conjuncts(
			b.Unfolded(refiningTuple, cech_complex.OverlapTuplesDef),
			"the degree",
			"the entries",
			"the padding")
		factors := b.Unfolded(refinement, site.SiteRefinementDef)
		subset := b.Unfolded(originalArrows, set_basic.SubsetDef)
		f, g, k := b.TermAs[M]("«chosen member»"), b.TermAs[M]("«old leg»"), b.TermAs[M]("«factor»")
		ref := b.Have(
			"the tuple entry has a factor through the original family",
			"«chosen member» ∈ S ∧ "+
				"«factor» ∈ C.morphisms ∧ "+
				"C.source(«factor») = C.source(«old member») ∧ "+
				"C.target(«factor») = C.source(«chosen member») ∧ "+
				"C.compose(«chosen member», «factor») = «old member»",
			By(activeIndex, tuple[1].At(j), factors.At(b.TermAs[M]("«old member»"))))
		read := b.Have(
			"the chosen member is paired with its factored leg",
			"snd(overlap_refine(C, ρ, t), j) = («chosen member», C.compose(«factor», «old leg»))",
			Simp(Fwd(OverlapRefineDef), Fwd(pairs.Snd), Fwd(tuple[0]), Fwd(activeIndex)),
			Basic())
		b.Show(
			"composition preserves the source and the composite into the cover target",
			Simp(Fwd(read), Fwd(pairs.Fst), Fwd(pairs.Snd), Fwd(cech_complex.OverlapSourceDef)),
			By(
				activeIndex,
				tuple[1].At(j),
				ref,
				subset.At(f),
				category.CompositeMorphism.Read(category2).AsFact().At(g, k),
				category.Assoc.Read(category2).AsFact().At(g, k, f)))
	}),
})}

// siteCechPrismDef — the i-th face of the prism between two refinements ρ
// and τ of S by S', as an operator from the cochains of degree n + 1 on S
// to those of degree n on S'.
var siteCechPrismDef = siteCechPrismDefThm{family.Define(registry.DefEntry{
	Name:  "siteCechPrismDef",
	Key:   "prop_cf2620737b69ad4e",
	Const: "site_cech_prism",
	Type: "category_ops(A, M) → " +
		"(A → module_ops(B, D)) → " +
		"set(M) → " +
		"(M → prod(M, M)) → " +
		"(M → prod(M, M)) → " +
		"num → " +
		"num → " +
		"(prod(num, num → prod(M, M)) → D) → " +
		"prod(num, num → prod(M, M)) → " +
		"D",
	Equations: []string{
		"∀C:category_ops(A, M). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀S':set(M). " +
			"∀ρ τ:(M → prod(M, M)). " +
			"∀n i:num. " +
			"∀α:(prod(num, num → prod(M, M)) → D). " +
			"∀t:prod(num, num → prod(M, M)). " +
			"    site_cech_prism(C, F, S', ρ, τ, n, i, α, t) = " +
			"    COND(t ∈ overlap_tuples(C, S', n), " +
			"        α(refinement_prism_tuple(C, ρ, τ, i, t)), " +
			"        F(overlap_source(C, t)).zero)",
	},
	Deps: []registry.EntryLike{RefinementPrismTupleDef},
	Reading: "At a tuple t of degree n of S' the i-th face reads a cochain at the prism tuple of " +
		"degree n + 1 whose entries 0 .. i are those of t refined by τ and whose entries i + 1 .. n + 1 " +
		"are those of t from i on refined by ρ. Its alternating sum over i ≤ n is the homotopy between " +
		"the refinement maps of ρ and τ (cechRefinementHomotopy): deleting the first entry of the first " +
		"face gives t refined by ρ, deleting the last of the last gives t refined by τ, the two middle " +
		"deletions of adjacent faces agree, and the other deletions are faces of the prism of a face of t.",
})}

// cechRefinementHomotopy — the refinement maps of any two refinements ρ
// and τ of S by S' are cochain homotopic, through the alternating sum of
// the faces of the prism: the faces satisfy the cosimplicial homotopy
// identities with the cofaces, deletion from a prism tuple being the prism
// of a deletion, so cochain_complex.CofaceCochainHomotopy applies.
var cechRefinementHomotopy = cechRefinementHomotopyThm{family.Add(registry.ProofEntry{
	Name: "cechRefinementHomotopy",
	Key:  "prop_1eed3d051a7048ab",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀S S':set(M). " +
			"∀ρ τ:(M → prod(M, M)).",
		Hypotheses: []string{
			"module_site_presheaf(R, C, F, res)",
			"S ⊆ C.morphisms",
			"S' ⊆ C.morphisms",
			"site_refinement(C, S, S', ρ)",
			"site_refinement(C, S, S', τ)",
		},
		Conclusion: "cochain_homotopy(R, " +
			"    «cechRefined», " +
			"    «cechRefining», " +
			"    λn:num. site_cech_refinement(C, F, S', ρ), " +
			"    λn:num. site_cech_refinement(C, F, S', τ), " +
			"    «prism homotopy»)",
		Abbrev: Abbrev{
			{Name: "prism homotopy", Text: "λm:num. λα:(prod(num, num → prod(M, M)) → D). " +
				"    module_sum(«cechRefining».add, " +
				"        «cechRefining».zero, " +
				"        {i:num | i < m}, " +
				"        λi:num. " +
				"            «cechRefining».smul(alternating_sign(R.one, R.neg, i), " +
				"                site_cech_prism(C, F, S', ρ, τ, m - 1, i, α)))"},
			{Name: "coface'", Text: "λn:num. " +
				"λi:num. " +
				"λα:(prod(num, num → prod(M, M)) → D). " +
				"λt:prod(num, num → prod(M, M)). " +
				"    COND(t ∈ overlap_tuples(C, S', n + 1), " +
				"        α(overlap_delete(t, i)), " +
				"        F(overlap_source(C, t)).zero)"},
		},
	}, func(
		a *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		S, SPrime *Expr[Set[M]],
		ρ, τ *Arrow[M, Prod[M, M]],
		presheaf, inMorphisms, inMorphismsPrime, refinesρ, refinesτ Fact,
	) {
		category := site.PresheafCategory.Read(site.ModulePresheafSets.Read(presheaf)).AsFact()
		terms := cech_complex.SiteCechComplexTerms.At(R, C, F, res, S)
		faces := a.Have(
			"every face of the prism is linear",
			Statement{
				Binders:    "∀n i:num.",
				Hypotheses: []string{"i ≤ n"},
				Conclusion: "module_homomorphism(R, " +
					"    complex_module(«cechRefined», n + 1), " +
					"    complex_module(«cechRefining», n), " +
					"    site_cech_prism(C, F, S', ρ, τ, n, i))",
			},
			Derive(func(b *Argument) {
				n, i := b.FixAs[Nat]("n"), b.FixAs[Nat]("i")
				index := b.Assume()
				next := b.TermAs[Nat]("n + 1")
				read := b.Have(
					"reading a cochain of degree n + 1 at the prism tuples is linear",
					"module_homomorphism(R, "+
						"    complex_module(«cechRefined», n + 1), "+
						"    complex_module(«cechRefining», n), "+
						"    λα:(prod(num, num → prod(M, M)) → D). λt:prod(num, num → prod(M, M)). "+
						"        COND(t ∈ overlap_tuples(C, S', n), "+
						"            α(refinement_prism_tuple(C, ρ, τ, i, t)), "+
						"            F(overlap_source(C, t)).zero))",
					By(
						presheaf,
						inMorphisms,
						inMorphismsPrime,
						b.Have(
							"a prism tuple lies in S over the same object, one degree up",
							Statement{
								Binders: "∀t:prod(num, num → prod(M, M)).",
								Hypotheses: []string{
									"t ∈ overlap_tuples(C, S', n)",
								},
								Conclusion: "refinement_prism_tuple(C, ρ, τ, i, t) ∈ overlap_tuples(C, S, n + 1) ∧ " +
									"overlap_source(C, refinement_prism_tuple(C, ρ, τ, i, t)) = overlap_source(C, t)",
							},
							Derive(func(c *Argument) {
								t := c.FixAs[overlapTuple]("t")
								c.Show(
									"the prism keeps the object",
									By(
										category,
										inMorphisms,
										refinesρ,
										refinesτ,
										index,
										c.Assume(),
										RefinementPrismOverlap.At(C, S, SPrime, ρ, τ, n, i, t)))
							})),
						b.Have(
							"the prism commutes with pulling a tuple back",
							Statement{
								Binders: "∀t:prod(num, num → prod(M, M)). ∀h:M.",
								Hypotheses: []string{
									"t ∈ overlap_tuples(C, S', n)",
									"h ∈ C.morphisms",
									"C.target(h) = overlap_source(C, t)",
								},
								Conclusion: "refinement_prism_tuple(C, ρ, τ, i, overlap_pull(C, t, h)) = " +
									"overlap_pull(C, refinement_prism_tuple(C, ρ, τ, i, t), h)",
							},
							Derive(func(c *Argument) {
								t, h := c.FixAs[overlapTuple]("t"), c.FixAs[M]("h")
								c.Show(
									"both refinements commute with pulling back",
									By(
										category,
										refinesρ,
										refinesτ,
										index,
										c.Assume(),
										RefinementPrismPull.At(C, S, SPrime, ρ, τ, n, i, t, h)))
							})),
						cechTupleMapLinear.At(R, C, F, res, S, SPrime, next, n,
							b.TermAs[Fun[overlapTuple, overlapTuple]](
								"λt:prod(num, num → prod(M, M)). refinement_prism_tuple(C, ρ, τ, i, t)"))))
				b.Show(
					"the face is that reading",
					By(
						read,
						b.Have(
							"the two maps agree",
							Statement{
								Binders: "∀α:(prod(num, num → prod(M, M)) → D).",
								Hypotheses: []string{
									"α ∈ complex_module(«cechRefined», n + 1).carrier",
								},
								Conclusion: "site_cech_prism(C, F, S', ρ, τ, n, i, α) = " +
									"λt:prod(num, num → prod(M, M)). " +
									"    COND(t ∈ overlap_tuples(C, S', n), " +
									"        α(refinement_prism_tuple(C, ρ, τ, i, t)), " +
									"        F(overlap_source(C, t)).zero)",
							},
							Derive(func(c *Argument) {
								c.FixAs[Fun[overlapTuple, D]]("α")
								c.Assume()
								c.Do(Funext())
								c.FixAs[overlapTuple]("t")
								c.Show(
									"the definition of the face",
									Simp(Fwd(siteCechPrismDef)),
									Basic())
							})),
						module_homomorphism.HomCongruence))
			}))
		// The homotopy identities, coordinate by coordinate: at a tuple of the
		// degree each operator reads, both sides read u at one tuple, and off
		// those tuples both are zero.
		firstEnd := a.Have(
			"deleting the first entry of the first face gives the refinement by ρ",
			Statement{
				Binders: "∀n:num. ∀u:(prod(num, num → prod(M, M)) → D).",
				Hypotheses: []string{
					"u ∈ «cechRefined».terms(n)",
				},
				Conclusion: "site_cech_prism(C, F, S', ρ, τ, n, 0, «coface»(n, 0, u)) = " +
					"site_cech_refinement(C, F, S', ρ, u)",
			},
			Derive(func(b *Argument) {
				n, u := b.FixAs[Nat]("n"), b.FixAs[Fun[overlapTuple, D]]("u")
				cochain := b.Have(
					"u is a cochain of degree n",
					"u ∈ site_cech_terms(C, F, res, S, n)",
					By(b.Assume(), terms))
				zero := b.TermAs[Nat]("0")
				b.Do(Funext())
				t := b.FixAs[overlapTuple]("t")
				b.Cases(b.Term("t ∈ overlap_tuples(C, S', n)"))
				b.When(
					"at a tuple of degree n both sides read u at t refined by ρ",
					func(c *Argument, tuple Fact) {
						c.Show(
							"the first face with its first entry deleted is t refined by ρ",
							Simp(Fwd(siteCechPrismDef)),
							By(
								tuple,
								cochain,
								GroupPremises(c.Have(
									"0 is a face of degree n",
									"0 ≤ n",
									ByArith()), category, inMorphisms, refinesρ, refinesτ, tuple,
									RefinementPrismOverlap.At(C, S, SPrime, ρ, τ, n, zero, t)),
								GroupPremises(c.Have(
									"t has degree n",
									"fst(t) = n",
									By(tuple, cech_complex.InOverlapTuples.At(C, SPrime, n, t))),
									RefinementPrismEndFaces.At(C, ρ, τ, n, t)),
								GroupPremises(category, inMorphisms, inMorphismsPrime, refinesρ, cochain,
									CechRefinementAtDegree.At(C, F, res, S, SPrime, ρ, n, u, t))))
					})
				b.Otherwise(
					"off the tuples of degree n both sides are zero",
					func(c *Argument, off Fact) {
						c.Show(
							"the face and the refinement vanish there",
							Simp(Fwd(siteCechPrismDef)),
							By(
								off,
								GroupPremises(category, inMorphisms, inMorphismsPrime, refinesρ, cochain,
									CechRefinementAtDegree.At(C, F, res, S, SPrime, ρ, n, u, t))))
					})
			}))
		lastEnd := a.Have(
			"deleting the last entry of the last face gives the refinement by τ",
			Statement{
				Binders: "∀n:num. ∀u:(prod(num, num → prod(M, M)) → D).",
				Hypotheses: []string{
					"u ∈ «cechRefined».terms(n)",
				},
				Conclusion: "site_cech_prism(C, F, S', ρ, τ, n, n, «coface»(n, n + 1, u)) = " +
					"site_cech_refinement(C, F, S', τ, u)",
			},
			Derive(func(b *Argument) {
				n, u := b.FixAs[Nat]("n"), b.FixAs[Fun[overlapTuple, D]]("u")
				cochain := b.Have(
					"u is a cochain of degree n",
					"u ∈ site_cech_terms(C, F, res, S, n)",
					By(b.Assume(), terms))
				b.Do(Funext())
				t := b.FixAs[overlapTuple]("t")
				b.Cases(b.Term("t ∈ overlap_tuples(C, S', n)"))
				b.When(
					"at a tuple of degree n both sides read u at t refined by τ",
					func(c *Argument, tuple Fact) {
						c.Show(
							"the last face with its last entry deleted is t refined by τ",
							Simp(Fwd(siteCechPrismDef)),
							By(
								tuple,
								cochain,
								GroupPremises(c.Have(
									"n is a face of degree n",
									"n ≤ n",
									ByArith()), category, inMorphisms, refinesρ, refinesτ, tuple,
									RefinementPrismOverlap.At(C, S, SPrime, ρ, τ, n, n, t)),
								GroupPremises(c.Have(
									"t has degree n",
									"fst(t) = n",
									By(tuple, cech_complex.InOverlapTuples.At(C, SPrime, n, t))),
									RefinementPrismEndFaces.At(C, ρ, τ, n, t)),
								GroupPremises(category, inMorphisms, inMorphismsPrime, refinesτ, cochain,
									CechRefinementAtDegree.At(C, F, res, S, SPrime, τ, n, u, t))))
					})
				b.Otherwise(
					"off the tuples of degree n both sides are zero",
					func(c *Argument, off Fact) {
						c.Show(
							"the face and the refinement vanish there",
							Simp(Fwd(siteCechPrismDef)),
							By(
								off,
								GroupPremises(category, inMorphisms, inMorphismsPrime, refinesτ, cochain,
									CechRefinementAtDegree.At(C, F, res, S, SPrime, τ, n, u, t))))
					})
			}))
		adjacent := a.Have(
			"adjacent faces agree on the entry between them",
			Statement{
				Binders: "∀n i:num. ∀u:(prod(num, num → prod(M, M)) → D).",
				Hypotheses: []string{
					"u ∈ «cechRefined».terms(n)",
					"i < n",
				},
				Conclusion: "site_cech_prism(C, F, S', ρ, τ, n, i, «coface»(n, i + 1, u)) = " +
					"site_cech_prism(C, F, S', ρ, τ, n, i + 1, «coface»(n, i + 1, u))",
			},
			Derive(func(b *Argument) {
				n, i := b.FixAs[Nat]("n"), b.FixAs[Nat]("i")
				b.FixAs[Fun[overlapTuple, D]]("u")
				given := b.Conjuncts(
					b.Assume(),
					"u is a cochain of degree n",
					"i is below n")
				bounds := b.Have(
					"both faces are faces of degree n",
					"i ≤ n ∧ i + 1 ≤ n",
					ByArith(given[1]))
				b.Do(Funext())
				t := b.FixAs[overlapTuple]("t")
				b.Cases(b.Term("t ∈ overlap_tuples(C, S', n)"))
				b.When(
					"at a tuple of degree n both read u at one tuple",
					func(c *Argument, tuple Fact) {
						c.Show(
							"the two prism tuples with the middle entry deleted agree",
							Simp(Fwd(siteCechPrismDef)),
							By(
								tuple,
								given[1],
								GroupPremises(bounds, category, inMorphisms, refinesρ, refinesτ, tuple,
									RefinementPrismOverlap.At(C, S, SPrime, ρ, τ, n, i, t)),
								GroupPremises(bounds, category, inMorphisms, refinesρ, refinesτ, tuple,
									RefinementPrismOverlap.At(C, S, SPrime, ρ, τ, n, c.TermAs[Nat]("i + 1"), t)),
								GroupPremises(c.Have(
									"t has degree n",
									"fst(t) = n",
									By(tuple, cech_complex.InOverlapTuples.At(C, SPrime, n, t))), given[1],
									RefinementPrismAdjacentFaces.At(C, ρ, τ, n, i, t))))
					})
				b.Otherwise(
					"off the tuples of degree n both are zero",
					func(c *Argument, off Fact) {
						c.Show(
							"both faces vanish there",
							Simp(Fwd(siteCechPrismDef)),
							By(off))
					})
			}))
		lower := a.Have(
			"deleting an entry before the doubled one is a coface of the previous face",
			Statement{
				Binders: "∀n i j:num. ∀u:(prod(num, num → prod(M, M)) → D).",
				Hypotheses: []string{
					"u ∈ «cechRefined».terms(n + 1)",
					"j < i",
					"i ≤ n + 1",
				},
				Conclusion: "site_cech_prism(C, F, S', ρ, τ, n + 1, i, «coface»(n + 1, j, u)) = " +
					"«coface'»(n, j, site_cech_prism(C, F, S', ρ, τ, n, i - 1, u))",
			},
			Derive(func(b *Argument) {
				n, i, j := b.FixAs[Nat]("n"), b.FixAs[Nat]("i"), b.FixAs[Nat]("j")
				b.FixAs[Fun[overlapTuple, D]]("u")
				given := b.Conjuncts(
					b.Assume(),
					"u is a cochain of degree n + 1",
					"j is below i",
					"i is a face of degree n + 1")
				next := b.TermAs[Nat]("n + 1")
				b.Do(Funext())
				t := b.FixAs[overlapTuple]("t")
				b.Cases(b.Term("t ∈ overlap_tuples(C, S', n + 1)"))
				b.When(
					"at a tuple of degree n + 1 both read u at the prism of the face",
					func(c *Argument, tuple Fact) {
						degree := c.Have(
							"t has degree n + 1",
							"fst(t) = n + 1",
							By(tuple, cech_complex.InOverlapTuples.At(C, SPrime, next, t)))
						c.Show(
							"deleting entry j of the i-th prism tuple is the (i − 1)-th prism tuple of the face",
							Simp(Fwd(siteCechPrismDef)),
							By(
								tuple,
								given[1],
								given[2],
								GroupPremises(given[2], category, inMorphisms, refinesρ, refinesτ, tuple,
									RefinementPrismOverlap.At(C, S, SPrime, ρ, τ, next, i, t)),
								cech_complex.OverlapFaceTuple.At(C, SPrime, n, j, t),
								GroupPremises(degree, c.Have(
									"the bounds of the deletion",
									"i ≤ n + 1 ∧ j ≤ n + 1 + 1",
									ByArith(given[1], given[2])),
									RefinementPrismOuterFaces.At(C, ρ, τ, n, i, j, t)),
							))
					})
				b.Otherwise(
					"off the tuples of degree n + 1 both are zero",
					func(c *Argument, off Fact) {
						c.Show(
							"both vanish there",
							Simp(Fwd(siteCechPrismDef)),
							By(off))
					})
			}))
		upper := a.Have(
			"deleting an entry after the doubled one is a coface of the same face",
			Statement{
				Binders: "∀n i j:num. ∀u:(prod(num, num → prod(M, M)) → D).",
				Hypotheses: []string{
					"u ∈ «cechRefined».terms(n + 1)",
					"i + 1 < j",
					"j ≤ n + 2",
				},
				Conclusion: "site_cech_prism(C, F, S', ρ, τ, n + 1, i, «coface»(n + 1, j, u)) = " +
					"«coface'»(n, j - 1, site_cech_prism(C, F, S', ρ, τ, n, i, u))",
			},
			Derive(func(b *Argument) {
				n, i, j := b.FixAs[Nat]("n"), b.FixAs[Nat]("i"), b.FixAs[Nat]("j")
				b.FixAs[Fun[overlapTuple, D]]("u")
				given := b.Conjuncts(
					b.Assume(),
					"u is a cochain of degree n + 1",
					"i + 1 is below j",
					"j is a coface of degree n + 1")
				next := b.TermAs[Nat]("n + 1")
				bounds := b.Have(
					"the bounds of the face and the deletion",
					"i ≤ n + 1 ∧ i ≤ n ∧ j ≤ n + 1 + 1",
					ByArith(given[1], given[2]))
				b.Do(Funext())
				t := b.FixAs[overlapTuple]("t")
				b.Cases(b.Term("t ∈ overlap_tuples(C, S', n + 1)"))
				b.When(
					"at a tuple of degree n + 1 both read u at the prism of the face",
					func(c *Argument, tuple Fact) {
						degree := c.Have(
							"t has degree n + 1",
							"fst(t) = n + 1",
							By(tuple, cech_complex.InOverlapTuples.At(C, SPrime, next, t)))
						c.Show(
							"deleting entry j of the i-th prism tuple is the i-th prism tuple of the face j − 1",
							Simp(Fwd(siteCechPrismDef)),
							By(
								tuple,
								given[1],
								bounds,
								GroupPremises(bounds, category, inMorphisms, refinesρ, refinesτ, tuple,
									RefinementPrismOverlap.At(C, S, SPrime, ρ, τ, next, i, t)),
								cech_complex.OverlapFaceTuple.At(C, SPrime, n, c.TermAs[Nat]("j - 1"), t),
								GroupPremises(degree, bounds, RefinementPrismOuterFaces.At(C, ρ, τ, n, i, j, t))))
					})
				b.Otherwise(
					"off the tuples of degree n + 1 both are zero",
					func(c *Argument, off Fact) {
						c.Show(
							"both vanish there",
							Simp(Fwd(siteCechPrismDef)),
							By(off))
					})
			}))
		a.Show(
			"the faces of the prism satisfy the cosimplicial homotopy identities",
			By(
				a.Have(
					"the cofaces on S are linear",
					Statement{
						Binders:    "∀n i:num.",
						Hypotheses: []string{"i ≤ n + 1"},
						Conclusion: "module_homomorphism(R, " +
							"    complex_module(«cechRefined», n), " +
							"    complex_module(«cechRefined», n + 1), " +
							"    «coface»(n, i))",
					},
					By(presheaf, inMorphisms, cech_complex.CechCofaceLinear)),
				a.Have(
					"the cofaces on S' are linear",
					Statement{
						Binders:    "∀n i:num.",
						Hypotheses: []string{"i ≤ n + 1"},
						Conclusion: "module_homomorphism(R, " +
							"    complex_module(«cechRefining», n), " +
							"    complex_module(«cechRefining», n + 1), " +
							"    «coface'»(n, i))",
					},
					By(presheaf, inMorphismsPrime, cech_complex.CechCofaceLinear)),
				faces,
				a.Have(
					"the end faces give the two refinements",
					Statement{
						Binders: "∀n:num. ∀u:(prod(num, num → prod(M, M)) → D).",
						Hypotheses: []string{
							"u ∈ «cechRefined».terms(n)",
						},
						Conclusion: "site_cech_prism(C, F, S', ρ, τ, n, 0, «coface»(n, 0, u)) = " +
							"site_cech_refinement(C, F, S', ρ, u) ∧ " +
							"site_cech_prism(C, F, S', ρ, τ, n, n, «coface»(n, n + 1, u)) = " +
							"site_cech_refinement(C, F, S', τ, u)",
					},
					By(firstEnd, lastEnd)),
				adjacent,
				lower,
				upper,
				a.Have(
					"the differential on S is the alternating sum of its cofaces",
					Statement{
						Binders:    "∀n:num. ∀u:(prod(num, num → prod(M, M)) → D).",
						Hypotheses: []string{"u ∈ «cechRefined».terms(n)"},
						Conclusion: "«cechRefined».d(n, u) = " +
							"module_sum(«cechRefined».add, " +
							"    «cechRefined».zero, " +
							"    0 .. n + 1, " +
							"    λi:num. «cechRefined».smul(alternating_sign(R.one, R.neg, i), «coface»(n, i, u)))",
					},
					By(presheaf, inMorphisms, cech_complex.CechDifferentialAlternating)),
				a.Have(
					"so is the differential on S'",
					Statement{
						Binders:    "∀n:num. ∀v:(prod(num, num → prod(M, M)) → D).",
						Hypotheses: []string{"v ∈ «cechRefining».terms(n)"},
						Conclusion: "«cechRefining».d(n, v) = " +
							"module_sum(«cechRefining».add, " +
							"    «cechRefining».zero, " +
							"    0 .. n + 1, " +
							"    λi:num. «cechRefining».smul(alternating_sign(R.one, R.neg, i), «coface'»(n, i, v)))",
					},
					By(presheaf, inMorphismsPrime, cech_complex.CechDifferentialAlternating)),
				cochain_complex.CofaceCochainHomotopy.At(R,
					a.TermAs[chain_complex.ComplexOps[B, Fun[overlapTuple, D]]]("«cechRefined»"),
					a.TermAs[chain_complex.ComplexOps[B, Fun[overlapTuple, D]]]("«cechRefining»"),
					a.TermAs[Fun3[Nat, Nat, Fun[overlapTuple, D], Fun[overlapTuple, D]]]("«coface»"),
					a.TermAs[Fun3[Nat, Nat, Fun[overlapTuple, D], Fun[overlapTuple, D]]]("«coface'»"),
					a.TermAs[Fun2[Nat, Fun[overlapTuple, D], Fun[overlapTuple, D]]](
						"λn:num. site_cech_refinement(C, F, S', ρ)"),
					a.TermAs[Fun2[Nat, Fun[overlapTuple, D], Fun[overlapTuple, D]]](
						"λn:num. site_cech_refinement(C, F, S', τ)"),
					a.TermAs[Fun3[Nat, Nat, Fun[overlapTuple, D], Fun[overlapTuple, D]]](
						"λn:num. λi:num. site_cech_prism(C, F, S', ρ, τ, n, i)"))))
	}),
})}
