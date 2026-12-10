// overlap_operations.go — the operations on the tuples of a family of
// arrows: deleting an entry and pulling a tuple back along an arrow keep a
// tuple, with the laws of a presheaf; the tuples of degree zero, one and two
// read as single members, edges and triangles.

package cech_complex

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/carrier"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/category/category"
	"github.com/euc-ai/xugo/library/proofs/datatypes/datatype_universe"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// OverlapFaceTuple — Each face of a positive-degree tuple is a tuple
// of one lower degree over the same source object.
var OverlapFaceTuple = overlapFaceTupleThm{family.Add(registry.ProofEntry{
	Name: "OverlapFaceTuple",
	Key:  "prop_2873b8ba9c688d91",
	Build: family.Theorem(Statement{
		Binders:    "∀C:category_ops(A, M). ∀S:set(M). ∀n i:num. ∀t:prod(num, num → prod(M, M)).",
		Hypotheses: []string{"t ∈ overlap_tuples(C, S, n + 1)"},
		Conclusion: "overlap_delete(t, i) ∈ overlap_tuples(C, S, n) ∧ " +
			"overlap_source(C, overlap_delete(t, i)) = overlap_source(C, t)",
		Abbrev: Abbrev{
			{Name: "skip", Text: "λj:num. COND(j < i, j, j + 1)"},
		},
	}, func(
		b *Argument,
		C *Expr[CategoryOps[A, M]],
		S *Expr[Set[M]],
		n, i *Expr[Nat],
		t *Expr[overlapTuple],
		member Fact,
	) {
		parts := b.Conjuncts(
			b.Unfolded(member, OverlapTuplesDef),
			"the original degree is n + 1",
			"entries of the original tuple",
			"entries beyond the original degree are junk")
		projection := pairs.Snd.Inst(TypeBinder.BindA[Nat](), TypeBinder.BindB[Fun[Nat, Prod[M, M]]]())
		degree := b.Have(
			"the face has degree n",
			"fst(overlap_delete(t, i)) = n",
			Simp(Fwd(OverlapDeleteDef), Fwd(pairs.Fst)),
			ByArith(parts[0]))
		reads := b.Have(
			"the face reads the remaining entries",
			"∀j:num. j ≤ n ⇒ snd(overlap_delete(t, i), j) = snd(t, «skip»(j))",
			Derive(func(c *Argument) {
				c.FixAs[Nat]("j")
				c.Show(
					"a retained index lies within the face",
					Simp(
						Fwd(OverlapDeleteDef),
						Fwd(carrier.TupleTakeDef),
						Fwd(carrier.TupleDeleteDef),
						Fwd(projection)),
					ByArith(parts[0], c.Assume()))
			}))
		fits := b.Have(
			"the shifted index is within the old degree",
			"∀j:num. j ≤ n ⇒ «skip»(j) ≤ n + 1",
			Derive(func(c *Argument) {
				c.FixAs[Nat]("j")
				c.Show(
					"skipping one entry shifts the index by at most one",
					ByArith(c.Assume()))
			}))
		remaining := b.Have(
			"the retained entries are compatible over the first retained entry",
			Statement{
				Binders: "∀j:num.",
				Hypotheses: []string{
					"j ≤ n",
				},
				Conclusion: "fst(snd(overlap_delete(t, i), j)) ∈ S ∧ " +
					"snd(snd(overlap_delete(t, i), j)) ∈ C.morphisms ∧ " +
					"C.target(snd(snd(overlap_delete(t, i), j))) = C.source(fst(snd(overlap_delete(t, i), j))) ∧ " +
					"C.source(snd(snd(overlap_delete(t, i), j))) = C.source(snd(snd(overlap_delete(t, i), 0))) ∧ " +
					"C.compose(fst(snd(overlap_delete(t, i), j)), snd(snd(overlap_delete(t, i), j))) = " +
					"C.compose(fst(snd(overlap_delete(t, i), 0)), snd(snd(overlap_delete(t, i), 0)))",
			},
			Derive(func(c *Argument) {
				j := c.FixAs[Nat]("j")
				inside := c.Assume()
				zero := c.Ctx().Nat(0)
				zeroInside := c.Have(
					"zero is a retained index",
					"0 ≤ n",
					ByArith())
				jOld := c.TermAs[Nat]("«skip»(j)")
				firstOld := c.TermAs[Nat]("«skip»(0)")
				c.Show(
					"old entries agree with the old first entry and hence with each other",
					By(
						inside,
						zeroInside,
						reads.At(j),
						reads.At(zero),
						fits.At(j),
						fits.At(zero),
						parts[1].At(jOld),
						parts[1].At(firstOld)))
			}))
		tail := b.Have(
			"indices past the face degree are junk",
			"∀j:num. n < j ⇒ snd(overlap_delete(t, i), j) = junk",
			Derive(func(c *Argument) {
				c.FixAs[Nat]("j")
				c.Show(
					"deletion truncates the tail",
					Simp(
						Fwd(OverlapDeleteDef),
						Fwd(carrier.TupleTakeDef),
						Fwd(carrier.TupleDeleteDef),
						Fwd(projection)),
					ByArith(parts[0], c.Assume()))
			}))
		face := b.Have(
			"the remaining entries form a tuple",
			"overlap_delete(t, i) ∈ overlap_tuples(C, S, n)",
			By(
				degree,
				remaining,
				tail,
				InOverlapTuples.At(C, S, n, b.TermAs[overlapTuple]("overlap_delete(t, i)"))))
		same := b.Have(
			"the source of the first retained leg equals the old source",
			"overlap_source(C, overlap_delete(t, i)) = overlap_source(C, t)",
			Derive(func(c *Argument) {
				zero := c.Ctx().Nat(0)
				firstOld := c.TermAs[Nat]("«skip»(0)")
				zeroInside := c.Have(
					"zero is an index of the face",
					"0 ≤ n",
					ByArith())
				c.Show(
					"all original legs have the first leg's source",
					Simp(Fwd(OverlapSourceDef)),
					By(zeroInside, reads.At(zero), fits.At(zero), parts[1].At(firstOld)))
			}))
		b.Show(
			"the face is a tuple over the original object",
			By(face, same))
	}),
})}

// OverlapPullTuple — Precomposing the legs of a tuple by a morphism
// gives a tuple over that morphism's source.
var OverlapPullTuple = overlapPullTupleThm{family.Add(registry.ProofEntry{
	Name: "OverlapPullTuple",
	Key:  "prop_9d5d47dd461f353b",
	Build: family.Theorem(Statement{
		Binders: "∀C:category_ops(A, M). ∀S:set(M). ∀n:num. ∀t:prod(num, num → prod(M, M)). ∀h:M.",
		Hypotheses: []string{
			"category(C)",
			"S ⊆ C.morphisms",
			"t ∈ overlap_tuples(C, S, n)",
			"h ∈ C.morphisms",
			"C.target(h) = overlap_source(C, t)",
		},
		Conclusion: "overlap_pull(C, t, h) ∈ overlap_tuples(C, S, n) ∧ " +
			"overlap_source(C, overlap_pull(C, t, h)) = C.source(h)",
		Abbrev: Abbrev{
			{Name: "left", Text: "λj:num. fst(snd(t, j))"},
			{Name: "right", Text: "λj:num. snd(snd(t, j))"},
		},
	}, func(
		b *Argument,
		C *Expr[CategoryOps[A, M]],
		S *Expr[Set[M]],
		n *Expr[Nat],
		t *Expr[overlapTuple],
		h *Expr[M],
		given Fact,
	) {
		assumptions := b.Conjuncts(
			given,
			"the category",
			"the family consists of morphisms",
			"the tuple",
			"the pulling arrow",
			"its target is the tuple source")
		parts := b.Conjuncts(
			b.Unfolded(assumptions[2], OverlapTuplesDef),
			"the original degree is n",
			"entries of the original tuple",
			"entries beyond the original degree are junk")
		projection := pairs.Snd.Inst(TypeBinder.BindA[Nat](), TypeBinder.BindB[Fun[Nat, Prod[M, M]]]())
		subset := b.Unfolded(assumptions[1], set_basic.SubsetDef)
		comp := category.CompositeMorphism.Read(assumptions[0]).AsFact()
		assoc := category.Assoc.Read(assumptions[0]).AsFact()
		degree := b.Have(
			"precomposition preserves the degree",
			"fst(overlap_pull(C, t, h)) = n",
			Simp(Fwd(OverlapPullDef), Fwd(pairs.Fst)),
			By(parts[0]))
		shared := b.Have(
			"the pulling arrow ends where the first leg starts",
			"C.target(h) = C.source(«right»(0))",
			By(Normalized, assumptions[4], OverlapSourceDef.At(C, t)))
		reads := b.Have(
			"the pulled entries are the original members and their precomposed legs",
			"∀j:num. j ≤ n ⇒ snd(overlap_pull(C, t, h), j) = («left»(j), C.compose(«right»(j), h))",
			Derive(func(c *Argument) {
				c.FixAs[Nat]("j")
				c.Show(
					"precompose the second part of a valid entry",
					Simp(Fwd(OverlapPullDef), Fwd(projection)),
					ByArith(parts[0], c.Assume()))
			}))
		legLaws := b.Have(
			"each pulled leg is composable with the original member and starts at the source of h",
			Statement{
				Binders: "∀j:num.",
				Hypotheses: []string{
					"j ≤ n",
				},
				Conclusion: "«left»(j) ∈ S ∧ " +
					"C.compose(«right»(j), h) ∈ C.morphisms ∧ " +
					"C.target(C.compose(«right»(j), h)) = C.source(«left»(j)) ∧ " +
					"C.source(C.compose(«right»(j), h)) = C.source(h) ∧ " +
					"C.compose(«left»(j), C.compose(«right»(j), h)) = C.compose(C.compose(«left»(0), «right»(0)), h)",
			},
			Derive(func(c *Argument) {
				j := c.FixAs[Nat]("j")
				inside := c.Assume()
				f, g := c.TermAs[M]("«left»(j)"), c.TermAs[M]("«right»(j)")
				c.Show(
					"compose each leg and apply associativity to its composite with the family member",
					By(given, inside, shared, parts[1].At(j), subset.At(f), comp.At(h, g), assoc.At(h, g, f)))
			}))
		entries := b.Have(
			"the entries after pulling agree at a common source",
			Statement{
				Binders: "∀j:num.",
				Hypotheses: []string{
					"j ≤ n",
				},
				Conclusion: "fst(snd(overlap_pull(C, t, h), j)) ∈ S ∧ " +
					"snd(snd(overlap_pull(C, t, h), j)) ∈ C.morphisms ∧ " +
					"C.target(snd(snd(overlap_pull(C, t, h), j))) = C.source(fst(snd(overlap_pull(C, t, h), j))) ∧ " +
					"C.source(snd(snd(overlap_pull(C, t, h), j))) = C.source(snd(snd(overlap_pull(C, t, h), 0))) ∧ " +
					"C.compose(fst(snd(overlap_pull(C, t, h), j)), snd(snd(overlap_pull(C, t, h), j))) = " +
					"C.compose(fst(snd(overlap_pull(C, t, h), 0)), snd(snd(overlap_pull(C, t, h), 0)))",
			},
			Derive(func(c *Argument) {
				j := c.FixAs[Nat]("j")
				inside := c.Assume()
				zero := c.Ctx().Nat(0)
				zeroInside := c.Have(
					"zero is a valid index",
					"0 ≤ n",
					ByArith())
				c.Show(
					"the pulled entries have the common source and common composite",
					By(
						inside,
						zeroInside,
						reads.At(j),
						reads.At(zero),
						legLaws.At(j),
						legLaws.At(zero),
						pairs.Fst,
						pairs.Snd))
			}))
		tail := b.Have(
			"precomposition leaves the tail junk",
			"∀j:num. n < j ⇒ snd(overlap_pull(C, t, h), j) = junk",
			Derive(func(c *Argument) {
				c.FixAs[Nat]("j")
				c.Show(
					"an invalid index contributes junk",
					Simp(Fwd(OverlapPullDef), Fwd(projection)),
					ByArith(parts[0], c.Assume()))
			}))
		pull := b.Have(
			"the pulled entries and tail form a tuple",
			"overlap_pull(C, t, h) ∈ overlap_tuples(C, S, n)",
			By(
				degree,
				entries,
				tail,
				InOverlapTuples.At(C, S, n, b.TermAs[overlapTuple]("overlap_pull(C, t, h)"))))
		zero := b.Ctx().Nat(0)
		zeroInside := b.Have(
			"zero is a valid index",
			"0 ≤ n",
			ByArith())
		b.Show(
			"the new tuple has the required source",
			By(pull, zeroInside, reads.At(zero), legLaws.At(zero), OverlapSourceDef, pairs.Snd))
	}),
})}

// OverlapPullIdentity — Pulling a tuple along the identity of its
// source preserves every entry.
var OverlapPullIdentity = overlapPullIdentityThm{family.Add(registry.ProofEntry{
	Name: "OverlapPullIdentity",
	Key:  "prop_f27f9b118c12c8a0",
	Build: family.Theorem(Statement{
		Binders:    "∀C:category_ops(A, M). ∀S:set(M). ∀n:num. ∀t:prod(num, num → prod(M, M)).",
		Hypotheses: []string{"category(C)", "t ∈ overlap_tuples(C, S, n)"},
		Conclusion: "overlap_pull(C, t, C.identity(overlap_source(C, t))) = t",
	}, func(
		b *Argument,
		C *Expr[CategoryOps[A, M]],
		S *Expr[Set[M]],
		n *Expr[Nat],
		t *Expr[overlapTuple],
		given Fact,
	) {
		assumptions := b.Conjuncts(
			given,
			"the category",
			"the tuple")
		parts := b.Conjuncts(
			b.Unfolded(assumptions[1], OverlapTuplesDef),
			"the degree",
			"the entries",
			"the tail")
		projection := pairs.Snd.Inst(TypeBinder.BindA[Nat](), TypeBinder.BindB[Fun[Nat, Prod[M, M]]]())
		entryEq := b.Have(
			"the second coordinate of the pulled tuple is the original sequence",
			"snd(overlap_pull(C, t, C.identity(overlap_source(C, t)))) = snd(t)",
			Simp(Fwd(OverlapPullDef), Fwd(projection)),
			Funext(),
			Derive(func(c *Argument) {
				j := c.FixAs[Nat]("j")
				c.Cases(c.Term("j ≤ n"))
				c.When(
					"an entry in degree n",
					func(d *Argument, bound Fact) {
						leg := d.TermAs[M]("snd(snd(t, j))")
						d.Show(
							"the identity of the common source fixes the leg",
							ByArith(
								bound,
								parts[0],
								parts[1].At(j),
								OverlapSourceDef.At(C, t),
								category.RightUnit.Read(assumptions[0]).AsFact().At(leg),
								pairs.PairEta))
					})
				c.Otherwise(
					"a tail entry",
					func(d *Argument, tail Fact) {
						d.Show(
							"both entries are junk",
							ByArith(tail, parts[0], parts[2].At(j)))
					})
			}))
		first := b.Have(
			"the pulled tuple retains the degree",
			"fst(overlap_pull(C, t, C.identity(overlap_source(C, t)))) = fst(t)",
			Simp(Fwd(OverlapPullDef), Fwd(pairs.Fst)),
			Refl())
		b.Show(
			"the two tuples agree as pairs",
			By(
				first,
				entryEq,
				pairs.PairEta.At(t),
				pairs.PairEta.At(b.TermAs[overlapTuple]("overlap_pull(C, t, C.identity(overlap_source(C, t)))"))))
	}),
})}

// OverlapPullCompose — Pulling twice is pulling along the composite.
var OverlapPullCompose = overlapPullComposeThm{family.Add(registry.ProofEntry{
	Name: "OverlapPullCompose",
	Key:  "prop_ae08773e0ef086bc",
	Build: family.Theorem(Statement{
		Binders: "∀C:category_ops(A, M). ∀S:set(M). ∀n:num. ∀t:prod(num, num → prod(M, M)). ∀f g:M.",
		Hypotheses: []string{"category(C)", "t ∈ overlap_tuples(C, S, n)", "f ∈ C.morphisms",
			"g ∈ C.morphisms", "C.target(g) = C.source(f)", "C.target(f) = overlap_source(C, t)"},
		Conclusion: "overlap_pull(C, overlap_pull(C, t, f), g) = overlap_pull(C, t, C.compose(f, g))",
	}, func(
		b *Argument,
		C *Expr[CategoryOps[A, M]],
		S *Expr[Set[M]],
		n *Expr[Nat],
		t *Expr[overlapTuple],
		f, g *Expr[M],
		given Fact,
	) {
		assumptions := b.Conjuncts(
			given,
			"the category",
			"the tuple",
			"f is a morphism",
			"g is a morphism",
			"g leads to f",
			"f leads to t")
		parts := b.Conjuncts(
			b.Unfolded(assumptions[1], OverlapTuplesDef),
			"the degree",
			"the entries",
			"the tail")
		projection := pairs.Snd.Inst(TypeBinder.BindA[Nat](), TypeBinder.BindB[Fun[Nat, Prod[M, M]]]())
		b.Do(Simp(
			Fwd(OverlapPullDef),
			Fwd(pairs.PairEq),
			Fwd(pairs.Fst),
			Fwd(projection)), Funext(), SplitConj(
			Case(
				"the degree is unchanged",
				Refl()),
			Case(
				"each coordinate agrees",
				Derive(func(c *Argument) {
					j := c.FixAs[Nat]("j")
					c.Cases(c.Term("j ≤ n"))
					c.When(
						"an entry in degree n",
						func(d *Argument, bound Fact) {
							leg := d.TermAs[M]("snd(snd(t, j))")
							d.Show(
								"the two precompositions associate",
								ByArith(
									given,
									bound,
									parts[0],
									parts[1].At(j),
									OverlapSourceDef.At(C, t),
									category.Assoc.Read(assumptions[0]).AsFact().At(g, f, leg),
									pairs.Fst,
									pairs.Snd))
						})
					c.Otherwise(
						"a tail entry",
						func(d *Argument, tail Fact) {
							d.Show(
								"both entries are junk",
								ByArith(tail, parts[0]))
						})
				}))))
	}),
})}

// InOverlapTuples — a pair is a tuple of degree p over the family S exactly
// when its first coordinate is p, its entries up to p pair a member of S with
// a morphism into that member's source, all from one object and with one
// composite, and its entries past p are junk.
var InOverlapTuples = inOverlapTuplesThm{family.Add(registry.ProofEntry{
	Name: "InOverlapTuples",
	Key:  "prop_cecd2e2278d2287",
	Build: family.Theorem(Statement{
		Binders: "∀C:category_ops(A, M). ∀S:set(M). ∀p:num. ∀t:prod(num, num → prod(M, M)).",
		Conclusion: "t ∈ overlap_tuples(C, S, p) ⇔ " +
			"fst(t) = p ∧ " +
			"(∀j:num. " +
			"    j ≤ p ⇒ " +
			"    fst(snd(t, j)) ∈ S ∧ " +
			"    snd(snd(t, j)) ∈ C.morphisms ∧ " +
			"    C.target(snd(snd(t, j))) = C.source(fst(snd(t, j))) ∧ " +
			"    C.source(snd(snd(t, j))) = C.source(snd(snd(t, 0))) ∧ " +
			"    C.compose(fst(snd(t, j)), snd(snd(t, j))) = C.compose(fst(snd(t, 0)), snd(snd(t, 0)))) ∧ " +
			"(∀j:num. p < j ⇒ snd(t, j) = junk)",
	}, func(
		b *Argument,
		C *Expr[CategoryOps[A, M]],
		S *Expr[Set[M]],
		p *Expr[Nat],
		t *Expr[overlapTuple],
	) {
		b.Iff()
		b.Forward(
			"a tuple meets the conditions that define the set of tuples",
			func(c *Argument, member Fact) {
				c.Show(
					"read the conditions off the definition",
					BySets(member, OverlapTuplesDef.At(C, S, p)))
			})
		b.Backward(
			"a pair meeting the conditions is a tuple",
			func(c *Argument, conditions Fact) {
				c.Show(
					"the conditions are those of the definition",
					Simp(Fwd(OverlapTuplesDef)),
					BySets(conditions))
			})
	}),
})}

// OverlapPullIff — a tuple is the pullback of another of the same degree
// along k exactly when the two have the same members and each leg of the
// first is the matching leg of the second composed with k.
var OverlapPullIff = overlapPullIffThm{family.Add(registry.ProofEntry{
	Name: "OverlapPullIff",
	Key:  "prop_4d14a8651cb5efe7",
	Build: family.Theorem(Statement{
		Binders:    "∀C:category_ops(A, M). ∀S:set(M). ∀n:num. ∀t c:prod(num, num → prod(M, M)). ∀k:M.",
		Hypotheses: []string{"t ∈ overlap_tuples(C, S, n)", "c ∈ overlap_tuples(C, S, n)"},
		Conclusion: "t = overlap_pull(C, c, k) ⇔ " +
			"(∀j:num. j ≤ n ⇒ fst(snd(t, j)) = fst(snd(c, j)) ∧ snd(snd(t, j)) = C.compose(snd(snd(c, j)), k))",
	}, func(
		b *Argument,
		C *Expr[CategoryOps[A, M]],
		S *Expr[Set[M]],
		n *Expr[Nat],
		t, c *Expr[overlapTuple],
		k *Expr[M],
		tTuple, cTuple Fact,
	) {
		tDegree := b.Have(
			"t has degree n",
			"fst(t) = n",
			By(tTuple, InOverlapTuples.At(C, S, n, t)))
		tTail := b.Have(
			"t is junk past n",
			"∀j:num. n < j ⇒ snd(t, j) = junk",
			By(tTuple, InOverlapTuples.At(C, S, n, t)))
		cDegree := b.Have(
			"c has degree n",
			"fst(c) = n",
			By(cTuple, InOverlapTuples.At(C, S, n, c)))
		b.Iff()
		b.Forward(
			"a pulled tuple has the same members and precomposed legs",
			func(d *Argument, pull Fact) {
				d.FixAs[Nat]("j")
				bound := d.Assume()
				d.Show(
					"evaluate the pullback at an index up to n",
					pull.Rw(),
					Simp(Fwd(OverlapPullDef), Fwd(pairs.Snd), Fwd(pairs.Fst)),
					cDegree.Rw(),
					CondRewrite(),
					Simp(Fwd(pairs.Snd), Fwd(pairs.Fst)),
					By(bound))
			})
		b.Backward(
			"the degree and the entries up to n identify the pulled tuple",
			func(d *Argument, entries Fact) {
				degree := d.Have(
					"the degree is unchanged",
					"fst(t) = fst(overlap_pull(C, c, k))",
					Simp(Fwd(OverlapPullDef), Fwd(pairs.Fst)),
					By(Normalized, tDegree, cDegree))
				coordinates := d.Have(
					"the entry sequences agree",
					"snd(t) = snd(overlap_pull(C, c, k))",
					Simp(Fwd(OverlapPullDef), Fwd(pairs.Snd)),
					Funext(),
					Derive(func(e *Argument) {
						j := e.FixAs[Nat]("j")
						e.Cases(e.Term("j ≤ n"))
						e.When(
							"an entry up to n has the same member and the composed leg",
							func(f *Argument, bound Fact) {
								f.Show(
									"the pair agrees coordinatewise",
									cDegree.Rw(),
									CondRewrite(),
									By(Normalized, bound, entries.At(j), pairs.PairEta.At(f.TermAs[Prod[M, M]]("snd(t, j)"))))
							})
						e.Otherwise(
							"an entry past n is junk on both sides",
							func(f *Argument, bound Fact) {
								f.Show(
									"use the junk convention past the degree",
									cDegree.Rw(),
									CondRewrite(),
									By(bound, tTail.At(j), nat_order.NotLessEq))
							})
					}))
				d.Show(
					"both tuples have the same two coordinates",
					By(
						Normalized,
						degree,
						coordinates,
						pairs.PairEta.At(t),
						pairs.PairEta.At(d.TermAs[overlapTuple]("overlap_pull(C, c, k)"))))
			})
	}),
})}

// ZeroOverlapTuple — One family member with an arrow into its source
// gives a tuple of degree zero.
var ZeroOverlapTuple = zeroOverlapTupleThm{family.Add(registry.ProofEntry{
	Name: "ZeroOverlapTuple",
	Key:  "prop_68c34727980cc712",
	Build: family.Theorem(Statement{
		Binders:    "∀C:category_ops(A, M). ∀S:set(M). ∀f g:M.",
		Hypotheses: []string{"f ∈ S", "g ∈ C.morphisms", "C.target(g) = C.source(f)"},
		Conclusion: "«single»((f, g)) ∈ overlap_tuples(C, S, 0) ∧ " +
			"overlap_source(C, «single»((f, g))) = C.source(g)",
	}, func(b *Argument, C *Expr[CategoryOps[A, M]], S *Expr[Set[M]], f, g *Expr[M], given Fact) {
		entries := b.Have(
			"the listed entries meet the tuple conditions",
			Statement{
				Binders: "∀j:num.",
				Hypotheses: []string{
					"j ≤ 0",
				},
				Conclusion: "fst(snd(«single»((f, g)), j)) ∈ S ∧ " +
					"snd(snd(«single»((f, g)), j)) ∈ C.morphisms ∧ " +
					"C.target(snd(snd(«single»((f, g)), j))) = C.source(fst(snd(«single»((f, g)), j))) ∧ " +
					"C.source(snd(snd(«single»((f, g)), j))) = C.source(snd(snd(«single»((f, g)), 0))) ∧ " +
					"C.compose(fst(snd(«single»((f, g)), j)), snd(snd(«single»((f, g)), j))) = " +
					"C.compose(fst(snd(«single»((f, g)), 0)), snd(snd(«single»((f, g)), 0)))",
			},
			Simp(Fwd(pairs.Fst), Fwd(pairs.Snd), Fwd(carrier.TupleSingleDef)),
			Derive(func(c *Argument) {
				c.FixAs[Nat]("j")
				c.Cases(c.Term("j ≤ 0"))
				c.When(
					"the index is in the tuple",
					func(e *Argument, bound Fact) {
						zero := e.Have(
							"index j is zero",
							"j = 0",
							ByArith(bound))
						e.Show(
							"the first pair has the given arrows",
							zero.Rw(),
							Simp(Fwd(pairs.Fst), Fwd(pairs.Snd)),
							By(given))
					})
				c.Otherwise(
					"the index is past the degree",
					func(e *Argument, off Fact) {
						e.Show(
							"the entry law has no condition at this index",
							By(off))
					})
			}))
		tailEntries := b.Have(
			"the tuple has junk after its entry",
			"∀j:num. 0 < j ⇒ snd(«single»((f, g)), j) = junk",
			Simp(Fwd(pairs.Snd), Fwd(carrier.TupleSingleDef)),
			Derive(func(c *Argument) {
				c.FixAs[Nat]("j")
				c.Show(
					"the one-tuple is junk past zero",
					ByArith(c.Assume()))
			}))
		degree := b.Have(
			"the tuple has the stated degree",
			"fst(«single»((f, g))) = 0",
			Simp(Fwd(pairs.Fst)),
			Refl())
		b.Do(SplitConjAll(
			Case(
				"one entry satisfies the tuple conditions",
				By(
					degree,
					entries,
					tailEntries,
					InOverlapTuples.At(C, S, b.Ctx().Nat(0), b.TermAs[overlapTuple]("«single»((f, g))")))),
			Case(
				"the tuple source is the source of the second arrow",
				Simp(Fwd(OverlapSourceDef), Fwd(pairs.Snd), Fwd(carrier.SingleEntry)),
				Basic()),
		))
	}),
})}

// OneOverlapTuple — Two family members with arrows of equal source
// and equal composite give a tuple of degree one.
var OneOverlapTuple = oneOverlapTupleThm{family.Add(registry.ProofEntry{
	Name: "OneOverlapTuple",
	Key:  "prop_ca3221919d286bd5",
	Build: family.Theorem(Statement{
		Binders: "∀C:category_ops(A, M). ∀S:set(M). ∀f f' g g':M.",
		Hypotheses: []string{
			"f ∈ S",
			"f' ∈ S",
			"g ∈ C.morphisms",
			"g' ∈ C.morphisms",
			"C.target(g) = C.source(f)",
			"C.target(g') = C.source(f')",
			"C.source(g) = C.source(g')",
			"C.compose(f, g) = C.compose(f', g')",
		},
		Conclusion: "«edge»((f, g), (f', g')) ∈ overlap_tuples(C, S, 1) ∧ " +
			"overlap_source(C, «edge»((f, g), (f', g'))) = C.source(g) ∧ " +
			"overlap_delete(«edge»((f, g), (f', g')), 0) = «single»((f', g')) ∧ " +
			"overlap_delete(«edge»((f, g), (f', g')), 1) = «single»((f, g))",
	}, func(
		b *Argument,
		C *Expr[CategoryOps[A, M]],
		S *Expr[Set[M]],
		f, fPrime, g, gPrime *Expr[M],
		given Fact,
	) {
		entries := b.Have(
			"the listed entries meet the tuple conditions",
			Statement{
				Binders: "∀j:num.",
				Hypotheses: []string{
					"j ≤ 1",
				},
				Conclusion: "fst(snd(«edge»((f, g), (f', g')), j)) ∈ S ∧ " +
					"snd(snd(«edge»((f, g), (f', g')), j)) ∈ C.morphisms ∧ " +
					"C.target(snd(snd(«edge»((f, g), (f', g')), j))) = " +
					"C.source(fst(snd(«edge»((f, g), (f', g')), j))) ∧ " +
					"C.source(snd(snd(«edge»((f, g), (f', g')), j))) = " +
					"C.source(snd(snd(«edge»((f, g), (f', g')), 0))) ∧ " +
					"C.compose(fst(snd(«edge»((f, g), (f', g')), j)), snd(snd(«edge»((f, g), (f', g')), j))) = " +
					"C.compose(fst(snd(«edge»((f, g), (f', g')), 0)), snd(snd(«edge»((f, g), (f', g')), 0)))",
			},
			Simp(Fwd(pairs.Fst), Fwd(pairs.Snd), Fwd(carrier.PrependEntries), Fwd(carrier.TupleSingleDef)),
			Derive(func(c *Argument) {
				c.FixAs[Nat]("j")
				c.Cases(c.Term("j ≤ 1"))
				c.When(
					"the index is in the tuple",
					func(e *Argument, bound Fact) {
						e.Cases(e.Term("j = 0"))
						e.When(
							"the first entry",
							func(d *Argument, zero Fact) {
								d.Show(
									"the first pair has the given arrows",
									zero.Rw(),
									Simp(Fwd(pairs.Fst), Fwd(pairs.Snd)),
									By(given))
							})
						e.Otherwise(
							"the second entry",
							func(d *Argument, nonzero Fact) {
								tail := d.Have(
									"a nonzero index at most one reads the first place of the tail",
									"j - 1 = 0",
									ByArith(bound, nonzero))
								d.Show(
									"the second pair agrees with the first at the common source and target",
									By(given, nonzero, tail, pairs.Fst, pairs.Snd))
							})
					})
				c.Otherwise(
					"the index is past the degree",
					func(e *Argument, off Fact) {
						e.Show(
							"the entry law has no condition at this index",
							By(off))
					})
			}))
		tailEntries := b.Have(
			"the tuple has junk after its two entries",
			"∀j:num. 1 < j ⇒ snd(«edge»((f, g), (f', g')), j) = junk",
			Simp(Fwd(pairs.Snd), Fwd(carrier.PrependEntries), Fwd(carrier.TupleSingleDef)),
			Derive(func(c *Argument) {
				c.FixAs[Nat]("j")
				c.Show(
					"the two-tuple is junk past one",
					ByArith(c.Assume()))
			}))
		degree := b.Have(
			"the tuple has the stated degree",
			"fst(«edge»((f, g), (f', g'))) = 1",
			Simp(Fwd(pairs.Fst)),
			Refl())
		b.Do(SplitConjAll(
			Case(
				"both entries form a compatible tuple in degree one",
				By(
					degree,
					entries,
					tailEntries,
					InOverlapTuples.At(C, S, b.Ctx().Nat(1), b.TermAs[overlapTuple]("«edge»((f, g), (f', g'))")))),
			Case(
				"the tuple lives over the common source",
				Simp(Fwd(OverlapSourceDef), Fwd(pairs.Snd), Fwd(datatype_universe.FamilyCons)),
				Basic()),
			Case(
				"deleting the first entry retains the second",
				Simp(
					Fwd(OverlapDeleteDef),
					Fwd(carrier.TupleTakeDef),
					Fwd(carrier.TupleDeleteDef),
					Fwd(pairs.PairEq),
					Fwd(pairs.Fst),
					Fwd(pairs.Snd),
					Fwd(carrier.PrependEntries),
					Fwd(carrier.TupleSingleDef)),
				SplitConj(
					Case(
						"the degree falls to zero",
						ByArith()),
					Case(
						"index zero reads the second pair",
						Funext(),
						Derive(func(c *Argument) {
							c.FixAs[Nat]("j")
							c.Cases(c.Term("j = 0"))
							c.When(
								"the retained entry",
								func(d *Argument, at Fact) {
									d.Show(
										"read the retained pair",
										ByArith(at))
								})
							c.Otherwise(
								"the tail",
								func(d *Argument, off Fact) {
									d.Show(
										"both entries are junk",
										ByArith(off))
								})
						})))),
			Case(
				"deleting the second entry retains the first",
				Simp(
					Fwd(OverlapDeleteDef),
					Fwd(carrier.TupleTakeDef),
					Fwd(carrier.TupleDeleteDef),
					Fwd(pairs.PairEq),
					Fwd(pairs.Fst),
					Fwd(pairs.Snd),
					Fwd(carrier.PrependEntries),
					Fwd(carrier.TupleSingleDef)),
				SplitConj(
					Case(
						"the degree falls to zero",
						ByArith()),
					Case(
						"index zero reads the first pair",
						Funext(),
						Derive(func(c *Argument) {
							c.FixAs[Nat]("j")
							c.Cases(c.Term("j = 0"))
							c.When(
								"the retained entry",
								func(d *Argument, at Fact) {
									d.Show(
										"read the retained pair",
										ByArith(at))
								})
							c.Otherwise(
								"the tail",
								func(d *Argument, off Fact) {
									d.Show(
										"both entries are junk",
										ByArith(off))
								})
						})))),
		))
	}),
})}

// OverlapZeroTupleCoordinates reads the only entry of a tuple of degree zero.
var OverlapZeroTupleCoordinates = overlapZeroTupleCoordinatesThm{family.Add(registry.ProofEntry{
	Name: "OverlapZeroTupleCoordinates",
	Key:  "prop_b509407f775b2b49",
	Build: family.Theorem(Statement{
		Binders:    "∀C:category_ops(A, M). ∀S:set(M). ∀t:prod(num, num → prod(M, M)).",
		Hypotheses: []string{"t ∈ overlap_tuples(C, S, 0)"},
		Conclusion: "t = «single»((«member», «leg»)) ∧ " +
			"«member» ∈ S ∧ " +
			"«leg» ∈ C.morphisms ∧ " +
			"C.target(«leg») = C.source(«member») ∧ " +
			"overlap_source(C, t) = C.source(«leg»)",
		Abbrev: Abbrev{
			{Name: "member", Text: "fst(snd(t, 0))"},
			{Name: "leg", Text: "snd(snd(t, 0))"},
		},
	}, func(
		b *Argument,
		C *Expr[CategoryOps[A, M]],
		S *Expr[Set[M]],
		t *Expr[overlapTuple],
		given Fact,
	) {
		parts := b.Conjuncts(
			b.Unfolded(given, OverlapTuplesDef),
			"the tuple has degree zero",
			"the listed entry obeys the arrow laws",
			"the rest is padding")
		zero := b.Ctx().Nat(0)
		index := b.Have(
			"index zero is valid",
			"0 ≤ 0",
			ByArith())
		coordinates := b.Have(
			"the sequence records its only entry at zero",
			"snd(t) = tuple_single((«member», «leg»))",
			Funext(),
			Simp(Fwd(carrier.TupleSingleDef)),
			Derive(func(c *Argument) {
				j := c.FixAs[Nat]("j")
				c.Cases(c.Term("j = 0"))
				c.When(
					"index zero",
					func(d *Argument, at Fact) {
						d.Show(
							"the entry is its pair of projections",
							at.Rw(),
							By(pairs.PairEta.At(d.TermAs[Prod[M, M]]("snd(t, 0)"))))
					})
				c.Otherwise(
					"a later index",
					func(d *Argument, off Fact) {
						positive := d.Have(
							"the index is positive",
							"0 < j",
							ByArith(off))
						d.Show(
							"the tuple has junk there",
							By(off, positive, parts[2].At(j)))
					})
			}))
		b.Show(
			"read the tuple from its coordinates",
			By(parts[0], coordinates, pairs.PairEta.At(t), index, parts[1].At(zero), OverlapSourceDef.At(C, t)))
	}),
})}

// OverlapZeroTuplePrecompose gives the explicit coordinate of a pulled tuple.
var OverlapZeroTuplePrecompose = overlapZeroTuplePrecomposeThm{family.Add(registry.ProofEntry{
	Name: "OverlapZeroTuplePrecompose",
	Key:  "prop_fc9ace206f9eb689",
	Build: family.Theorem(Statement{
		Binders:    "∀C:category_ops(A, M). ∀f g h:M.",
		Conclusion: "overlap_pull(C, «pair», h) = «single»((f, C.compose(g, h)))",
		Abbrev:     Abbrev{{Name: "pair", Text: "«single»((f, g))"}},
	}, func(b *Argument, _ *Expr[CategoryOps[A, M]], _, _, _ *Expr[M]) {
		index := b.Have(
			"only zero is at most zero",
			"∀j:num. j ≤ 0 ⇔ j = 0",
			ByArith())
		b.Do(Simp(
			Fwd(OverlapPullDef),
			Fwd(pairs.PairEq),
			Fwd(pairs.Fst),
			Fwd(pairs.Snd),
			Fwd(index),
			Fwd(carrier.TupleSingleDef)), Funext(), SplitConj(
			Case(
				"the degree stays zero",
				Refl()),
			Case(
				"the leg is composed with h",
				Derive(func(c *Argument) {
					c.FixAs[Nat]("j")
					c.Cases(c.Term("j = 0"))
					c.When(
						"the only coordinate",
						func(d *Argument, at Fact) {
							d.Show(
								"compose the leg",
								at.Rw(),
								Simp(Fwd(pairs.Fst), Fwd(pairs.Snd)),
								Basic())
						})
					c.Otherwise(
						"the padding",
						func(d *Argument, off Fact) {
							d.Show(
								"both entries are junk",
								By(off))
						})
				})),
		))
	}),
})}

// OverlapZeroTupleIdentityPull starts a degree-zero tuple at the identity and
// then pulls it back along the given leg.
var OverlapZeroTupleIdentityPull = overlapZeroTupleIdentityPullThm{family.Add(registry.ProofEntry{
	Name: "OverlapZeroTupleIdentityPull",
	Key:  "prop_3b22ee7f68158836",
	Build: family.Theorem(Statement{
		Binders: "∀C:category_ops(A, M). ∀S:set(M). ∀f g:M.",
		Hypotheses: []string{
			"category(C)",
			"S ⊆ C.morphisms",
			"f ∈ S",
			"g ∈ C.morphisms",
			"C.target(g) = C.source(f)",
		},
		Conclusion: "«identity tuple»(f) ∈ overlap_tuples(C, S, 0) ∧ " +
			"overlap_source(C, «identity tuple»(f)) = C.source(f) ∧ " +
			"overlap_pull(C, «identity tuple»(f), g) = «single»((f, g))",
	}, func(b *Argument, C *Expr[CategoryOps[A, M]], S *Expr[Set[M]], f, g *Expr[M], given Fact) {
		parts := b.Conjuncts(
			given,
			"the category",
			"the family consists of arrows",
			"f lies in the family",
			"g is an arrow",
			"g lands in the source of f")
		W := b.TermAs[A]("C.source(f)")
		id := b.TermAs[M]("C.identity(C.source(f))")
		source := b.Have(
			"the source of f is an object",
			"C.source(f) ∈ C.objects",
			BySets(parts[1], parts[2], category.MorphismEnds.Read(parts[0]).AsFact().At(f)))
		identity := b.Have(
			"the identity is an arrow with both ends at the source of f",
			"C.identity(C.source(f)) ∈ C.morphisms ∧ "+
				"C.source(C.identity(C.source(f))) = C.source(f) ∧ "+
				"C.target(C.identity(C.source(f))) = C.source(f)",
			By(source, category.IdentityMorphism.Read(parts[0]).AsFact().At(W)))
		b.Show(
			"the identity tuple pulls back to the given pair",
			By(
				parts[2],
				parts[3],
				parts[4],
				identity,
				category.LeftUnit.Read(parts[0]).AsFact().At(g),
				ZeroOverlapTuple.At(C, S, f, id),
				OverlapZeroTuplePrecompose.At(C, f, id, g)))
	}),
})}

// OverlapDeleteMembers — deleting one entry from two tuples of one degree
// with the same members leaves tuples with the same members.
var OverlapDeleteMembers = overlapDeleteMembersThm{family.Add(registry.ProofEntry{
	Name: "OverlapDeleteMembers",
	Key:  "prop_7f51b785b79f7921",
	Build: family.Theorem(Statement{
		Binders: "∀c x:prod(num, num → prod(M, M)). ∀p i j:num.",
		Hypotheses: []string{
			"fst(c) = p + 1",
			"fst(x) = p + 1",
			"∀k:num. k ≤ p + 1 ⇒ fst(snd(c, k)) = fst(snd(x, k))",
			"j ≤ p",
		},
		Conclusion: "fst(snd(overlap_delete(c, i), j)) = fst(snd(overlap_delete(x, i), j))",
	}, func(
		a *Argument,
		c, x *Expr[overlapTuple],
		p, i, j *Expr[Nat],
		degree, degreeX, members, bound Fact,
	) {
		a.Do(Simp(
			Fwd(OverlapDeleteDef),
			Fwd(carrier.TupleTakeDef),
			Fwd(carrier.TupleDeleteDef),
			Fwd(pairs.Snd),
			Fwd(degree),
			Fwd(degreeX)))
		a.Cases(a.Term("j < i"))
		a.When(
			"an entry before the deleted one",
			func(b *Argument, before Fact) {
				b.Show(
					"both keep their entry j",
					ByArith(bound, before, members.At(j)))
			})
		a.Otherwise(
			"an entry from the deleted one on",
			func(b *Argument, after Fact) {
				b.Show(
					"both move their entry j + 1 down",
					ByArith(bound, after, members.At(a.TermAs[Nat]("j + 1"))))
			})
	}),
})}
