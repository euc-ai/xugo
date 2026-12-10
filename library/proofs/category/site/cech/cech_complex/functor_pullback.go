// functor_pullback.go — tuples along a functor Θ from C to a second
// category D: the image of a tuple, read entry by entry, and how taking
// images meets pulling back and deleting an entry.

package cech_complex

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/carrier"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/category/category"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

// imageTuple is the host type of the tuples of the second category.
type imageTuple = Prod[Nat, Fun[Nat, Prod[N, N]]]

// FunctorOverlapTuples — a functor Θ from C to D carries a tuple of degree
// p of a family S of morphisms of C to a tuple of degree p of the image
// family, over the image of the tuple's object: each entry (f, g) becomes
// (Θ(f), Θ(g)), and Θ keeps the ends of f and g and the common composite
// f ∘ g.
var FunctorOverlapTuples = functorOverlapTuplesThm{family.Add(registry.ProofEntry{
	Name: "FunctorOverlapTuples",
	Key:  "prop_72024b5307295cef",
	Build: family.Theorem(Statement{
		Binders: "∀C:category_ops(A, M). " +
			"∀D:category_ops(B, N). " +
			"∀Θ:functor_ops(A, M, B, N). " +
			"∀S:set(M). " +
			"∀p:num. " +
			"∀u:prod(num, num → prod(M, M)).",
		Hypotheses: []string{
			"functor(C, D, Θ)",
			"S ⊆ C.morphisms",
			"u ∈ overlap_tuples(C, S, p)",
		},
		Conclusion: "overlap_image(Θ, u) ∈ overlap_tuples(D, image(Θ.map, S), p) ∧ " +
			"overlap_source(D, overlap_image(Θ, u)) = Θ.obj(overlap_source(C, u))",
		Abbrev: Abbrev{
			{Name: "member", Text: "λj:num. fst(snd(u, j))"},
			{Name: "leg", Text: "λj:num. snd(snd(u, j))"},
		},
	}, func(
		a *Argument,
		C *Expr[CategoryOps[A, M]],
		D *Expr[CategoryOps[B, N]],
		Θ *Expr[FunctorOps[A, M, B, N]],
		S *Expr[Set[M]],
		p *Expr[Nat],
		u *Expr[overlapTuple],
		given Fact,
	) {
		assumptions := a.Conjuncts(
			given,
			"Θ is a functor",
			"S consists of morphisms",
			"the tuple")
		parts := a.Conjuncts(
			a.Unfolded(assumptions[2], OverlapTuplesDef),
			"the degree is p",
			"the entries up to p",
			"the entries past p are junk")
		subset := a.Unfolded(assumptions[1], set_basic.SubsetDef)
		ends := category.FunctorMapEnds.Read(assumptions[0]).AsFact()
		zeroInside := a.Have(
			"zero is a valid index",
			"0 ≤ p",
			ByArith())
		reads := a.Have(
			"up to p the image entries are the images of the entries",
			"∀j:num. j ≤ p ⇒ snd(overlap_image(Θ, u), j) = (Θ.map(«member»(j)), Θ.map(«leg»(j)))",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("j")
				b.Show(
					"an entry up to the degree is mapped by Θ",
					Simp(Fwd(OverlapImageDef), Fwd(pairs.Snd)),
					ByArith(b.Assume(), parts[0]))
			}))
		legLaws := a.Have(
			"Θ maps the members into the image family and the legs to "+
				"morphisms into the image members, with one source and one composite",
			Statement{
				Binders: "∀j:num.",
				Hypotheses: []string{
					"j ≤ p",
				},
				Conclusion: "Θ.map(«member»(j)) ∈ image(Θ.map, S) ∧ " +
					"Θ.map(«leg»(j)) ∈ D.morphisms ∧ " +
					"D.target(Θ.map(«leg»(j))) = D.source(Θ.map(«member»(j))) ∧ " +
					"D.source(Θ.map(«leg»(j))) = Θ.obj(C.source(«leg»(0))) ∧ " +
					"D.compose(Θ.map(«member»(j)), Θ.map(«leg»(j))) = Θ.map(C.compose(«member»(0), «leg»(0)))",
			},
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				inside := b.Assume()
				f, g := b.TermAs[M]("«member»(j)"), b.TermAs[M]("«leg»(j)")
				b.Show(
					"Θ keeps the ends of the member and the leg, and their composite",
					By(
						inside,
						parts[1].At(j),
						subset.At(f),
						ends.At(g),
						ends.At(f),
						category.FunctorPreservesComposite.Read(assumptions[0]).AsFact().At(g, f),
						set_image.FunInImage.At(b.TermAs[Fun[M, N]]("Θ.map"), S, f)))
			}))
		entries := a.Have(
			"up to p the image entries satisfy the conditions of a tuple of the image family",
			Statement{
				Binders: "∀j:num.",
				Hypotheses: []string{
					"j ≤ p",
				},
				Conclusion: "fst(snd(overlap_image(Θ, u), j)) ∈ image(Θ.map, S) ∧ " +
					"snd(snd(overlap_image(Θ, u), j)) ∈ D.morphisms ∧ " +
					"D.target(snd(snd(overlap_image(Θ, u), j))) = D.source(fst(snd(overlap_image(Θ, u), j))) ∧ " +
					"D.source(snd(snd(overlap_image(Θ, u), j))) = D.source(snd(snd(overlap_image(Θ, u), 0))) ∧ " +
					"D.compose(fst(snd(overlap_image(Θ, u), j)), snd(snd(overlap_image(Θ, u), j))) = " +
					"D.compose(fst(snd(overlap_image(Θ, u), 0)), snd(snd(overlap_image(Θ, u), 0)))",
			},
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				zero := b.Ctx().Nat(0)
				b.Show(
					"read the image entries at j and at 0",
					By(
						b.Assume(),
						zeroInside,
						reads.At(j),
						reads.At(zero),
						legLaws.At(j),
						legLaws.At(zero),
						pairs.Fst,
						pairs.Snd))
			}))
		tail := a.Have(
			"past p the image entries are junk",
			"∀j:num. p < j ⇒ snd(overlap_image(Θ, u), j) = junk",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("j")
				b.Show(
					"an entry past the degree is junk",
					Simp(Fwd(OverlapImageDef), Fwd(pairs.Snd)),
					ByArith(parts[0]))
			}))
		degree := a.Have(
			"the image keeps the degree",
			"fst(overlap_image(Θ, u)) = p",
			Simp(Fwd(OverlapImageDef), Fwd(pairs.Fst)),
			By(parts[0]))
		zero := a.Ctx().Nat(0)
		image := a.TermAs[imageTuple]("overlap_image(Θ, u)")
		a.Show(
			"the image is a tuple of the image family over the image of the tuple's object",
			SplitConj(
				Case(
					"it is a tuple of the image family of degree p",
					By(degree, entries, tail, InOverlapTuples.At(D, a.TermAs[Set[N]]("image(Θ.map, S)"), p, image))),
				Case(
					"its first leg starts at the image of the first leg's source",
					By(
						zeroInside,
						reads.At(zero),
						legLaws.At(zero),
						OverlapSourceDef.At(D, image),
						OverlapSourceDef.At(C, u),
						pairs.Snd.At(a.TermAs[N]("Θ.map(«member»(0))"), a.TermAs[N]("Θ.map(«leg»(0))"))))))
	}),
})}

// OverlapImagePull — the image under a functor Θ of a tuple pulled back
// along h is the image of the tuple pulled back along Θ(h): Θ keeps the
// members, and the composite g ∘ h of each leg with h, h ending at the
// tuple's object where every leg starts.
var OverlapImagePull = overlapImagePullThm{family.Add(registry.ProofEntry{
	Name: "OverlapImagePull",
	Key:  "prop_644e6decc86b07be",
	Build: family.Theorem(Statement{
		Binders: "∀C:category_ops(A, M). " +
			"∀D:category_ops(B, N). " +
			"∀Θ:functor_ops(A, M, B, N). " +
			"∀S:set(M). " +
			"∀n:num. " +
			"∀t:prod(num, num → prod(M, M)). " +
			"∀h:M.",
		Hypotheses: []string{
			"functor(C, D, Θ)",
			"t ∈ overlap_tuples(C, S, n)",
			"h ∈ C.morphisms",
			"C.target(h) = overlap_source(C, t)",
		},
		Conclusion: "overlap_image(Θ, overlap_pull(C, t, h)) = " +
			"overlap_pull(D, overlap_image(Θ, t), Θ.map(h))",
	}, func(
		a *Argument,
		C *Expr[CategoryOps[A, M]],
		D *Expr[CategoryOps[B, N]],
		Θ *Expr[FunctorOps[A, M, B, N]],
		S *Expr[Set[M]],
		n *Expr[Nat],
		t *Expr[overlapTuple],
		h *Expr[M],
		given Fact,
	) {
		assumptions := a.Conjuncts(
			given,
			"Θ is a functor",
			"the tuple",
			"h is a morphism",
			"h ends at the tuple's object")
		parts := a.Conjuncts(
			a.Unfolded(assumptions[1], OverlapTuplesDef),
			"the degree is n",
			"the entries up to n",
			"the entries past n are junk")
		composite := a.Have(
			"Θ keeps the composite of each leg with h",
			"∀j:num. j ≤ n ⇒ Θ.map(C.compose(snd(snd(t, j)), h)) = D.compose(Θ.map(snd(snd(t, j))), Θ.map(h))",
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				b.Show(
					"h ends where the leg starts, at the tuple's object",
					By(
						b.Assume(),
						parts[1].At(j),
						assumptions[2],
						assumptions[3],
						OverlapSourceDef.At(C, t),
						category.FunctorPreservesComposite.Read(assumptions[0]).AsFact().
							At(h, b.TermAs[M]("snd(snd(t, j))"))))
			}))
		a.Show(
			"the two tuples agree entry by entry",
			Simp(Fwd(OverlapImageDef), Fwd(OverlapPullDef), Fwd(pairs.Fst), Fwd(pairs.Snd), Fwd(pairs.PairEq)),
			SplitConj(
				Case(
					"the degree is kept",
					Refl()),
				Case(
					"each entry is mapped the same way",
					Funext(),
					Derive(func(b *Argument) {
						j := b.FixAs[Nat]("j")
						b.Cases(b.Term("j ≤ n"))
						b.When(
							"an entry up to the degree",
							func(c *Argument, bound Fact) {
								c.Show(
									"Θ keeps the composite of the leg with h",
									parts[0].Rw(),
									CondRewrite(),
									Simp(Fwd(pairs.Fst), Fwd(pairs.Snd)),
									By(bound, composite.At(j)))
							})
						b.Otherwise(
							"an entry past the degree",
							func(c *Argument, tail Fact) {
								c.Show(
									"both entries are junk",
									ByArith(tail, parts[0]))
							})
					}))))
	}),
})}

// OverlapImageDelete — the image under Θ of a face of a tuple of positive
// degree is the same face of its image: deleting an entry and mapping the
// others commute, and the degree drops by one on both sides.
var OverlapImageDelete = overlapImageDeleteThm{family.Add(registry.ProofEntry{
	Name: "OverlapImageDelete",
	Key:  "prop_19c985d1843a3cff",
	Build: family.Theorem(Statement{
		Binders: "∀Θ:functor_ops(A, M, B, N). ∀t:prod(num, num → prod(M, M)). ∀i:num.",
		Hypotheses: []string{
			"0 < fst(t)",
		},
		Conclusion: "overlap_image(Θ, overlap_delete(t, i)) = overlap_delete(overlap_image(Θ, t), i)",
	}, func(
		a *Argument,
		Θ *Expr[FunctorOps[A, M, B, N]],
		t *Expr[overlapTuple],
		i *Expr[Nat],
		positive Fact,
	) {
		a.Show(
			"both sides keep the entries other than the i-th, each mapped by Θ",
			Simp(
				Fwd(OverlapImageDef),
				Fwd(OverlapDeleteDef),
				Fwd(carrier.TupleTakeDef),
				Fwd(carrier.TupleDeleteDef),
				Fwd(pairs.Fst),
				Fwd(pairs.Snd),
				Fwd(pairs.PairEq)),
			SplitConj(
				Case(
					"the degree drops by one on both sides",
					Refl()),
				Case(
					"each remaining entry is mapped the same way",
					Funext(),
					Derive(func(b *Argument) {
						b.FixAs[Nat]("j")
						b.Cases(b.Term("j < fst(t)"))
						b.When(
							"an entry below the degree",
							func(c *Argument, below Fact) {
								c.Show(
									"both read the shifted entry of t",
									ByArith(below, positive))
							})
						b.Otherwise(
							"an entry at or past the degree",
							func(c *Argument, past Fact) {
								c.Show(
									"both entries are junk",
									ByArith(past, positive))
							})
					}))))
	}),
})}

// OverlapImageEntry — an entry of a tuple up to its degree is mapped by Θ
// in the image tuple.
var OverlapImageEntry = overlapImageEntryThm{family.Add(registry.ProofEntry{
	Name: "OverlapImageEntry",
	Key:  "prop_217bdedc82a5d7be",
	Build: family.Theorem(Statement{
		Binders: "∀Θ:functor_ops(A, M, B, N). ∀t:prod(num, num → prod(M, M)). ∀p j:num.",
		Hypotheses: []string{
			"fst(t) = p",
			"j ≤ p",
		},
		Conclusion: "snd(overlap_image(Θ, t), j) = (Θ.map(fst(snd(t, j))), Θ.map(snd(snd(t, j))))",
	}, func(
		a *Argument,
		Θ *Expr[FunctorOps[A, M, B, N]],
		t *Expr[overlapTuple],
		p, j *Expr[Nat],
		degree, bound Fact,
	) {
		a.Show(
			"an entry up to the degree is mapped by Θ",
			Simp(Fwd(OverlapImageDef), Fwd(pairs.Snd)),
			ByArith(degree, bound))
	}),
})}

// OverlapImageByEntries — a tuple y of degree p of a family T of morphisms
// of D is the image under Θ of a pair t recording the degree p exactly when
// Θ carries each entry of t up to p to the entry of y: the entries of the
// image are the images of the entries, and past the degree both are junk.
var OverlapImageByEntries = overlapImageByEntriesThm{family.Add(registry.ProofEntry{
	Name: "OverlapImageByEntries",
	Key:  "prop_1f115258454cb894",
	Build: family.Theorem(Statement{
		Binders: "∀D:category_ops(B, N). " +
			"∀Θ:functor_ops(A, M, B, N). " +
			"∀T:set(N). " +
			"∀p:num. " +
			"∀t:prod(num, num → prod(M, M)). " +
			"∀y:prod(num, num → prod(N, N)).",
		Hypotheses: []string{
			"fst(t) = p",
			"y ∈ overlap_tuples(D, T, p)",
		},
		Conclusion: "overlap_image(Θ, t) = y ⇔ " +
			"(∀j:num. j ≤ p ⇒ Θ.map(fst(snd(t, j))) = fst(snd(y, j)) ∧ Θ.map(snd(snd(t, j))) = snd(snd(y, j)))",
	}, func(
		a *Argument,
		D *Expr[CategoryOps[B, N]],
		Θ *Expr[FunctorOps[A, M, B, N]],
		T *Expr[Set[N]],
		p *Expr[Nat],
		t *Expr[overlapTuple],
		y *Expr[imageTuple],
		degree, image Fact,
	) {
		tuple := a.Have(
			"y has degree p and is junk past it",
			"fst(y) = p ∧ (∀j:num. p < j ⇒ snd(y, j) = junk)",
			By(image, InOverlapTuples.At(D, T, p, y)))
		a.Iff()
		a.Forward(
			"the image of t is y, so Θ carries each entry of t up to p to the entry of y",
			func(b *Argument, isImage Fact) {
				b.Show(
					"an entry up to the degree is mapped by Θ",
					Derive(func(c *Argument) {
						j := c.FixAs[Nat]("j")
						within := c.Assume()
						c.Show(
							"by the entry of the image",
							isImage.RwRev(),
							By(within, degree, OverlapImageEntry.At(Θ, t, p, j), pairs.Fst, pairs.Snd))
					}))
			})
		a.Backward(
			"Θ carries each entry of t to that of y, so the image of t is y",
			func(b *Argument, entries Fact) {
				pointwise := b.Have(
					"the entries of the image of t are those of y",
					"∀j:num. COND(j ≤ fst(t), (Θ.map(fst(snd(t, j))), Θ.map(snd(snd(t, j)))), junk) = snd(y, j)",
					Derive(func(d *Argument) {
						j := d.FixAs[Nat]("j")
						d.Cases(d.Term("j ≤ p"))
						d.When(
							"up to p, Θ carries the entry of t to that of y",
							func(c *Argument, within Fact) {
								c.Show(
									"by the entries",
									By(entries.At(j), within, degree, pairs.PairEta))
							})
						d.Otherwise(
							"past p both are junk",
							func(c *Argument, beyond Fact) {
								c.Show(
									"the entry of the image and that of y are junk",
									ByArith(beyond, degree, tuple))
							})
					}))
				entriesOfImage := b.Have(
					"so the entries of the image of t are the function giving the entries of y",
					"(λj:num. COND(j ≤ fst(t), (Θ.map(fst(snd(t, j))), Θ.map(snd(snd(t, j)))), junk)) = snd(y)",
					Funext(),
					By(pointwise))
				b.Show(
					"the image of t has the degree and the entries of y",
					By(OverlapImageDef.At(Θ, t), entriesOfImage, degree, tuple, pairs.PairEta.At(y)))
			})
	}),
})}
