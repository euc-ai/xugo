// transport_tuples.go — the image of an overlap tuple under a functor
// from a category to one on the same types. A functor one-to-one on
// morphisms is one-to-one on tuples; the image commutes with refining and
// with composing functors; and under an isomorphism of categories it is a
// bijection of the tuples of S onto those of the image family, carrying
// overlap decompositions across, so that an isomorphism of sites carries
// a decomposable coverage to one.

package cech_transport

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/category/category"
	"github.com/euc-ai/xugo/library/proofs/category/site/cech/cech_complex"
	"github.com/euc-ai/xugo/library/proofs/category/site/cech/cech_refinement"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/category/site/site_isomorphism"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// overlapImageInjectiveOnTuples — a functor one-to-one on morphisms is one-to-one
// on the tuples of a family of morphisms: two tuples with one image have
// the same entries up to their degree and junk past it.
var overlapImageInjectiveOnTuples = overlapImageInjectiveOnTuplesThm{family.Add(registry.ProofEntry{
	Name: "overlapImageInjectiveOnTuples",
	Key:  "prop_d6e788d0782feb32",
	Build: family.Theorem(Statement{
		Binders: "∀C:category_ops(A, M). ∀Θ:functor_ops(A, M, A, M). ∀S:set(M). ∀n:num.",
		Hypotheses: []string{
			"injective_on(C.morphisms, Θ.map)",
			"S ⊆ C.morphisms",
		},
		Conclusion: "injective_on(overlap_tuples(C, S, n), overlap_image(Θ))",
	}, func(
		a *Argument,
		_ *Expr[CategoryOps[A, M]],
		_ *Expr[FunctorOps[A, M, A, M]],
		_ *Expr[Set[M]],
		_ *Expr[Nat],
		oneToOne, inMorphisms Fact,
	) {
		members := a.Unfolded(inMorphisms, set_basic.SubsetDef)
		separates := a.Unfolded(oneToOne, functions.InjectiveOnDef)
		a.Show(
			"two tuples with one image are one tuple",
			Simp(Fwd(functions.InjectiveOnDef)),
			Derive(func(b *Argument) {
				t, u := b.FixAs[overlapTuple]("t"), b.FixAs[overlapTuple]("u")
				guard := b.Conjuncts(
					b.Assume(),
					"t is a tuple of degree n",
					"u is a tuple of degree n",
					"they have one image")
				first := b.Conjuncts(
					b.Unfolded(guard[0], cech_complex.OverlapTuplesDef),
					"t has degree n",
					"its entries up to n",
					"its padding")
				second := b.Conjuncts(
					b.Unfolded(guard[1], cech_complex.OverlapTuplesDef),
					"u has degree n",
					"its entries up to n",
					"its padding")
				entries := b.Have(
					"t and u have the same entries",
					"∀j:num. snd(t, j) = snd(u, j)",
					Derive(func(c *Argument) {
						j := c.FixAs[Nat]("j")
						c.Cases(c.Term("j ≤ n"))
						c.When(
							"up to n the entries are the preimages of one pair",
							func(d *Argument, active Fact) {
								bounds := d.Conjuncts(
									d.Have(
										"j is active in both tuples",
										"j ≤ fst(t) ∧ j ≤ fst(u)",
										ByArith(active, first[0], second[0])),
									"j is active in t",
									"j is active in u")
								same := d.Have(
									"the two images have one entry at j",
									"snd(overlap_image(Θ, t), j) = snd(overlap_image(Θ, u), j)",
									guard[2].CongrArg(d.Term("λv:prod(num, num → prod(M, M)). snd(v, j)")),
									Basic())
								readT := d.Have(
									"the entry of the image of t at j is the pair of images",
									"snd(overlap_image(Θ, t), j) = (Θ.map(fst(snd(t, j))), Θ.map(snd(snd(t, j))))",
									Simp(Fwd(cech_complex.OverlapImageDef), Fwd(pairs.Snd), Fwd(bounds[0])),
									Basic())
								readU := d.Have(
									"the entry of the image of u at j is the pair of images",
									"snd(overlap_image(Θ, u), j) = (Θ.map(fst(snd(u, j))), Θ.map(snd(snd(u, j))))",
									Simp(Fwd(cech_complex.OverlapImageDef), Fwd(pairs.Snd), Fwd(bounds[1])),
									Basic())
								images := d.Have(
									"Θ carries the entries of t and u at j to one pair",
									"(Θ.map(fst(snd(t, j))), Θ.map(snd(snd(t, j)))) = (Θ.map(fst(snd(u, j))), Θ.map(snd(snd(u, j))))",
									By(same, readT, readU))
								parts := d.Have(
									"so it carries their members and their legs to one morphism each",
									"Θ.map(fst(snd(t, j))) = Θ.map(fst(snd(u, j))) ∧ Θ.map(snd(snd(t, j))) = Θ.map(snd(snd(u, j)))",
									By(
										images,
										pairs.PairEq.At(
											d.TermAs[M]("Θ.map(fst(snd(t, j)))"),
											d.TermAs[M]("Θ.map(snd(snd(t, j)))"),
											d.TermAs[M]("Θ.map(fst(snd(u, j)))"),
											d.TermAs[M]("Θ.map(snd(snd(u, j)))"))))
								f, g := d.TermAs[M]("fst(snd(t, j))"), d.TermAs[M]("fst(snd(u, j))")
								k, l := d.TermAs[M]("snd(snd(t, j))"), d.TermAs[M]("snd(snd(u, j))")
								d.Show(
									"Θ is one-to-one on morphisms",
									By(
										active,
										first[1].At(j),
										second[1].At(j),
										parts,
										members.At(f),
										members.At(g),
										separates.At(f, g),
										separates.At(k, l),
										pairs.PairEta.At(d.TermAs[Prod[M, M]]("snd(t, j)")),
										pairs.PairEta.At(d.TermAs[Prod[M, M]]("snd(u, j)"))))
							})
						c.Otherwise(
							"past n both are junk",
							func(d *Argument, off Fact) {
								d.Show(
									"the padding",
									By(
										Normalized,
										d.Have(
											"j is past n",
											"n < j",
											ByArith(off)),
										first[2].At(j),
										second[2].At(j)))
							})
					}))
				b.Show(
					"a tuple is its degree and its entries",
					By(
						b.Have(
							"t and u have one function of entries",
							"snd(t) = snd(u)",
							Funext(),
							Derive(func(c *Argument) {
								c.Show(
									"their entries agree",
									By(entries.At(c.FixAs[Nat]("j"))))
							})),
						first[0],
						second[0],
						pairs.PairEta.At(t),
						pairs.PairEta.At(u)))
			}))
	}),
})}

// overlapImageSurjective — under an isomorphism of categories every tuple
// of the image family is the image of a tuple of S: the preimages of its
// entries are composable with one source and one composite because Θ
// reflects commuting squares.
var overlapImageSurjective = overlapImageSurjectiveThm{family.Add(registry.ProofEntry{
	Name: "overlapImageSurjective",
	Key:  "prop_c67d85ae4459ae77",
	Build: family.Theorem(Statement{
		Binders: "∀C C':category_ops(A, M). " +
			"∀Θ:functor_ops(A, M, A, M). " +
			"∀S:set(M). " +
			"∀n:num. " +
			"∀u:prod(num, num → prod(M, M)).",
		Hypotheses: []string{
			"isomorphism_of_categories(C, C', Θ)",
			"S ⊆ C.morphisms",
			"u ∈ overlap_tuples(C', image(Θ.map, S), n)",
		},
		Conclusion: "∃t:prod(num, num → prod(M, M)). t ∈ overlap_tuples(C, S, n) ∧ overlap_image(Θ, t) = u",
		Abbrev: Abbrev{
			{Name: "member", Text: "λj:num. inverse_on(C.morphisms, Θ.map, fst(snd(u, j)))"},
			{Name: "leg", Text: "λj:num. inverse_on(C.morphisms, Θ.map, snd(snd(u, j)))"},
			{Name: "preimage", Text: "(n, λj:num. COND(j ≤ n, («member»(j), «leg»(j)), junk))"},
		},
	}, func(
		a *Argument,
		C, CPrime *Expr[CategoryOps[A, M]],
		Θ *Expr[FunctorOps[A, M, A, M]],
		S *Expr[Set[M]],
		n *Expr[Nat],
		u *Expr[overlapTuple],
		iso, inMorphisms, tuple Fact,
	) {
		functor := category.IsomorphismOfCategoriesFunctor.Read(iso)
		data := a.Conjuncts(
			a.Unfolded(tuple, cech_complex.OverlapTuplesDef),
			"u has degree n",
			"its entries up to n",
			"its padding")
		members := a.Unfolded(inMorphisms, set_basic.SubsetDef)
		push := a.TermAs[Fun[M, M]]("Θ.map")
		active := a.Have(
			"up to n the entries of u have preimages, the member in S and the leg a morphism of C",
			Statement{
				Binders: "∀j:num.",
				Hypotheses: []string{
					"j ≤ n",
				},
				Conclusion: "«member»(j) ∈ S ∧ " +
					"«leg»(j) ∈ C.morphisms ∧ " +
					"Θ.map(«member»(j)) = fst(snd(u, j)) ∧ " +
					"Θ.map(«leg»(j)) = snd(snd(u, j))",
			},
			Derive(func(c *Argument) {
				j := c.FixAs[Nat]("j")
				guard := c.Assume()
				x, from := c.ObtainAs[M](
					"the member of the entry is the image of a member x of S",
					"∃x:M. fst(snd(u, j)) = Θ.map(x) ∧ x ∈ S",
					By(guard, data[1].At(j), set_basic.InImage.At(push, S, c.TermAs[M]("fst(snd(u, j))"))))
				c.Show(
					"the preimage of the member is x, and the leg has its preimage",
					By(
						guard,
						data[1].At(j),
						from,
						members.At(x),
						category.IsomorphismOfCategoriesMorphisms.Read(iso),
						functions.InverseOnLeft.At(c.TermAs[Set[M]]("C.morphisms"), push, x),
						Read(category.IsomorphismOfCategoriesMorphismPreimage, iso).At(c.TermAs[M]("snd(snd(u, j))"))))
			}))
		zero := a.Ctx().Nat(0)
		first := a.Have(
			"the first entry is active",
			"0 ≤ n",
			ByArith())
		f0, g0 := a.TermAs[M]("«member»(0)"), a.TermAs[M]("«leg»(0)")
		entries := a.Have(
			"up to n the entries of the preimage meet the conditions of a tuple of S",
			Statement{
				Binders: "∀j:num.",
				Hypotheses: []string{
					"j ≤ n",
				},
				Conclusion: "fst(snd(«preimage», j)) ∈ S ∧ " +
					"snd(snd(«preimage», j)) ∈ C.morphisms ∧ " +
					"C.target(snd(snd(«preimage», j))) = C.source(fst(snd(«preimage», j))) ∧ " +
					"C.source(snd(snd(«preimage», j))) = C.source(snd(snd(«preimage», 0))) ∧ " +
					"C.compose(fst(snd(«preimage», j)), snd(snd(«preimage», j))) = " +
					"C.compose(fst(snd(«preimage», 0)), snd(snd(«preimage», 0)))",
			},
			Derive(func(c *Argument) {
				j := c.FixAs[Nat]("j")
				guard := c.Assume()
				f, g := c.TermAs[M]("«member»(j)"), c.TermAs[M]("«leg»(j)")
				square := c.Have(
					"their images are the entries of u at j and at 0",
					"C'.target(Θ.map(«leg»(j))) = C'.source(Θ.map(«member»(j))) ∧ "+
						"C'.target(Θ.map(«leg»(0))) = C'.source(Θ.map(«member»(0))) ∧ "+
						"C'.source(Θ.map(«leg»(j))) = C'.source(Θ.map(«leg»(0))) ∧ "+
						"C'.compose(Θ.map(«member»(j)), Θ.map(«leg»(j))) = C'.compose(Θ.map(«member»(0)), Θ.map(«leg»(0)))",
					By(guard, first, active.At(j), active.At(zero), data[1].At(j), data[1].At(zero)))
				c.Show(
					"Θ reflects the square",
					Simp(Fwd(pairs.Fst), Fwd(pairs.Snd)),
					By(
						guard,
						first,
						active.At(j),
						active.At(zero),
						members.At(f),
						members.At(f0),
						square,
						functor,
						category.IsomorphismOfCategoriesObjects.Read(iso),
						category.IsomorphismOfCategoriesMorphisms.Read(iso),
						category.FunctorReflectsSquare.At(C, CPrime, Θ, f, g, f0, g0)))
			}))
		padding := a.Have(
			"past n the preimage is junk",
			"∀j:num. n < j ⇒ snd(«preimage», j) = junk",
			Derive(func(c *Argument) {
				c.FixAs[Nat]("j")
				c.Show(
					"the padding branch",
					Simp(Fwd(pairs.Snd)),
					ByArith(c.Assume()))
			}))
		tupleOfS := a.Have(
			"the preimage is a tuple of S",
			"«preimage» ∈ overlap_tuples(C, S, n)",
			BySets(
				a.Have(
					"the preimage has degree n",
					"fst(«preimage») = n",
					Simp(Fwd(pairs.Fst)),
					Basic()),
				entries,
				padding,
				cech_complex.OverlapTuplesDef.At(C, S, n)))
		entriesOfImage := a.Have(
			"the image of the preimage has the entries of u",
			"snd(overlap_image(Θ, «preimage»)) = snd(u)",
			Funext(),
			Derive(func(c *Argument) {
				j := c.FixAs[Nat]("j")
				c.Cases(c.Term("j ≤ n"))
				c.When(
					"up to n Θ carries the preimages back",
					func(d *Argument, guard Fact) {
						d.Show(
							"the images of the preimages of an entry are the entry",
							Simp(Fwd(cech_complex.OverlapImageDef), Fwd(pairs.Fst), Fwd(pairs.Snd)),
							By(guard, active.At(j), pairs.Fst, pairs.Snd, pairs.PairEta.At(d.TermAs[Prod[M, M]]("snd(u, j)"))))
					})
				c.Otherwise(
					"past n both are junk",
					func(d *Argument, off Fact) {
						d.Show(
							"the padding",
							Simp(Fwd(cech_complex.OverlapImageDef), Fwd(pairs.Fst), Fwd(pairs.Snd)),
							By(
								off,
								d.Have(
									"j is past n",
									"n < j",
									ByArith(off)),
								data[2].At(j)))
					})
			}))
		a.Show(
			"the preimage is a tuple of S whose image is u",
			Witness(a.TermAs[overlapTuple]("«preimage»")),
			By(
				tupleOfS,
				a.Have(
					"the image has the degree of u",
					"fst(overlap_image(Θ, «preimage»)) = fst(u)",
					Simp(Fwd(cech_complex.OverlapImageDef), Fwd(pairs.Fst)),
					By(data[0])),
				entriesOfImage,
				pairs.PairEta.At(u),
				pairs.PairEta.At(a.TermAs[overlapTuple]("overlap_image(Θ, «preimage»)"))))
	}),
})}

// overlapImageInverse — under an isomorphism of categories the image is a
// bijection of the tuples of S onto those of the image family: the chosen
// preimage of a tuple of the image family is a tuple of S that Θ carries
// back to it, and the preimage of the image of a tuple is the tuple.
var overlapImageInverse = overlapImageInverseThm{family.Add(registry.ProofEntry{
	Name: "overlapImageInverse",
	Key:  "prop_860f9d849d722f",
	Build: family.Theorem(Statement{
		Binders: "∀C C':category_ops(A, M). ∀Θ:functor_ops(A, M, A, M). ∀S:set(M). ∀n:num.",
		Hypotheses: []string{
			"isomorphism_of_categories(C, C', Θ)",
			"S ⊆ C.morphisms",
		},
		Conclusion: "(∀u:prod(num, num → prod(M, M)). " +
			"    u ∈ overlap_tuples(C', image(Θ.map, S), n) ⇒ " +
			"    «preimage»(u) ∈ overlap_tuples(C, S, n) ∧ " +
			"    overlap_image(Θ, «preimage»(u)) = u ∧ " +
			"    overlap_source(C', u) = Θ.obj(overlap_source(C, «preimage»(u)))) ∧ " +
			"(∀t:prod(num, num → prod(M, M)). " +
			"    t ∈ overlap_tuples(C, S, n) ⇒ " +
			"    overlap_image(Θ, t) ∈ overlap_tuples(C', image(Θ.map, S), n) ∧ " +
			"    «preimage»(overlap_image(Θ, t)) = t ∧ " +
			"    overlap_source(C', overlap_image(Θ, t)) = Θ.obj(overlap_source(C, t)))",
		Abbrev: Abbrev{
			{Name: "preimage", Text: "inverse_on(overlap_tuples(C, S, n), overlap_image(Θ))"},
		},
	}, func(
		a *Argument,
		C, CPrime *Expr[CategoryOps[A, M]],
		Θ *Expr[FunctorOps[A, M, A, M]],
		S *Expr[Set[M]],
		n *Expr[Nat],
		iso, inMorphisms Fact,
	) {
		functor := category.IsomorphismOfCategoriesFunctor.Read(iso)
		tuples := a.TermAs[Set[overlapTuple]]("overlap_tuples(C, S, n)")
		image := a.TermAs[Fun[overlapTuple, overlapTuple]]("overlap_image(Θ)")
		oneToOne := a.Have(
			"the image is one-to-one on the tuples of S",
			"injective_on(overlap_tuples(C, S, n), overlap_image(Θ))",
			By(
				category.IsomorphismOfCategoriesMorphisms.Read(iso),
				inMorphisms,
				overlapImageInjectiveOnTuples.At(C, Θ, S, n)))
		a.Show(
			"the image and its chosen preimage are inverse",
			SplitConj(
				Case(
					"a tuple of the image family has its preimage",
					Derive(func(c *Argument) {
						u := c.FixAs[overlapTuple]("u")
						guard := c.Assume()
						hit := c.Have(
							"u is the image of a tuple of S",
							"u ∈ image(overlap_image(Θ), overlap_tuples(C, S, n))",
							By(
								c.Have(
									"u is the image of a tuple of S",
									"∃t:prod(num, num → prod(M, M)). t ∈ overlap_tuples(C, S, n) ∧ overlap_image(Θ, t) = u",
									By(iso, inMorphisms, guard, overlapImageSurjective.At(C, CPrime, Θ, S, n, u))),
								set_basic.InImage.At(image, tuples, u)))
						back := c.Have(
							"the chosen preimage is a tuple of S that the image carries to u",
							"«preimage»(u) ∈ overlap_tuples(C, S, n) ∧ overlap_image(Θ, «preimage»(u)) = u",
							By(hit, functions.InverseOnIn.At(tuples, image, u), functions.InverseOnRight.At(tuples, image, u)))
						c.Show(
							"its object is carried to the object of u",
							By(
								back,
								functor,
								inMorphisms,
								cech_complex.FunctorOverlapTuples.At(C, CPrime, Θ, S, n, c.TermAs[overlapTuple]("«preimage»(u)"))))
					})),
				Case(
					"the preimage of the image of a tuple of S is the tuple",
					Derive(func(c *Argument) {
						t := c.FixAs[overlapTuple]("t")
						guard := c.Assume()
						c.Show(
							"the image is one-to-one on the tuples of S",
							By(
								guard,
								oneToOne,
								functor,
								inMorphisms,
								functions.InverseOnLeft.At(tuples, image, t),
								cech_complex.FunctorOverlapTuples.At(C, CPrime, Θ, S, n, t)))
					}))))
	}),
})}

// overlapImageRefine — the image under a functor one-to-one on morphisms
// commutes with refining: refining the image of a tuple of T through the
// images of the chosen factors is the image of the refined tuple.
var overlapImageRefine = overlapImageRefineThm{family.Add(registry.ProofEntry{
	Name: "overlapImageRefine",
	Key:  "prop_70fe597ea5bfe1e1",
	Build: family.Theorem(Statement{
		Binders: "∀C C':category_ops(A, M). " +
			"∀Θ:functor_ops(A, M, A, M). " +
			"∀S T:set(M). " +
			"∀ρ:(M → prod(M, M)). " +
			"∀n:num. " +
			"∀t:prod(num, num → prod(M, M)).",
		Hypotheses: []string{
			"functor(C, C', Θ)",
			"injective_on(C.morphisms, Θ.map)",
			"T ⊆ C.morphisms",
			"site_refinement(C, S, T, ρ)",
			"t ∈ overlap_tuples(C, T, n)",
		},
		Conclusion: "overlap_refine(C', «refinement image», overlap_image(Θ, t)) = " +
			"overlap_image(Θ, overlap_refine(C, ρ, t))",
		Abbrev: Abbrev{
			{Name: "refinement image", Text: "λh:M. " +
				"    (Θ.map(fst(ρ(inverse_on(C.morphisms, Θ.map, h)))), " +
				"        Θ.map(snd(ρ(inverse_on(C.morphisms, Θ.map, h)))))"},
			{Name: "member", Text: "λj:num. fst(snd(t, j))"},
			{Name: "leg", Text: "λj:num. snd(snd(t, j))"},
		},
	}, func(
		a *Argument,
		C, CPrime *Expr[CategoryOps[A, M]],
		Θ *Expr[FunctorOps[A, M, A, M]],
		S, T *Expr[Set[M]],
		ρ *Arrow[M, Prod[M, M]],
		n *Expr[Nat],
		t *Expr[overlapTuple],
		functor, oneToOne, inMorphisms, refinement, tuple Fact,
	) {
		type Entries = Fun[Nat, Prod[M, M]]
		data := a.Conjuncts(
			a.Unfolded(tuple, cech_complex.OverlapTuplesDef),
			"t has degree n",
			"its entries up to n",
			"its padding")
		factors := a.Unfolded(refinement, site.SiteRefinementDef)
		members := a.Unfolded(inMorphisms, set_basic.SubsetDef)
		push := a.TermAs[Fun[M, M]]("Θ.map")
		preserves := category.FunctorPreservesComposite.Read(functor).AsFact()
		fst := pairs.Fst.Inst(TypeBinder.BindA[Nat](), TypeBinder.BindB[Entries]())
		snd := pairs.Snd.Inst(TypeBinder.BindA[Nat](), TypeBinder.BindB[Entries]())
		left := a.TermAs[overlapTuple]("overlap_refine(C', «refinement image», overlap_image(Θ, t))")
		right := a.TermAs[overlapTuple]("overlap_image(Θ, overlap_refine(C, ρ, t))")
		degree := a.Have(
			"both have degree n",
			"fst(overlap_refine(C', «refinement image», overlap_image(Θ, t))) = n ∧ "+
				"fst(overlap_image(Θ, overlap_refine(C, ρ, t))) = n",
			Simp(Fwd(cech_refinement.OverlapRefineDef), Fwd(cech_complex.OverlapImageDef), Fwd(fst)),
			By(data[0]))
		entries := a.Have(
			"they have the same entries",
			"snd(overlap_refine(C', «refinement image», overlap_image(Θ, t))) = "+
				"snd(overlap_image(Θ, overlap_refine(C, ρ, t)))",
			Funext(),
			Derive(func(c *Argument) {
				j := c.FixAs[Nat]("j")
				c.Cases(c.Term("j ≤ n"))
				c.When(
					"up to n both are the images of the chosen factorization of the member",
					func(d *Argument, active Fact) {
						member := d.TermAs[M]("«member»(j)")
						leg := d.TermAs[M]("«leg»(j)")
						factor := d.TermAs[M]("snd(ρ(«member»(j)))")
						back := d.Have(
							"the preimage of the image of the member is the member",
							"inverse_on(C.morphisms, Θ.map, Θ.map(«member»(j))) = «member»(j)",
							By(
								active,
								oneToOne,
								data[1].At(j),
								members.At(member),
								functions.InverseOnLeft.At(d.TermAs[Set[M]]("C.morphisms"), push, member)))
						composite := d.Have(
							"Θ preserves the composite of the factor with the leg",
							"Θ.map(C.compose(snd(ρ(«member»(j))), «leg»(j))) = "+
								"C'.compose(Θ.map(snd(ρ(«member»(j)))), Θ.map(«leg»(j)))",
							By(active, data[1].At(j), factors.At(member), preserves.At(leg, factor)))
						within := d.Have(
							"j is active in t",
							"j ≤ fst(t)",
							ByArith(active, data[0]))
						d.Show(
							"read both entries",
							Simp(
								Fwd(cech_refinement.OverlapRefineDef),
								Fwd(cech_complex.OverlapImageDef),
								Fwd(fst),
								Fwd(snd),
								Fwd(pairs.Fst),
								Fwd(pairs.Snd)),
							By(within, back, composite))
					})
				c.Otherwise(
					"past n both are junk",
					func(d *Argument, off Fact) {
						past := d.Have(
							"j is past the degree of t",
							"¬(j ≤ fst(t))",
							ByArith(off, data[0]))
						d.Show(
							"the padding",
							Simp(Fwd(cech_refinement.OverlapRefineDef), Fwd(cech_complex.OverlapImageDef), Fwd(fst), Fwd(snd)),
							By(past))
					})
			}))
		a.Show(
			"a tuple is its degree and its entries",
			By(degree, entries, pairs.PairEta.At(left), pairs.PairEta.At(right)))
	}),
})}

// overlapImageComposite — on a tuple of a family of morphisms the image
// under a composite functor is the image of the image.
var overlapImageComposite = overlapImageCompositeThm{family.Add(registry.ProofEntry{
	Name: "overlapImageComposite",
	Key:  "prop_ca7ee59f0e066a4e",
	Build: family.Theorem(Statement{
		Binders: "∀C:category_ops(A, M). " +
			"∀Θ Θ':functor_ops(A, M, A, M). " +
			"∀S:set(M). " +
			"∀n:num. " +
			"∀t:prod(num, num → prod(M, M)).",
		Hypotheses: []string{
			"S ⊆ C.morphisms",
			"t ∈ overlap_tuples(C, S, n)",
		},
		Conclusion: "overlap_image(functor_compose(C, Θ', Θ), t) = overlap_image(Θ', overlap_image(Θ, t))",
	}, func(
		a *Argument,
		C *Expr[CategoryOps[A, M]],
		Θ, ΘPrime *Expr[FunctorOps[A, M, A, M]],
		S *Expr[Set[M]],
		n *Expr[Nat],
		t *Expr[overlapTuple],
		inMorphisms, tuple Fact,
	) {
		type Entries = Fun[Nat, Prod[M, M]]
		data := a.Conjuncts(
			a.Unfolded(tuple, cech_complex.OverlapTuplesDef),
			"t has degree n",
			"its entries up to n",
			"its padding")
		members := a.Unfolded(inMorphisms, set_basic.SubsetDef)
		values := a.Conjuncts(
			category.FunctorComposeApply.At(C, ΘPrime, Θ),
			"on objects the composite is Θ' after Θ",
			"on morphisms the composite is Θ' after Θ")[1]
		fst := pairs.Fst.Inst(TypeBinder.BindA[Nat](), TypeBinder.BindB[Entries]())
		snd := pairs.Snd.Inst(TypeBinder.BindA[Nat](), TypeBinder.BindB[Entries]())
		degree := a.Have(
			"both keep the degree of t",
			"fst(overlap_image(functor_compose(C, Θ', Θ), t)) = fst(overlap_image(Θ', overlap_image(Θ, t)))",
			Simp(Fwd(cech_complex.OverlapImageDef), Fwd(fst)),
			Basic())
		entries := a.Have(
			"they have the same entries",
			"snd(overlap_image(functor_compose(C, Θ', Θ), t)) = snd(overlap_image(Θ', overlap_image(Θ, t)))",
			Funext(),
			Derive(func(c *Argument) {
				j := c.FixAs[Nat]("j")
				c.Cases(c.Term("j ≤ fst(t)"))
				c.When(
					"up to the degree the composite is Θ' after Θ on both morphisms",
					func(d *Argument, active Fact) {
						f, g := d.TermAs[M]("fst(snd(t, j))"), d.TermAs[M]("snd(snd(t, j))")
						within := d.Have(
							"j is at most n",
							"j ≤ n",
							ByArith(data[0], active))
						morphisms := d.Have(
							"the two morphisms of the entry are morphisms of C",
							"fst(snd(t, j)) ∈ C.morphisms ∧ snd(snd(t, j)) ∈ C.morphisms",
							By(within, data[1].At(j), members.At(f)))
						d.Show(
							"read both entries",
							Simp(Fwd(cech_complex.OverlapImageDef), Fwd(fst), Fwd(snd), Fwd(pairs.Fst), Fwd(pairs.Snd)),
							By(active, morphisms, values.At(f), values.At(g)))
					})
				c.Otherwise(
					"past the degree both are junk",
					func(d *Argument, off Fact) {
						d.Show(
							"the padding",
							Simp(Fwd(cech_complex.OverlapImageDef), Fwd(fst), Fwd(snd)),
							By(off))
					})
			}))
		a.Show(
			"a tuple is its degree and its entries",
			By(
				Normalized,
				degree,
				entries,
				pairs.PairEta.At(a.TermAs[overlapTuple]("overlap_image(functor_compose(C, Θ', Θ), t)")),
				pairs.PairEta.At(a.TermAs[overlapTuple]("overlap_image(Θ', overlap_image(Θ, t))"))))
	}),
})}

// overlapImageDecomposition — an isomorphism of categories carries an
// overlap decomposition of the tuples of S to one of the tuples of the
// image family: the image of a factorization through a component is one
// through its image, and a factorization through the image of a
// component is the image of one, since the image is one-to-one on tuples
// and on objects.
var overlapImageDecomposition = overlapImageDecompositionThm{family.Add(registry.ProofEntry{
	Name: "overlapImageDecomposition",
	Key:  "prop_91c1aa71d3d6fb7e",
	Build: family.Theorem(Statement{
		Binders: "∀C C':category_ops(A, M). " +
			"∀Θ:functor_ops(A, M, A, M). " +
			"∀S:set(M). " +
			"∀n:num. " +
			"∀N:set(prod(num, num → prod(M, M))).",
		Hypotheses: []string{
			"isomorphism_of_categories(C, C', Θ)",
			"S ⊆ C.morphisms",
			"overlap_decomposition(C, S, n, N)",
		},
		Conclusion: "overlap_decomposition(C', image(Θ.map, S), n, image(overlap_image(Θ), N))",
		Abbrev: Abbrev{
			{Name: "legs", Text: "λt:prod(num, num → prod(M, M)). λc:prod(num, num → prod(M, M)). λk:M. " +
				"    k ∈ C.morphisms ∧ " +
				"    C.source(k) = overlap_source(C, t) ∧ " +
				"    C.target(k) = overlap_source(C, c) ∧ " +
				"    t = overlap_pull(C, c, k)"},
			{Name: "image legs", Text: "λt:prod(num, num → prod(M, M)). " +
				"λc:prod(num, num → prod(M, M)). " +
				"λk:M. " +
				"    k ∈ C'.morphisms ∧ " +
				"    C'.source(k) = overlap_source(C', t) ∧ " +
				"    C'.target(k) = overlap_source(C', c) ∧ " +
				"    t = overlap_pull(C', c, k)"},
		},
	}, func(
		a *Argument,
		C, CPrime *Expr[CategoryOps[A, M]],
		Θ *Expr[FunctorOps[A, M, A, M]],
		S *Expr[Set[M]],
		n *Expr[Nat],
		N *Expr[Set[overlapTuple]],
		iso, inMorphisms, decomposition Fact,
	) {
		functor := category.IsomorphismOfCategoriesFunctor.Read(iso)
		category0 := category.FunctorSourceCategory.Read(functor)
		parts := a.Conjuncts(
			a.Unfolded(decomposition, cech_complex.OverlapDecompositionDef),
			"N consists of tuples of S",
			"each tuple factors uniquely through N")
		components := a.Unfolded(parts[0], set_basic.SubsetDef)
		image := a.TermAs[Fun[overlapTuple, overlapTuple]]("overlap_image(Θ)")
		sameObject := a.Unfolded(
			category.IsomorphismOfCategoriesObjects.Read(iso), functions.InjectiveOnDef)
		sameTuple := a.Unfolded(
			a.Have(
				"the image is one-to-one on the tuples of S",
				"injective_on(overlap_tuples(C, S, n), overlap_image(Θ))",
				By(
					category.IsomorphismOfCategoriesMorphisms.Read(iso),
					inMorphisms,
					overlapImageInjectiveOnTuples.At(C, Θ, S, n))),
			functions.InjectiveOnDef)
		tuples := a.Have(
			"the image of a tuple of S is a tuple of the image family over the image of its object",
			Statement{
				Binders: "∀t:prod(num, num → prod(M, M)).",
				Hypotheses: []string{
					"t ∈ overlap_tuples(C, S, n)",
				},
				Conclusion: "overlap_image(Θ, t) ∈ overlap_tuples(C', image(Θ.map, S), n) ∧ " +
					"overlap_source(C', overlap_image(Θ, t)) = Θ.obj(overlap_source(C, t))",
			},
			Derive(func(c *Argument) {
				t := c.FixAs[overlapTuple]("t")
				c.Show(
					"the image of t",
					By(functor, inMorphisms, c.Assume(), cech_complex.FunctorOverlapTuples.At(C, CPrime, Θ, S, n, t)))
			}))
		forward := a.Have(
			"Θ carries a factorization through a component to one through its image",
			Statement{
				Binders: "∀t c:prod(num, num → prod(M, M)). ∀k:M.",
				Hypotheses: []string{
					"t ∈ overlap_tuples(C, S, n)",
					"c ∈ overlap_tuples(C, S, n)",
					"«legs»(t, c, k)",
				},
				Conclusion: "«image legs»(overlap_image(Θ, t), overlap_image(Θ, c), Θ.map(k))",
			},
			Derive(func(e *Argument) {
				t, c, k := e.FixAs[overlapTuple]("t"), e.FixAs[overlapTuple]("c"), e.FixAs[M]("k")
				e.Show(
					"Θ carries the ends of k and commutes with pulling back",
					By(
						functor,
						e.Assume(),
						tuples.At(t),
						tuples.At(c),
						category.FunctorMapEnds.Read(functor).AsFact().At(k),
						cech_complex.OverlapImagePull.At(C, CPrime, Θ, S, n, c, k)))
			}))
		backward := a.Have(
			"a factorization of images through the image of a morphism is the image of one",
			Statement{
				Binders: "∀t c:prod(num, num → prod(M, M)). ∀k:M.",
				Hypotheses: []string{
					"t ∈ overlap_tuples(C, S, n)",
					"c ∈ overlap_tuples(C, S, n)",
					"k ∈ C.morphisms",
					"«image legs»(overlap_image(Θ, t), overlap_image(Θ, c), Θ.map(k))",
				},
				Conclusion: "«legs»(t, c, k)",
			},
			Derive(func(e *Argument) {
				t, c, k := e.FixAs[overlapTuple]("t"), e.FixAs[overlapTuple]("c"), e.FixAs[M]("k")
				guard := e.Assume()
				ends := e.Have(
					"Θ is one-to-one on objects, so k runs from the object of t to that of c",
					"C.source(k) = overlap_source(C, t) ∧ C.target(k) = overlap_source(C, c)",
					By(
						guard,
						category0,
						tuples.At(t),
						tuples.At(c),
						category.MorphismEnds.Read(category0).AsFact().At(k),
						category.FunctorMapEnds.Read(functor).AsFact().At(k),
						cech_complex.OverlapSourceObject.At(C, S, n, t),
						cech_complex.OverlapSourceObject.At(C, S, n, c),
						sameObject.At(e.TermAs[A]("C.source(k)"), e.TermAs[A]("overlap_source(C, t)")),
						sameObject.At(e.TermAs[A]("C.target(k)"), e.TermAs[A]("overlap_source(C, c)"))))
				pulled := e.TermAs[overlapTuple]("overlap_pull(C, c, k)")
				inside := e.Have(
					"the pullback of c along k is a tuple of S",
					"overlap_pull(C, c, k) ∈ overlap_tuples(C, S, n)",
					By(category0, inMorphisms, guard, ends, cech_complex.OverlapPullTuple.At(C, S, n, c, k)))
				same := e.Have(
					"it has the image of t",
					"overlap_image(Θ, t) = overlap_image(Θ, overlap_pull(C, c, k))",
					By(functor, guard, ends, cech_complex.OverlapImagePull.At(C, CPrime, Θ, S, n, c, k)))
				e.Show(
					"the image is one-to-one on the tuples of S",
					By(guard, ends, inside, same, sameTuple.At(t, pulled)))
			}))
		a.Show(
			"the images of the components decompose the tuples of the image family",
			Simp(Fwd(cech_complex.OverlapDecompositionDef)),
			SplitConj(
				Case(
					"the images of the components are tuples of the image family",
					Simp(Fwd(set_basic.SubsetDef)),
					Derive(func(d *Argument) {
						t := d.FixAs[overlapTuple]("t")
						c, from := d.ObtainAs[overlapTuple](
							"t is the image of a component c",
							"∃c:prod(num, num → prod(M, M)). c ∈ N ∧ overlap_image(Θ, c) = t",
							By(Normalized, d.Assume(), set_basic.InImage.At(image, N, t)))
						d.Show(
							"the image of a component",
							By(Normalized, from, components.At(c), tuples.At(c)))
					})),
				Case(
					"a tuple of the image family factors uniquely through the image of a component",
					Derive(func(e *Argument) {
						u := e.FixAs[overlapTuple]("u")
						guard := e.Assume()
						t, from := e.ObtainAs[overlapTuple](
							"u is the image of a tuple t of S",
							"∃t:prod(num, num → prod(M, M)). t ∈ overlap_tuples(C, S, n) ∧ overlap_image(Θ, t) = u",
							By(iso, inMorphisms, guard, overlapImageSurjective.At(C, CPrime, Θ, S, n, u)))
						c, k, factor := e.Obtain2As[overlapTuple, M](
							"t factors uniquely through a component c along k",
							"∃c:prod(num, num → prod(M, M)). ∃k:M. "+
								"    c ∈ N ∧ "+
								"    «legs»(t, c, k) ∧ "+
								"    (∀d:prod(num, num → prod(M, M)). ∀l:M. d ∈ N ∧ «legs»(t, d, l) ⇒ d = c ∧ l = k)",
							By(from, parts[1].At(t)))
						legs := e.Have(
							"u factors through the image of c along the image of k",
							"«image legs»(u, overlap_image(Θ, c), Θ.map(k))",
							By(from, factor, components.At(c), forward.At(t, c, k)))
						member := e.Have(
							"the image of c is an image of a component",
							"overlap_image(Θ, c) ∈ image(overlap_image(Θ), N)",
							By(factor, set_basic.InImage.At(image, N, e.TermAs[overlapTuple]("overlap_image(Θ, c)"))))
						unique := e.Have(
							"any factorization of u through the image of a component is that one",
							Statement{
								Binders: "∀y:prod(num, num → prod(M, M)). ∀b:M.",
								Hypotheses: []string{
									"y ∈ image(overlap_image(Θ), N)",
									"«image legs»(u, y, b)",
								},
								Conclusion: "y = overlap_image(Θ, c) ∧ b = Θ.map(k)",
							},
							Derive(func(d *Argument) {
								y, b := d.FixAs[overlapTuple]("y"), d.FixAs[M]("b")
								candidate := d.Assume()
								z, component := d.ObtainAs[overlapTuple](
									"y is the image of a component z",
									"∃z:prod(num, num → prod(M, M)). z ∈ N ∧ overlap_image(Θ, z) = y",
									By(Normalized, candidate, set_basic.InImage.At(image, N, y)))
								l, morphism := d.ObtainAs[M](
									"b is the image of a morphism l of C",
									"∃l:M. l ∈ C.morphisms ∧ Θ.map(l) = b",
									By(
										Normalized,
										candidate,
										category.IsomorphismOfCategoriesMorphismsOnto.Read(iso),
										set_basic.InImage.At(d.TermAs[Fun[M, M]]("Θ.map"), d.TermAs[Set[M]]("C.morphisms"), b)))
								reflected := d.Have(
									"t factors through z along l",
									"«legs»(t, z, l)",
									By(Normalized, from, candidate, component, morphism, components.At(z), backward.At(t, z, l)))
								d.Show(
									"the factorization of t is unique",
									By(Normalized, component, morphism, reflected, factor))
							}))
						e.Take(e.TermAs[overlapTuple]("overlap_image(Θ, c)"))
						e.Take(e.TermAs[M]("Θ.map(k)"))
						e.Show(
							"the image factorization",
							By(member, legs, unique))
					}))))
	}),
})}

// TransportTargetDecomposableCoverage — a site isomorphic to one with a
// decomposable coverage has one: its covering families are a coverage,
// and the image of a decomposition of the tuples of a covering family of
// U decomposes the tuples of its image, a covering family of the image
// of U.
var TransportTargetDecomposableCoverage = transportTargetDecomposableCoverageThm{family.Add(registry.ProofEntry{
	Name: "TransportTargetDecomposableCoverage",
	Key:  "prop_57b0f30f84d0af5c",
	Build: family.Theorem(Statement{
		Binders: "∀C:category_ops(A, M). " +
			"∀J:(A → set(set(M))). " +
			"∀C':category_ops(A, M). " +
			"∀J':(A → set(set(M))). " +
			"∀Θ:functor_ops(A, M, A, M).",
		Hypotheses: []string{
			"decomposable_coverage(C, J)",
			"isomorphism_of_sites(C, J, C', J', Θ)",
		},
		Conclusion: "decomposable_coverage(C', J')",
	}, func(
		a *Argument,
		C *Expr[CategoryOps[A, M]],
		J *Arrow2[A, Set[M], Bool],
		CPrime *Expr[CategoryOps[A, M]],
		JPrime *Arrow2[A, Set[M], Bool],
		Θ *Expr[FunctorOps[A, M, A, M]],
		decomposable, sites Fact,
	) {
		parts := a.Conjuncts(
			a.Unfolded(decomposable, cech_complex.DecomposableCoverageDef),
			"J is a coverage",
			"the tuples of its covering families decompose")
		iso := Read(site_isomorphism.IsomorphismOfSitesCategories, sites)
		a.Show(
			"J' is a coverage whose covering families have decompositions",
			Simp(Fwd(cech_complex.DecomposableCoverageDef)),
			SplitConj(
				Case(
					"J' is a coverage",
					By(parts[0], sites, site_isomorphism.IsomorphismOfSitesCoverage.At(C, J, CPrime, JPrime, Θ))),
				Case(
					"the tuples of a covering family of J' decompose",
					Derive(func(e *Argument) {
						V, T, n := e.FixAs[A]("U"), e.FixAs[Set[M]]("S"), e.FixAs[Nat]("p")
						guard := e.Assume()
						U, object := e.ObtainAs[A](
							"U is the image of an object W of C",
							"∃W:A. W ∈ C.objects ∧ Θ.obj(W) = U",
							By(
								Normalized,
								guard,
								category.IsomorphismOfCategoriesObjectsOnto.Read(iso),
								set_basic.InImage.At(
									e.TermAs[Fun[A, A]]("Θ.obj"), e.TermAs[Set[A]]("C.objects"), V)))
						covers := e.Conjuncts(
							GroupPremises(
								parts[0],
								sites,
								object,
								site_isomorphism.IsomorphismOfSitesCoverImages.At(C, J, CPrime, JPrime, Θ, U)),
							"the image of a covering family of W covers the image of W",
							"a covering family of the image of W is the image of one of W")
						S, preimage := e.ObtainAs[Set[M]](
							"S is the image of a covering family Y of W",
							"∃Y:set(M). Y ∈ J(W) ∧ S = image(Θ.map, Y)",
							By(guard, object, covers[1].At(T)))
						N, decomposition := e.ObtainAs[Set[overlapTuple]](
							"the tuples of Y have a decomposition N",
							"∃N:set(prod(num, num → prod(M, M))). overlap_decomposition(C, Y, p, N)",
							By(object, preimage, parts[1].At(U, S, n)))
						e.Take(e.TermAs[Set[overlapTuple]]("image(overlap_image(Θ), N)"))
						e.Show(
							"the image of N decomposes the tuples of S",
							By(
								Normalized,
								iso,
								preimage,
								covers[0].At(S),
								decomposition,
								overlapImageDecomposition.At(C, CPrime, Θ, S, n, N)))
					}))))
	}),
})}
