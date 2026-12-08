// refinement_equivalence.go — refinements of families of morphisms
// and the Čech complexes they connect. A tuple of the refining family
// read through a refinement is a tuple of the refined family over the
// same object, and the identity refinement reads every tuple as
// itself; refinements compose, and pulling back along a composite is
// pulling back twice; pulling back along the identity refinement is
// the identity on cochains. Two families that refine each other then
// have homotopy-equivalent Čech complexes.

package cech_refinement

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/chain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/category/category"
	"github.com/euc-ai/xugo/library/proofs/category/site/cech/cech_complex"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// OverlapRefineTuple — a tuple of S read through a refinement ρ of T by
// S is a tuple of T of the same degree, over the same object: each entry
// (f, g) becomes (f', k ∘ g) for ρ(f) = (f', k), and f' ∘ (k ∘ g) is
// f ∘ g by associativity.
var OverlapRefineTuple = overlapRefineTupleThm{family.Add(registry.ProofEntry{
	Name: "OverlapRefineTuple",
	Key:  "prop_62af5d7c60651fd1",
	Build: family.Theorem(Statement{
		Binders: "∀C:category_ops(A, M). " +
			"∀S T:set(M). " +
			"∀ρ:(M → prod(M, M)). " +
			"∀p:num. " +
			"∀u:prod(num, num → prod(M, M)).",
		Hypotheses: []string{
			"category(C)",
			"T ⊆ C.morphisms",
			"site_refinement(C, T, S, ρ)",
			"u ∈ overlap_tuples(C, S, p)",
		},
		Conclusion: "overlap_refine(C, ρ, u) ∈ overlap_tuples(C, T, p) ∧ " +
			"overlap_source(C, overlap_refine(C, ρ, u)) = overlap_source(C, u)",
		Abbrev: Abbrev{
			{Name: "member", Text: "λj:num. fst(snd(u, j))"},
			{Name: "leg", Text: "λj:num. snd(snd(u, j))"},
		},
	}, func(
		a *Argument,
		C *Expr[CategoryOps[A, M]],
		S, T *Expr[Set[M]],
		ρ *Arrow[M, Prod[M, M]],
		p *Expr[Nat],
		u *Expr[overlapTuple],
		given Fact,
	) {
		assumptions := a.Conjuncts(
			given,
			"the category",
			"T consists of morphisms",
			"ρ refines T by S",
			"the tuple")
		parts := a.Conjuncts(
			a.Unfolded(assumptions[3], cech_complex.OverlapTuplesDef),
			"the degree is p",
			"the entries up to p",
			"the entries past p are junk")
		refines := a.Unfolded(assumptions[2], site.SiteRefinementDef)
		zeroInside := a.Have(
			"zero is a valid index",
			"0 ≤ p",
			ByArith())
		legLaws := a.Have(
			"each new leg is a morphism into its new member, "+
				"from the tuple's object, with the tuple's composite",
			Statement{
				Binders: "∀j:num.",
				Hypotheses: []string{
					"j ≤ p",
				},
				Conclusion: "fst(ρ(«member»(j))) ∈ T ∧ " +
					"C.compose(snd(ρ(«member»(j))), «leg»(j)) ∈ C.morphisms ∧ " +
					"C.target(C.compose(snd(ρ(«member»(j))), «leg»(j))) = C.source(fst(ρ(«member»(j)))) ∧ " +
					"C.source(C.compose(snd(ρ(«member»(j))), «leg»(j))) = C.source(«leg»(0)) ∧ " +
					"C.compose(fst(ρ(«member»(j))), C.compose(snd(ρ(«member»(j))), «leg»(j))) = " +
					"C.compose(«member»(0), «leg»(0))",
			},
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				inside := b.Assume()
				f, g := b.TermAs[M]("«member»(j)"), b.TermAs[M]("«leg»(j)")
				f2, k := b.TermAs[M]("fst(ρ(«member»(j)))"), b.TermAs[M]("snd(ρ(«member»(j)))")
				b.Show(
					"compose the leg with the refining morphism and reassociate",
					By(
						inside,
						parts[1].At(j),
						refines.At(f),
						assumptions[1],
						set_basic.SubsetDef,
						category.CompositeMorphism.Read(assumptions[0]).AsFact().At(g, k),
						category.Assoc.Read(assumptions[0]).AsFact().At(g, k, f2)))
			}))
		reads := a.Have(
			"up to p the refined entries are the new members and the new legs",
			Statement{
				Binders: "∀j:num.",
				Hypotheses: []string{
					"j ≤ p",
				},
				Conclusion: "snd(overlap_refine(C, ρ, u), j) = " +
					"(fst(ρ(«member»(j))), C.compose(snd(ρ(«member»(j))), «leg»(j)))",
			},
			Derive(func(b *Argument) {
				b.FixAs[Nat]("j")
				b.Show(
					"an entry up to the degree is read through ρ",
					Simp(Fwd(OverlapRefineDef), Fwd(pairs.Snd)),
					ByArith(b.Assume(), parts[0]))
			}))
		entries := a.Have(
			"up to p the refined entries satisfy the conditions of a tuple of T",
			Statement{
				Binders: "∀j:num.",
				Hypotheses: []string{
					"j ≤ p",
				},
				Conclusion: "fst(snd(overlap_refine(C, ρ, u), j)) ∈ T ∧ " +
					"snd(snd(overlap_refine(C, ρ, u), j)) ∈ C.morphisms ∧ " +
					"C.target(snd(snd(overlap_refine(C, ρ, u), j))) = " +
					"C.source(fst(snd(overlap_refine(C, ρ, u), j))) ∧ " +
					"C.source(snd(snd(overlap_refine(C, ρ, u), j))) = " +
					"C.source(snd(snd(overlap_refine(C, ρ, u), 0))) ∧ " +
					"C.compose(fst(snd(overlap_refine(C, ρ, u), j)), snd(snd(overlap_refine(C, ρ, u), j))) = " +
					"C.compose(fst(snd(overlap_refine(C, ρ, u), 0)), snd(snd(overlap_refine(C, ρ, u), 0)))",
			},
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				zero := b.Ctx().Nat(0)
				b.Show(
					"read the entries at j and at 0 through ρ",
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
			"past p the refined entries are junk",
			"∀j:num. p < j ⇒ snd(overlap_refine(C, ρ, u), j) = junk",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("j")
				b.Show(
					"an entry past the degree is junk",
					Simp(Fwd(OverlapRefineDef), Fwd(pairs.Snd)),
					ByArith(parts[0]))
			}))
		degree := a.Have(
			"the refined tuple keeps the degree",
			"fst(overlap_refine(C, ρ, u)) = p",
			Simp(Fwd(OverlapRefineDef), Fwd(pairs.Fst)),
			By(parts[0]))
		zero := a.Ctx().Nat(0)
		a.Show(
			"the refined tuple is a tuple of T over the object of the first leg",
			SplitConj(
				Case(
					"it is a tuple of T of degree p",
					By(
						degree,
						entries,
						tail,
						cech_complex.InOverlapTuples.At(C, T, p, a.TermAs[overlapTuple]("overlap_refine(C, ρ, u)")))),
				Case(
					"its first new leg starts where the first leg does",
					By(zeroInside, reads.At(zero), legLaws.At(zero), cech_complex.OverlapSourceDef, pairs.Snd))))
	}),
})}

// OverlapRefineIdentity — the identity refinement, which refines each
// member by the identity of its source, reads every tuple as itself: the
// identity is a left unit for each leg.
var OverlapRefineIdentity = overlapRefineIdentityThm{family.Add(registry.ProofEntry{
	Name: "OverlapRefineIdentity",
	Key:  "prop_cc2df5b011102f6e",
	Build: family.Theorem(Statement{
		Binders: "∀C:category_ops(A, M). ∀S:set(M). ∀p:num. ∀u:prod(num, num → prod(M, M)).",
		Hypotheses: []string{
			"category(C)",
			"u ∈ overlap_tuples(C, S, p)",
		},
		Conclusion: "overlap_refine(C, «identity refinement», u) = u",
		Abbrev: Abbrev{
			{Name: "refined", Text: "overlap_refine(C, «identity refinement», u)"},
		},
	}, func(
		a *Argument,
		C *Expr[CategoryOps[A, M]],
		S *Expr[Set[M]],
		p *Expr[Nat],
		u *Expr[overlapTuple],
		given Fact,
	) {
		assumptions := a.Conjuncts(
			given,
			"the category",
			"the tuple")
		parts := a.Conjuncts(
			a.Unfolded(assumptions[1], cech_complex.OverlapTuplesDef),
			"the degree is p",
			"the entries up to p",
			"the entries past p are junk")
		entries := a.Have(
			"the entries are unchanged",
			"snd(«refined») = snd(u)",
			Simp(Fwd(OverlapRefineDef), Fwd(pairs.Snd)),
			Funext(),
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				b.Cases(b.Term("j ≤ p"))
				b.When(
					"an entry up to the degree",
					func(c *Argument, bound Fact) {
						c.Show(
							"the identity of the member's source is a left unit for the leg",
							ByArith(
								bound,
								parts[0],
								parts[1].At(j),
								category.LeftUnit.Read(assumptions[0]).AsFact().At(c.TermAs[M]("snd(snd(u, j))")),
								pairs.PairEta,
								pairs.Fst))
					})
				b.Otherwise(
					"an entry past the degree",
					func(c *Argument, tail Fact) {
						c.Show(
							"both entries are junk",
							ByArith(tail, parts[0], parts[2].At(j)))
					})
			}))
		degree := a.Have(
			"the degree is unchanged",
			"fst(«refined») = fst(u)",
			Simp(Fwd(OverlapRefineDef), Fwd(pairs.Fst)),
			Refl())
		a.Show(
			"a pair is its two coordinates",
			By(entries, degree, pairs.PairEta.At(u), pairs.PairEta.At(a.TermAs[overlapTuple]("«refined»"))))
	}),
})}

// OverlapImageRefineCollapse — reading a tuple of S through a refinement
// ρ does not change its image under a functor Θ that sends each member
// of S and the member ρ names for it to one morphism, and the morphism ρ
// names between them to an identity: Θ(k ∘ g) = Θ(k) ∘ Θ(g) = Θ(g).
var OverlapImageRefineCollapse = overlapImageRefineCollapseThm{family.Add(registry.ProofEntry{
	Name: "OverlapImageRefineCollapse",
	Key:  "prop_7a055d1bbdc6d8ac",
	Build: family.Theorem(Statement{
		Binders: "∀C:category_ops(A, M). " +
			"∀D:category_ops(B, N). " +
			"∀Θ:functor_ops(A, M, B, N). " +
			"∀S T:set(M). " +
			"∀ρ:(M → prod(M, M)). " +
			"∀p:num. " +
			"∀u:prod(num, num → prod(M, M)).",
		Hypotheses: []string{
			"functor(C, D, Θ)",
			"site_refinement(C, T, S, ρ)",
			"∀a:M. a ∈ S ⇒ Θ.map(fst(ρ(a))) = Θ.map(a) ∧ Θ.map(snd(ρ(a))) = D.identity(Θ.obj(C.source(a)))",
			"u ∈ overlap_tuples(C, S, p)",
		},
		Conclusion: "overlap_image(Θ, overlap_refine(C, ρ, u)) = overlap_image(Θ, u)",
		Abbrev: Abbrev{
			{Name: "member", Text: "λj:num. fst(snd(u, j))"},
			{Name: "leg", Text: "λj:num. snd(snd(u, j))"},
		},
	}, func(
		a *Argument,
		C *Expr[CategoryOps[A, M]],
		D *Expr[CategoryOps[B, N]],
		Θ *Expr[FunctorOps[A, M, B, N]],
		S, T *Expr[Set[M]],
		ρ *Arrow[M, Prod[M, M]],
		p *Expr[Nat],
		u *Expr[overlapTuple],
		given Fact,
	) {
		assumptions := a.Conjuncts(
			given,
			"Θ is a functor",
			"ρ refines T by S",
			"Θ collapses ρ on S",
			"the tuple")
		parts := a.Conjuncts(
			a.Unfolded(assumptions[3], cech_complex.OverlapTuplesDef),
			"the degree is p",
			"the entries up to p",
			"the entries past p are junk")
		refines := a.Unfolded(assumptions[1], site.SiteRefinementDef)
		collapsed := a.Have(
			"Θ sends each entry read through ρ to the image of the entry",
			Statement{
				Binders: "∀j:num.",
				Hypotheses: []string{
					"j ≤ p",
				},
				Conclusion: "Θ.map(fst(ρ(«member»(j)))) = Θ.map(«member»(j)) ∧ " +
					"Θ.map(C.compose(snd(ρ(«member»(j))), «leg»(j))) = Θ.map(«leg»(j))",
			},
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				inside := b.Assume()
				f, g := b.TermAs[M]("«member»(j)"), b.TermAs[M]("«leg»(j)")
				k := b.TermAs[M]("snd(ρ(«member»(j)))")
				entry := b.Have(
					"the entry is a member of S and a morphism into its source",
					"«member»(j) ∈ S ∧ «leg»(j) ∈ C.morphisms ∧ C.target(«leg»(j)) = C.source(«member»(j))",
					By(inside, parts[1].At(j)))
				refined := b.Have(
					"ρ refines the member by a morphism from its source that Θ sends to an identity",
					"snd(ρ(«member»(j))) ∈ C.morphisms ∧ "+
						"C.target(«leg»(j)) = C.source(snd(ρ(«member»(j)))) ∧ "+
						"Θ.map(fst(ρ(«member»(j)))) = Θ.map(«member»(j)) ∧ "+
						"Θ.map(snd(ρ(«member»(j)))) = D.identity(Θ.obj(C.target(«leg»(j))))",
					By(entry, assumptions[2].At(f), refines.At(f)))
				b.Show(
					"Θ keeps the composite, and the identity is a left unit in D",
					By(
						entry,
						refined,
						assumptions[0],
						category.FunctorPreservesComposite.At(C, D, Θ, g, k),
						category.FunctorMapEnds.At(C, D, Θ, g),
						category.LeftUnit.Read(category.FunctorTargetCategory.Read(assumptions[0])).AsFact().
							At(b.TermAs[N]("Θ.map(«leg»(j))"))))
			}))
		a.Show(
			"the two images agree entry by entry",
			Simp(
				Fwd(cech_complex.OverlapImageDef),
				Fwd(OverlapRefineDef),
				Fwd(pairs.Fst),
				Fwd(pairs.Snd),
				Fwd(pairs.PairEq)),
			SplitConj(
				Case(
					"the degree is kept",
					Refl()),
				Case(
					"each entry is kept",
					Funext(),
					Derive(func(b *Argument) {
						j := b.FixAs[Nat]("j")
						b.Cases(b.Term("j ≤ p"))
						b.When(
							"an entry up to the degree",
							func(c *Argument, bound Fact) {
								c.Show(
									"its image is the image of the entry",
									parts[0].Rw(),
									CondRewrite(),
									By(collapsed.At(j), bound, pairs.Fst, pairs.Snd))
							})
						b.Otherwise(
							"an entry past the degree",
							func(c *Argument, tail Fact) {
								c.Show(
									"both images are junk",
									ByArith(tail, parts[0]))
							})
					}))))
	}),
})}

// OverlapRefineCompose — reading a tuple of S″ through a refinement ρ'
// of S' by S″ and then through a refinement ρ of S by S' is reading it
// through the composite refinement, which refines h by the member ρ names
// for the member ρ' names, and by the composite of the two refining
// morphisms: k ∘ (k' ∘ g) = (k ∘ k') ∘ g.
var OverlapRefineCompose = overlapRefineComposeThm{family.Add(registry.ProofEntry{
	Name: "OverlapRefineCompose",
	Key:  "prop_e6f2ebe227bcb3c3",
	Build: family.Theorem(Statement{
		Binders: "∀C:category_ops(A, M). " +
			"∀S S' S'':set(M). " +
			"∀ρ ρ':(M → prod(M, M)). " +
			"∀p:num. " +
			"∀u:prod(num, num → prod(M, M)).",
		Hypotheses: []string{
			"category(C)",
			"site_refinement(C, S, S', ρ)",
			"site_refinement(C, S', S'', ρ')",
			"u ∈ overlap_tuples(C, S'', p)",
		},
		Conclusion: "overlap_refine(C, ρ, overlap_refine(C, ρ', u)) = overlap_refine(C, «composite», u)",
		Abbrev: Abbrev{
			{Name: "composite", Text: "λh:M. (fst(ρ(fst(ρ'(h)))), C.compose(snd(ρ(fst(ρ'(h)))), snd(ρ'(h))))"},
			{Name: "member", Text: "λj:num. fst(snd(u, j))"},
			{Name: "leg", Text: "λj:num. snd(snd(u, j))"},
		},
	}, func(
		a *Argument,
		C *Expr[CategoryOps[A, M]],
		S, SPrime, SDoublePrime *Expr[Set[M]],
		ρ, ρPrime *Arrow[M, Prod[M, M]],
		p *Expr[Nat],
		u *Expr[overlapTuple],
		given Fact,
	) {
		assumptions := a.Conjuncts(
			given,
			"the category",
			"ρ refines S by S'",
			"ρ' refines S' by S''",
			"the tuple")
		parts := a.Conjuncts(
			a.Unfolded(assumptions[3], cech_complex.OverlapTuplesDef),
			"the degree is p",
			"the entries up to p",
			"the entries past p are junk")
		outer := a.Unfolded(assumptions[1], site.SiteRefinementDef)
		inner := a.Unfolded(assumptions[2], site.SiteRefinementDef)
		a.Show(
			"the two readings agree entry by entry",
			Simp(Fwd(OverlapRefineDef), Fwd(pairs.PairEq), Fwd(pairs.Fst), Fwd(pairs.Snd)),
			SplitConj(
				Case(
					"the degree is kept",
					Refl()),
				Case(
					"each entry is read the same way",
					Funext(),
					Derive(func(b *Argument) {
						j := b.FixAs[Nat]("j")
						b.Cases(b.Term("j ≤ p"))
						b.When(
							"an entry up to the degree",
							func(c *Argument, bound Fact) {
								f, g := c.TermAs[M]("«member»(j)"), c.TermAs[M]("«leg»(j)")
								f1, k1 := c.TermAs[M]("fst(ρ'(«member»(j)))"), c.TermAs[M]("snd(ρ'(«member»(j)))")
								k2 := c.TermAs[M]("snd(ρ(fst(ρ'(«member»(j)))))")
								entry := c.Have(
									"the entry is a member of S'' and a morphism into its source",
									"«member»(j) ∈ S'' ∧ «leg»(j) ∈ C.morphisms ∧ C.target(«leg»(j)) = C.source(«member»(j))",
									By(bound, parts[1].At(j)))
								legs := c.Have(
									"the two refining morphisms compose after the leg",
									"snd(ρ'(«member»(j))) ∈ C.morphisms ∧ "+
										"C.target(«leg»(j)) = C.source(snd(ρ'(«member»(j)))) ∧ "+
										"snd(ρ(fst(ρ'(«member»(j))))) ∈ C.morphisms ∧ "+
										"C.target(snd(ρ'(«member»(j)))) = C.source(snd(ρ(fst(ρ'(«member»(j))))))",
									By(entry, inner.At(f), outer.At(f1)))
								c.Show(
									"composition associates",
									parts[0].Rw(),
									CondRewrite(),
									By(entry, legs, category.Assoc.Read(assumptions[0]).AsFact().At(g, k1, k2), pairs.Fst, pairs.Snd))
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

// CechIdentityRefinement — the identity refinement refines a family of
// morphisms by itself, and pulling a cochain back along it gives the
// cochain back: at a tuple the tuple is read as itself
// (OverlapRefineIdentity), and off the tuples a cochain is already the
// coordinate zero.
var CechIdentityRefinement = cechIdentityRefinementThm{family.Add(registry.ProofEntry{
	Name: "CechIdentityRefinement",
	Key:  "prop_9408f4f742533a86",
	Build: family.Theorem(Statement{
		Binders: "∀C:category_ops(A, M). ∀F:(A → module_ops(B, D)). ∀res:(M → D → D). ∀S:set(M).",
		Hypotheses: []string{
			"category(C)",
			"S ⊆ C.morphisms",
		},
		Conclusion: "site_refinement(C, S, S, «identity refinement») ∧ " +
			"(∀n:num. ∀α:(prod(num, num → prod(M, M)) → D). " +
			"    α ∈ site_cech_terms(C, F, res, S, n) ⇒ " +
			"    site_cech_refinement(C, F, S, «identity refinement», α) = α)",
	}, func(
		a *Argument,
		C *Expr[CategoryOps[A, M]],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		S *Expr[Set[M]],
		given Fact,
	) {
		assumptions := a.Conjuncts(
			given,
			"the category",
			"S consists of morphisms")
		a.Do(SplitConj(
			Case(
				"each member is refined by itself and the identity of its source",
				Unfold(site.SiteRefinementDef),
				Derive(func(b *Argument) {
					h := b.FixAs[M]("h")
					inS := b.Assume()
					member := b.Have(
						"the member is a morphism",
						"h ∈ C.morphisms",
						By(inS, assumptions[1], set_basic.SubsetDef))
					b.Show(
						"the identity of the source is a morphism from it to itself and a right unit",
						By(
							inS,
							member,
							category.MorphismEnds.Read(assumptions[0]).AsFact().At(h),
							category.IdentityMorphism.Read(assumptions[0]).AsFact().At(b.TermAs[A]("C.source(h)")),
							category.RightUnit.Read(assumptions[0]).AsFact().At(h),
							pairs.Fst,
							pairs.Snd))
				})),
			Case(
				"pulling back along it leaves a cochain unchanged",
				Derive(func(b *Argument) {
					n := b.FixAs[Nat]("n")
					α := b.FixAs[Fun[overlapTuple, D]]("α")
					zeroOff := b.Have(
						"a cochain of degree n is the coordinate zero off the tuples of degree n",
						"∀t:prod(num, num → prod(M, M)). t ∉ overlap_tuples(C, S, n) ⇒ α(t) = F(overlap_source(C, t)).zero",
						By(b.Assume(), cech_complex.InSiteCechTerms.At(C, F, res, S, n, α)))
					b.Do(Simp(Fwd(SiteCechRefinementDef)), Funext())
					t := b.FixAs[overlapTuple]("t")
					b.Cases(b.Term("t ∈ overlap_tuples(C, S, fst(t))"))
					b.When(
						"at a tuple the tuple is read as itself",
						func(c *Argument, tuple Fact) {
							c.Show(
								"the identity refinement fixes the tuple",
								By(Normalized, assumptions[0], tuple, OverlapRefineIdentity.At(C, S, c.TermAs[Nat]("fst(t)"), t)))
						})
					b.Otherwise(
						"off the tuples both sides are the coordinate zero",
						func(c *Argument, off Fact) {
							c.Show(
								"a tuple of degree n would be a tuple of its own degree",
								By(off, zeroOff.At(t), cech_complex.InOverlapTuples.At(C, S, n, t)))
						})
				}))))
	}),
})}

// CechRefinementCompose — refinements compose: for ρ refining S by S' and
// ρ' refining S' by S″, the composite refines S by S″, and pulling a
// cochain back along ρ and then along ρ' is pulling it back along the
// composite. At a tuple of S″ the tuple read through ρ' is a tuple of S'
// of the same degree (OverlapRefineTuple), and reading it on through ρ is
// reading the tuple through the composite (OverlapRefineCompose); off the
// tuples both sides are the coordinate zero.
var CechRefinementCompose = cechRefinementComposeThm{family.Add(registry.ProofEntry{
	Name: "CechRefinementCompose",
	Key:  "prop_929aaf73d43c239f",
	Build: family.Theorem(Statement{
		Binders: "∀C:category_ops(A, M). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀S S' S'':set(M). " +
			"∀ρ ρ':(M → prod(M, M)).",
		Hypotheses: []string{
			"category(C)",
			"S ⊆ C.morphisms",
			"S' ⊆ C.morphisms",
			"site_refinement(C, S, S', ρ)",
			"site_refinement(C, S', S'', ρ')",
		},
		Conclusion: "site_refinement(C, S, S'', «composite») ∧ " +
			"(∀α:(prod(num, num → prod(M, M)) → D). " +
			"    site_cech_refinement(C, F, S'', ρ', site_cech_refinement(C, F, S', ρ, α)) = " +
			"    site_cech_refinement(C, F, S'', «composite», α))",
		Abbrev: Abbrev{
			{Name: "composite", Text: "λh:M. (fst(ρ(fst(ρ'(h)))), C.compose(snd(ρ(fst(ρ'(h)))), snd(ρ'(h))))"},
		},
	}, func(
		a *Argument,
		C *Expr[CategoryOps[A, M]],
		F *Arrow[A, ModuleOps[B, D]],
		S, SPrime, SDoublePrime *Expr[Set[M]],
		ρ, ρPrime *Arrow[M, Prod[M, M]],
		given Fact,
	) {
		assumptions := a.Conjuncts(
			given,
			"the category",
			"S consists of morphisms",
			"S' consists of morphisms",
			"ρ refines S by S'",
			"ρ' refines S' by S''")
		outer := a.Unfolded(assumptions[3], site.SiteRefinementDef)
		inner := a.Unfolded(assumptions[4], site.SiteRefinementDef)
		a.Do(SplitConj(
			Case(
				"the composite refines S by S''",
				Unfold(site.SiteRefinementDef),
				Derive(func(b *Argument) {
					h := b.FixAs[M]("h")
					f1, k1 := b.TermAs[M]("fst(ρ'(h))"), b.TermAs[M]("snd(ρ'(h))")
					f2, k2 := b.TermAs[M]("fst(ρ(fst(ρ'(h))))"), b.TermAs[M]("snd(ρ(fst(ρ'(h))))")
					steps := b.Have(
						"ρ' refines h through a member of S' that ρ refines through a member of S",
						"fst(ρ'(h)) ∈ S' ∧ "+
							"snd(ρ'(h)) ∈ C.morphisms ∧ "+
							"C.source(snd(ρ'(h))) = C.source(h) ∧ "+
							"C.target(snd(ρ'(h))) = C.source(fst(ρ'(h))) ∧ "+
							"C.compose(fst(ρ'(h)), snd(ρ'(h))) = h ∧ "+
							"fst(ρ(fst(ρ'(h)))) ∈ S ∧ "+
							"snd(ρ(fst(ρ'(h)))) ∈ C.morphisms ∧ "+
							"C.source(snd(ρ(fst(ρ'(h))))) = C.source(fst(ρ'(h))) ∧ "+
							"C.target(snd(ρ(fst(ρ'(h))))) = C.source(fst(ρ(fst(ρ'(h))))) ∧ "+
							"C.compose(fst(ρ(fst(ρ'(h)))), snd(ρ(fst(ρ'(h))))) = fst(ρ'(h))",
						By(b.Assume(), inner.At(h), outer.At(f1)))
					b.Show(
						"the refining morphisms compose, and the two factorizations associate to one",
						By(
							steps,
							assumptions[1],
							set_basic.SubsetDef,
							category.CompositeMorphism.Read(assumptions[0]).AsFact().At(k1, k2),
							category.Assoc.Read(assumptions[0]).AsFact().At(k1, k2, f2),
							pairs.Fst,
							pairs.Snd))
				})),
			Case(
				"pulling back twice is pulling back along the composite",
				Derive(func(b *Argument) {
					b.FixAs[Fun[overlapTuple, D]]("α")
					b.Do(Simp(Fwd(SiteCechRefinementDef)), Funext())
					t := b.FixAs[overlapTuple]("t")
					b.Cases(b.Term("t ∈ overlap_tuples(C, S'', fst(t))"))
					b.When(
						"at a tuple of S''",
						func(c *Argument, tuple Fact) {
							p := c.TermAs[Nat]("fst(t)")
							c.Show(
								"read through ρ' the tuple is a tuple of S' of its degree, and "+
									"reading it on through ρ is reading it through the composite",
								By(
									assumptions[0],
									assumptions[2],
									assumptions[3],
									assumptions[4],
									tuple,
									OverlapRefineTuple.At(C, SDoublePrime, SPrime, ρPrime, p, t),
									cech_complex.InOverlapTuples.At(C, SPrime, p, c.TermAs[overlapTuple]("overlap_refine(C, ρ', t)")),
									OverlapRefineCompose.At(C, S, SPrime, SDoublePrime, ρ, ρPrime, p, t)))
						})
					b.Otherwise(
						"off the tuples of S''",
						func(c *Argument, off Fact) {
							c.Show(
								"both sides are the coordinate zero",
								By(off))
						})
				}))))
	}),
})}

// CechRefinementEquivalence — two families of morphisms that refine each
// other have homotopy-equivalent Čech complexes, the pullbacks along the
// two refinements being inverse up to homotopy. Each round trip is the
// pullback along a refinement of a family by itself (CechRefinementCompose),
// which is homotopic to the pullback along the identity refinement
// (CechRefinement), and that is the identity on cochains
// (CechIdentityRefinement).
var CechRefinementEquivalence = cechRefinementEquivalenceThm{family.Add(registry.ProofEntry{
	Name: "CechRefinementEquivalence",
	Key:  "prop_411da2c11bcc1fa2",
	Build: family.Sections(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀S S':set(M). " +
			"∀ρ ρ':(M → prod(M, M)).",
		Hypotheses: []string{
			"module_site_presheaf(R, C, F, res)",
			"S ⊆ C.morphisms",
			"S' ⊆ C.morphisms",
			"site_refinement(C, S, S', ρ)",
			"site_refinement(C, S', S, ρ')",
		},
		Conclusion: "cochain_homotopy_equivalence(R, " +
			"    «cechRefined», " +
			"    «cechRefining», " +
			"    λn:num. site_cech_refinement(C, F, S', ρ), " +
			"    λn:num. site_cech_refinement(C, F, S, ρ'))",
		Abbrev: Abbrev{
			{Name: "roundTrip", Text: "λh:M. (fst(ρ(fst(ρ'(h)))), C.compose(snd(ρ(fst(ρ'(h)))), snd(ρ'(h))))"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		roundTrip := ctx.Lemma(Statement{
			Binders: "∀R:ring_ops(B). " +
				"∀C:category_ops(A, M). " +
				"∀F:(A → module_ops(B, D)). " +
				"∀res:(M → D → D). " +
				"∀S S':set(M). " +
				"∀ρ ρ':(M → prod(M, M)).",
			Hypotheses: []string{
				"module_site_presheaf(R, C, F, res)",
				"S ⊆ C.morphisms",
				"S' ⊆ C.morphisms",
				"site_refinement(C, S, S', ρ)",
				"site_refinement(C, S', S, ρ')",
			},
			Conclusion: "∃k:(num → (prod(num, num → prod(M, M)) → D) → prod(num, num → prod(M, M)) → D). " +
				"    cochain_homotopy(R, " +
				"        «cechRefined», " +
				"        «cechRefined», " +
				"        λn:num. λx:(prod(num, num → prod(M, M)) → D). " +
				"            site_cech_refinement(C, F, S, ρ', site_cech_refinement(C, F, S', ρ, x)), " +
				"        λn:num. λx:(prod(num, num → prod(M, M)) → D). x, " +
				"        k)",
		}, func(
			a *Argument,
			R *Expr[RingOps[B]],
			C *Expr[CategoryOps[A, M]],
			F *Arrow[A, ModuleOps[B, D]],
			res *Arrow2[M, D, D],
			S, SPrime *Expr[Set[M]],
			ρ, ρPrime *Arrow[M, Prod[M, M]],
			given Fact,
		) {
			assumptions := a.Conjuncts(
				given,
				"the presheaf",
				"S consists of morphisms",
				"S' consists of morphisms",
				"ρ refines S by S'",
				"ρ' refines S' by S")
			isCategory := a.Have(
				"the base is a category",
				"category(C)",
				By(site.ModulePresheafSets.Read(assumptions[0]), site.SitePresheafDef))
			composite := a.Have(
				"the round trip refines S by itself, and pulling back to S' and back is pulling back along it",
				"site_refinement(C, S, S, «roundTrip») ∧ "+
					"(∀α:(prod(num, num → prod(M, M)) → D). "+
					"    site_cech_refinement(C, F, S, ρ', site_cech_refinement(C, F, S', ρ, α)) = "+
					"    site_cech_refinement(C, F, S, «roundTrip», α))",
				By(isCategory, given, CechRefinementCompose.At(C, F, S, SPrime, S, ρ, ρPrime)))
			identity := a.Have(
				"the identity refinement refines S by itself and pulls each cochain back to itself",
				"site_refinement(C, S, S, «identity refinement») ∧ "+
					"(∀n:num. ∀α:(prod(num, num → prod(M, M)) → D). "+
					"    α ∈ site_cech_terms(C, F, res, S, n) ⇒ "+
					"    site_cech_refinement(C, F, S, «identity refinement», α) = α)",
				By(isCategory, assumptions[1], CechIdentityRefinement.At(C, F, res, S)))
			k, homotopic := a.ObtainAs[Fun[Nat, Fun[Fun[overlapTuple, D], Fun[overlapTuple, D]]]](
				"two refinements of S by itself give homotopic pullbacks",
				"∃k:(num → (prod(num, num → prod(M, M)) → D) → prod(num, num → prod(M, M)) → D). "+
					"    cochain_homotopy(R, "+
					"        «cechRefined», "+
					"        «cechRefined», "+
					"        λn:num. site_cech_refinement(C, F, S, «roundTrip»), "+
					"        λn:num. site_cech_refinement(C, F, S, «identity refinement»), "+
					"        k)",
				By(
					assumptions[0],
					assumptions[1],
					identity,
					composite,
					CechRefinement.At(R, C, F, res, S, S, a.TermAs[Fun[M, Prod[M, M]]]("«roundTrip»"))))
			terms := a.Have(
				"the terms of the complex are the cochains",
				"∀n:num. «cechRefined».terms(n) = site_cech_terms(C, F, res, S, n)",
				Simp(Fwd(cech_complex.SiteCechComplexDef), Fwd(chain_complex.ComplexTermsDef)),
				Basic())
			agree := a.Have(
				"on cochains the round trip is the pullback along it, and the identity refinement is the identity",
				Statement{
					Binders: "∀n:num. ∀u:(prod(num, num → prod(M, M)) → D).",
					Hypotheses: []string{
						"u ∈ «cechRefined».terms(n)",
					},
					Conclusion: "site_cech_refinement(C, F, S, ρ', site_cech_refinement(C, F, S', ρ, u)) = " +
						"site_cech_refinement(C, F, S, «roundTrip», u) ∧ " +
						"u = site_cech_refinement(C, F, S, «identity refinement», u)",
				},
				Derive(func(b *Argument) {
					n := b.FixAs[Nat]("n")
					b.FixAs[Fun[overlapTuple, D]]("u")
					b.Show(
						"a cochain of the complex is a cochain of degree n",
						By(b.Assume(), terms.At(n), identity, composite))
				}))
			a.Show(
				"so the round trip is homotopic to the identity",
				Witness(k),
				By(homotopic, agree, cochain_complex.CochainHomotopyCongruence))
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			R *Expr[RingOps[B]],
			C *Expr[CategoryOps[A, M]],
			F *Arrow[A, ModuleOps[B, D]],
			res *Arrow2[M, D, D],
			S, SPrime *Expr[Set[M]],
			ρ, ρPrime *Arrow[M, Prod[M, M]],
			given Fact,
		) {
			a.Show(
				"each pullback is a map of complexes, and either round trip is homotopic to the identity",
				Simp(Fwd(cochain_complex.CochainHomotopyEquivalenceDef)),
				By(
					given,
					CechRefinement.At(R, C, F, res, S, SPrime, ρ),
					CechRefinement.At(R, C, F, res, SPrime, S, ρPrime),
					At(roundTrip, R, C, F, res, S, SPrime, ρ, ρPrime),
					At(roundTrip, R, C, F, res, SPrime, S, ρPrime, ρ)))
		})
	}),
})}
