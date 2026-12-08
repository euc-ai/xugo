// first_refinement_injective.go — on first Čech cohomology of a sheaf, a
// refinement S' of S is injective when S' covers U and the members of S
// are morphisms into U. Let α be a 1-cocycle on S whose refinement is the
// coboundary of a 0-cochain β on S'. Over a member f of S, the sections
// «shift»((f, k), p) = β(p) − α(f ∘ k, the refined leg of p), one for each
// leg k into the source of f and each member p of S' that factors f ∘ k,
// do not depend on the choice of p (the cocycle identity on a triangle) and
// agree on overlaps, so they glue over the source of f to a section u(f);
// separatedness makes α(edge of two legs) the difference of the u, i.e. α
// is the coboundary of the 0-cochain the u define.

package cech_refinement

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/chain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/category/category"
	"github.com/euc-ai/xugo/library/proofs/category/site/cech/cech_complex"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/registry"
)

type overlapTuple = Prod[Nat, Fun[Nat, Prod[M, M]]]

// refinementTriangleTuple — three legs (f, g) with members in S, one source and one
// composite form a tuple of degree 2 over their source, and its three faces
// are the edges of the pairs.
var refinementTriangleTuple = refinementTriangleTupleThm{family.Add(registry.ProofEntry{
	Name: "refinementTriangleTuple",
	Key:  "prop_69cc8a06cd092404",
	Build: family.Theorem(Statement{
		Binders: "∀C:category_ops(A,M). ∀S:set(M). ∀p q r:prod(M,M).",
		Hypotheses: []string{
			"«leg»(p)",
			"«leg»(q)",
			"«leg»(r)",
			"C.source(snd(p))=C.source(snd(q))",
			"C.source(snd(p))=C.source(snd(r))",
			"C.compose(fst(p),snd(p))=C.compose(fst(q),snd(q))",
			"C.compose(fst(p),snd(p))=C.compose(fst(r),snd(r))",
		},
		Conclusion: "«triangle»∈overlap_tuples(C,S,2) ∧ " +
			"overlap_source(C,«triangle»)=C.source(snd(p)) ∧ " +
			"overlap_delete(«triangle»,0)=«edge»(q,r) ∧ " +
			"overlap_delete(«triangle»,1)=«edge»(p,r) ∧ " +
			"overlap_delete(«triangle»,2)=«edge»(p,q)",
		Abbrev: Abbrev{
			{Name: "triangle", Text: "(2,λj:num. COND(j=0,p,COND(j=1,q,COND(j=2,r,junk))))"},
			{Name: "leg", Text: "λp:prod(M,M). " +
				"    fst(p)∈S ∧ snd(p)∈C.morphisms ∧ C.target(snd(p))=C.source(fst(p))"},
		},
	}, func(
		b *Argument,
		C *Expr[CategoryOps[A, M]],
		S *Expr[Set[M]],
		p, q, r *Expr[Prod[M, M]],
		given Fact,
	) {
		snd := pairs.Snd.Inst(TypeBinder.BindA[Nat](), TypeBinder.BindB[Fun[Nat, Prod[M, M]]]())
		fst := pairs.Fst.Inst(TypeBinder.BindA[Nat](), TypeBinder.BindB[Fun[Nat, Prod[M, M]]]())
		indices := b.Have(
			"the indices of a degree-two tuple",
			"∀j:num. j≤2 ⇔ j=0 ∨ j=1 ∨ j=2",
			ByArith())
		tail := b.Have(
			"the degree-two tuple is padded after its three entries",
			"∀j:num. 2<j ⇒ snd(«triangle»,j)=junk",
			Simp(Fwd(snd)),
			Derive(func(c *Argument) {
				c.FixAs[Nat]("j")
				c.Show(
					"all three entry tests fail",
					ByArith(c.Assume()))
			}))
		entries := b.Have(
			"each listed leg is a compatible refinement",
			Statement{
				Binders: "∀j:num.",
				Hypotheses: []string{
					"j ≤ 2",
				},
				Conclusion: "fst(snd(«triangle», j)) ∈ S ∧ " +
					"snd(snd(«triangle», j)) ∈ C.morphisms ∧ " +
					"C.target(snd(snd(«triangle», j))) = C.source(fst(snd(«triangle», j))) ∧ " +
					"C.source(snd(snd(«triangle», j))) = C.source(snd(snd(«triangle», 0))) ∧ " +
					"C.compose(fst(snd(«triangle», j)), snd(snd(«triangle», j))) = " +
					"C.compose(fst(snd(«triangle», 0)), snd(snd(«triangle», 0)))",
			},
			Simp(Fwd(snd)),
			Derive(func(c *Argument) {
				j := c.FixAs[Nat]("j")
				in := c.Assume()
				c.Cases(c.Term("j=0"))
				c.When(
					"the first leg",
					func(d *Argument, at Fact) {
						d.Show(
							"read the first leg",
							Simp(Fwd(at)),
							By(given))
					})
				c.Otherwise(
					"a later leg",
					func(d *Argument, nonzero Fact) {
						d.Cases(d.Term("j=1"))
						d.When(
							"the second leg",
							func(e *Argument, at Fact) {
								e.Show(
									"read the second leg",
									Simp(Fwd(at)),
									By(given))
							})
						d.Otherwise(
							"the third leg",
							func(e *Argument, nonone Fact) {
								at := e.Have(
									"the remaining index is two",
									"j=2",
									By(indices.At(j), in, nonzero, nonone))
								e.Show(
									"read the third leg",
									Simp(Fwd(at)),
									By(given))
							})
					})
			}))
		degree := b.Have(
			"the triangle has degree two",
			"fst(«triangle»)=2",
			Simp(Fwd(fst)),
			Basic())
		face := func(c *Argument) {
			c.Show(
				"deletion retains the remaining two entries in order",
				Simp(Fwd(cech_complex.OverlapDeleteDef), Fwd(pairs.PairEq), Fwd(fst), Fwd(snd)),
				SplitConj(
					Case(
						"the degree drops to one",
						ByArith()),
					Case(
						"the two retained entries are unchanged",
						Funext(),
						Derive(func(d *Argument) {
							d.FixAs[Nat]("j")
							d.Cases(d.Term("j=0"))
							d.When(
								"position zero",
								func(e *Argument, at Fact) {
									e.Show(
										"read the first retained entry",
										ByArith(at))
								})
							d.Otherwise(
								"past position zero",
								func(e *Argument, notZero Fact) {
									e.Cases(e.Term("j=1"))
									e.When(
										"position one",
										func(f *Argument, at Fact) {
											f.Show(
												"read the second retained entry",
												ByArith(at))
										})
									e.Otherwise(
										"past position one",
										func(f *Argument, notOne Fact) {
											f.Show(
												"the remaining entries are padding",
												ByArith(notZero, notOne))
										})
								})
						})),
				))
		}
		b.Show(
			"the three legs form a triangle and deletion reads its edges",
			SplitConjAll(
				Case(
					"the triangle is an overlap tuple",
					BySets(degree, entries, tail, cech_complex.OverlapTuplesDef.At(C, S, b.Ctx().Nat(2)))),
				Case(
					"its source is the common source of the legs",
					Simp(Fwd(cech_complex.OverlapSourceDef), Fwd(snd)),
					Basic()),
				Case(
					"deleting the first leg gives the last edge",
					Derive(face)),
				Case(
					"deleting the second leg gives the outer edge",
					Derive(face)),
				Case(
					"deleting the last leg gives the first edge",
					Derive(face)),
			))
	}),
})}

// refinementOneTupleCoordinates — a tuple of degree 1 is the edge of its two
// entries: two legs into members of S with one source and one composite.
var refinementOneTupleCoordinates = refinementOneTupleCoordinatesThm{family.Add(registry.ProofEntry{
	Name: "refinementOneTupleCoordinates",
	Key:  "prop_47986e4e99755aeb",
	Build: family.Theorem(Statement{
		Binders:    "∀C:category_ops(A,M). ∀S:set(M). ∀t:prod(num,num→prod(M,M)).",
		Hypotheses: []string{"t∈overlap_tuples(C,S,1)"},
		Conclusion: "t=«edge»(snd(t,0),snd(t,1)) ∧ " +
			"«leg of»(S,snd(t,0)) ∧ " +
			"«leg of»(S,snd(t,1)) ∧ " +
			"C.source(snd(snd(t,0)))=C.source(snd(snd(t,1))) ∧ " +
			"«leg composite»(snd(t,0))=«leg composite»(snd(t,1))",
	}, func(
		b *Argument,
		C *Expr[CategoryOps[A, M]],
		S *Expr[Set[M]],
		t *Expr[overlapTuple],
		valid Fact,
	) {
		p := b.Conjuncts(
			b.Unfolded(valid, cech_complex.OverlapTuplesDef),
			"the degree",
			"the entry conditions",
			"the padding")
		indices := b.Have(
			"zero and one are active",
			"0≤1 ∧ 1≤1",
			ByArith())
		one := b.Ctx().Nat(1)
		coordinates := b.Have(
			"the sequence lists the two entries and then padding",
			"snd(t)=(λj:num. COND(j=0,snd(t,0),COND(j=1,snd(t,1),junk)))",
			Funext(),
			Derive(func(c *Argument) {
				j := c.FixAs[Nat]("j")
				c.Cases(c.Term("j=0"))
				c.When(
					"the first entry",
					func(d *Argument, at Fact) {
						d.Show(
							"read the first entry",
							Simp(Fwd(at)),
							Basic())
					})
				c.Otherwise(
					"later entries",
					func(d *Argument, notZero Fact) {
						d.Cases(d.Term("j=1"))
						d.When(
							"the second entry",
							func(e *Argument, at Fact) {
								e.Show(
									"read the second entry",
									ByArith(at, notZero))
							})
						d.Otherwise(
							"the padding",
							func(e *Argument, notOne Fact) {
								past := e.Have(
									"the index is past one",
									"1<j",
									ByArith(notZero, notOne))
								e.Show(
									"read the padding",
									By(notZero, notOne, past, p[2].At(j)))
							})
					})
			}))
		b.Show(
			"the two active entries reconstruct the tuple and satisfy the leg equations",
			By(
				Normalized,
				p[0],
				coordinates,
				pairs.PairEta.At(t),
				indices,
				p[1].At(b.Ctx().Nat(0)),
				p[1].At(one)))
	}),
})}

// refinementLeg — refining a leg of S' gives a leg of S with the same source
// and the same composite: ρ factors the member through a member of S.
var refinementLeg = refinementLegThm{family.Add(registry.ProofEntry{
	Name: "refinementLeg",
	Key:  "prop_29f871d9d06fc0ba",
	Build: family.Theorem(Statement{
		Binders: "∀C:category_ops(A,M). ∀S S':set(M). ∀ρ:(M→prod(M,M)). ∀p:prod(M,M).",
		Hypotheses: []string{
			"category(C)",
			"S⊆C.morphisms",
			"site_refinement(C,S,S',ρ)",
			"«leg of»(S',p)",
		},
		Conclusion: "«leg of»(S,«refined leg»(p)) ∧ " +
			"C.source(snd(«refined leg»(p)))=C.source(snd(p)) ∧ " +
			"«leg composite»(«refined leg»(p))=«leg composite»(p)",
	}, func(
		b *Argument,
		C *Expr[CategoryOps[A, M]],
		S, SPrime *Expr[Set[M]],
		ρ *Arrow[M, Prod[M, M]],
		p *Expr[Prod[M, M]],
		given Fact,
	) {
		cat := b.Have(
			"C is a category",
			"category(C)",
			By(given))
		k := b.TermAs[M]("snd(p)")
		f := b.TermAs[M]("fst(ρ(fst(p)))")
		g := b.TermAs[M]("snd(ρ(fst(p)))")
		shape := b.Have(
			"the refinement writes the given member as a composite",
			"fst(ρ(fst(p)))∈S ∧ "+
				"snd(ρ(fst(p)))∈C.morphisms ∧ "+
				"C.source(snd(ρ(fst(p))))=C.source(fst(p)) ∧ "+
				"C.target(snd(ρ(fst(p))))=C.source(fst(ρ(fst(p)))) ∧ "+
				"C.compose(fst(ρ(fst(p))),snd(ρ(fst(p))))=fst(p)",
			By(given, site.SiteRefinementDef.At(C, S, SPrime, ρ)))
		fArrow := b.Have(
			"the original member is an arrow",
			"fst(ρ(fst(p)))∈C.morphisms",
			BySets(given, shape))
		comp := b.Have(
			"the refining leg composes with k over the same source",
			"C.compose(snd(ρ(fst(p))),snd(p))∈C.morphisms ∧ "+
				"C.source(C.compose(snd(ρ(fst(p))),snd(p)))=C.source(snd(p)) ∧ "+
				"C.target(C.compose(snd(ρ(fst(p))),snd(p)))=C.source(fst(ρ(fst(p))))",
			By(given, shape, category.CompositeMorphism.Read(cat).AsFact().At(k, g)))
		b.Show(
			"the composite preserves the base composite and gives a valid leg",
			Simp(Fwd(pairs.Fst), Fwd(pairs.Snd)),
			By(Normalized, given, shape, fArrow, comp, category.Assoc.Read(cat).AsFact().At(k, g, f)))
	}),
})}

// refinementEdgeRead — refining an edge refines its two legs.
var refinementEdgeRead = refinementEdgeReadThm{family.Add(registry.ProofEntry{
	Name: "refinementEdgeRead",
	Key:  "prop_d22540abe77264ba",
	Build: family.Theorem(Statement{
		Binders:    "∀C:category_ops(A,M). ∀ρ:(M→prod(M,M)). ∀p q:prod(M,M).",
		Conclusion: "overlap_refine(C,ρ,«edge»(p,q))=«edge»(«refined leg»(p),«refined leg»(q))",
	}, func(b *Argument, _ *Expr[CategoryOps[A, M]], _ *Arrow[M, Prod[M, M]], _, _ *Expr[Prod[M, M]]) {
		index := b.Have(
			"the two active indices are zero and one",
			"∀j:num. j≤1 ⇔ j=0 ∨ j=1",
			ByArith())
		b.Show(
			"refinement acts on the two legs of the edge",
			Simp(Fwd(OverlapRefineDef), Fwd(pairs.PairEq), Fwd(pairs.Fst), Fwd(pairs.Snd)),
			SplitConj(Case(
				"the degree is unchanged",
				Basic()),
				Case(
					"the two entries refine independently",
					Funext(),
					Derive(func(c *Argument) {
						j := c.FixAs[Nat]("j")
						c.Cases(c.Term("j=0"))
						c.When(
							"the first leg",
							func(d *Argument, at Fact) {
								d.Show(
									"read the first refined leg",
									ByArith(at))
							})
						c.Otherwise(
							"after the first leg",
							func(d *Argument, notZero Fact) {
								d.Cases(d.Term("j=1"))
								d.When(
									"the second leg",
									func(e *Argument, at Fact) {
										e.Show(
											"read the second refined leg",
											ByArith(at))
									})
								d.Otherwise(
									"the padding",
									func(e *Argument, notOne Fact) {
										e.Show(
											"the tail is still junk",
											By(index.At(j), notZero, notOne))
									})
							})
					}))))
	}),
})}

// refinementEdgePull — pulling an edge back along k pulls back its two legs.
var refinementEdgePull = refinementEdgePullThm{family.Add(registry.ProofEntry{
	Name: "refinementEdgePull",
	Key:  "prop_1e175b1d5f9629b1",
	Build: family.Theorem(Statement{
		Binders:    "∀C:category_ops(A,M). ∀p q:prod(M,M). ∀k:M.",
		Conclusion: "overlap_pull(C,«edge»(p,q),k)=«edge»(«pull leg»(p,k),«pull leg»(q,k))",
	}, func(b *Argument, _ *Expr[CategoryOps[A, M]], _, _ *Expr[Prod[M, M]], _ *Expr[M]) {
		index := b.Have(
			"the two active indices are zero and one",
			"∀j:num. j≤1 ⇔ j=0 ∨ j=1",
			ByArith())
		b.Show(
			"pullback acts on the two legs of the edge",
			Simp(Fwd(cech_complex.OverlapPullDef), Fwd(pairs.PairEq), Fwd(pairs.Fst), Fwd(pairs.Snd)),
			SplitConj(Case(
				"the degree is unchanged",
				Basic()),
				Case(
					"both legs are composed with the pulling arrow",
					Funext(),
					Derive(func(c *Argument) {
						j := c.FixAs[Nat]("j")
						c.Cases(c.Term("j=0"))
						c.When(
							"the first leg",
							func(d *Argument, at Fact) {
								d.Show(
									"read the first pulled leg",
									ByArith(at))
							})
						c.Otherwise(
							"after the first leg",
							func(d *Argument, notZero Fact) {
								d.Cases(d.Term("j=1"))
								d.When(
									"the second leg",
									func(e *Argument, at Fact) {
										e.Show(
											"read the second pulled leg",
											ByArith(at))
									})
								d.Otherwise(
									"the padding",
									func(e *Argument, notOne Fact) {
										e.Show(
											"the tail is still junk",
											By(index.At(j), notZero, notOne))
									})
							})
					}))))
	}),
})}

// refinementPullLeg — a leg pulled back along a morphism k into its source is a
// leg over the source of k, with composite the old one composed with k.
var refinementPullLeg = refinementPullLegThm{family.Add(registry.ProofEntry{
	Name: "refinementPullLeg",
	Key:  "prop_9e146d253eeca79a",
	Build: family.Theorem(Statement{
		Binders: "∀C:category_ops(A,M). ∀S:set(M). ∀p:prod(M,M). ∀k:M.",
		Hypotheses: []string{
			"category(C)",
			"S⊆C.morphisms",
			"«leg of»(S,p)",
			"k∈C.morphisms",
			"C.target(k)=C.source(snd(p))",
		},
		Conclusion: "«leg of»(S,«pull leg»(p,k)) ∧ " +
			"C.source(snd(«pull leg»(p,k)))=C.source(k) ∧ " +
			"«leg composite»(«pull leg»(p,k))=C.compose(«leg composite»(p),k)",
	}, func(
		b *Argument,
		C *Expr[CategoryOps[A, M]],
		S *Expr[Set[M]],
		p *Expr[Prod[M, M]],
		k *Expr[M],
		given Fact,
	) {
		cat := b.Have(
			"the base is a category",
			"category(C)",
			By(given))
		f, g := b.TermAs[M]("fst(p)"), b.TermAs[M]("snd(p)")
		member := b.Have(
			"the member of S is an arrow",
			"fst(p)∈C.morphisms",
			BySets(given))
		b.Show(
			"composition preserves the leg and computes its source and composite",
			Simp(Fwd(pairs.Fst), Fwd(pairs.Snd)),
			By(
				Normalized,
				given,
				member,
				category.CompositeMorphism.Read(cat).AsFact().At(k, g),
				category.Assoc.Read(cat).AsFact().At(k, g, f)))
	}),
})}

// refinementPullRefinedLeg — refining a leg commutes with pulling it back.
var refinementPullRefinedLeg = refinementPullRefinedLegThm{family.Add(registry.ProofEntry{
	Name: "refinementPullRefinedLeg",
	Key:  "prop_6824d49baaa11f66",
	Build: family.Theorem(Statement{
		Binders: "∀C:category_ops(A,M). ∀S S':set(M). ∀ρ:(M→prod(M,M)). ∀p:prod(M,M). ∀k:M.",
		Hypotheses: []string{
			"category(C)",
			"site_refinement(C,S,S',ρ)",
			"«leg of»(S',p)",
			"k∈C.morphisms",
			"C.target(k)=C.source(snd(p))",
		},
		Conclusion: "«refined leg»(«pull leg»(p,k))=«pull leg»(«refined leg»(p),k)",
	}, func(
		b *Argument,
		C *Expr[CategoryOps[A, M]],
		S, SPrime *Expr[Set[M]],
		ρ *Arrow[M, Prod[M, M]],
		p *Expr[Prod[M, M]],
		k *Expr[M],
		given Fact,
	) {
		cat := b.Have(
			"the base is a category",
			"category(C)",
			By(given))
		g := b.TermAs[M]("snd(p)")
		h := b.TermAs[M]("snd(ρ(fst(p)))")
		shape := b.Have(
			"the chosen refinement leg is an arrow from the member source",
			"snd(ρ(fst(p)))∈C.morphisms ∧ C.source(snd(ρ(fst(p))))=C.source(fst(p))",
			By(given, site.SiteRefinementDef.At(C, S, SPrime, ρ)))
		b.Show(
			"refining the member commutes with composing its leg",
			Simp(Fwd(pairs.PairEq), Fwd(pairs.Fst), Fwd(pairs.Snd)),
			By(Normalized, given, shape, category.Assoc.Read(cat).AsFact().At(k, g, h)))
	}),
})}

// CechRefinementZeroFromSections — a family u of sections over the members of S
// defines a 0-cochain, whose value at the leg (f, g) is u(f) restricted
// along g.
var CechRefinementZeroFromSections = cechRefinementZeroFromSectionsThm{family.Add(registry.ProofEntry{
	Name: "CechRefinementZeroFromSections",
	Key:  "prop_95f555708eb2389a",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A,M). " +
			"∀F:(A→module_ops(B,D)). " +
			"∀res:(M→D→D). " +
			"∀S:set(M). " +
			"∀u:(M→D).",
		Hypotheses: []string{
			"module_site_presheaf(R,C,F,res)",
			"S⊆C.morphisms",
			"∀f:M. f∈S ⇒ u(f)∈F(C.source(f)).carrier",
		},
		Conclusion: "«cochain»∈site_cech_terms(C,F,res,S,0) ∧ " +
			"(∀f g:M. f∈S ∧ g∈C.morphisms ∧ C.target(g)=C.source(f) ⇒ «cochain»(«single»((f,g)))=res(g,u(f)))",
		Abbrev: Abbrev{
			{Name: "factor", Text: "λt:prod(num,num→prod(M,M)). F(overlap_source(C,t))"},
			{Name: "cochain", Text: "λt:prod(num,num→prod(M,M)). " +
				"    COND(t∈overlap_tuples(C,S,0),res(snd(snd(t,0)),u(fst(snd(t,0)))),«factor»(t).zero)"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		S *Expr[Set[M]],
		u *Arrow[M, D],
		given Fact,
	) {
		hypotheses := b.Conjuncts(
			given,
			"the module presheaf",
			"the covering arrows",
			"the section over every cover member")
		modulePresheaf, sectionEveryCover := hypotheses[0], hypotheses[2]
		presheaf := b.Have(
			"the carriers form a set presheaf",
			"site_presheaf(C,λW:A. F(W).carrier,res)",
			By(modulePresheaf, site.ModuleSitePresheafDef.At(R, C, F, res)))
		laws := b.Conjuncts(
			b.Unfolded(presheaf, site.SitePresheafDef),
			"the category",
			"restriction preserves membership",
			"identity law",
			"composition law")
		siteCategory, restrictionCloses, compositionLaw := laws[0], laws[1], laws[3]
		zero := b.Ctx().Nat(0)
		input := b.TermAs[Fun[overlapTuple, D]]("«cochain»")
		coordinates := b.Have(
			"the cochain reads the section over each given leg",
			"∀f g:M. f∈S ∧ g∈C.morphisms ∧ C.target(g)=C.source(f) ⇒ «cochain»(«single»((f,g)))=res(g,u(f))",
			Derive(func(c *Argument) {
				f, g := c.FixAs[M]("f"), c.FixAs[M]("g")
				valid := c.Have(
					"the single leg is an active tuple",
					"«single»((f,g))∈overlap_tuples(C,S,0)",
					By(c.Assume(), cech_complex.ZeroOverlapTuple.At(C, S, f, g)))
				c.Show(
					"evaluate the active branch",
					Simp(Fwd(valid), Fwd(pairs.Fst), Fwd(pairs.Snd)),
					Basic())
			}))
		in := b.Have(
			"the cochain gives sections at active tuples",
			"∀t:prod(num,num→prod(M,M)). t∈overlap_tuples(C,S,0) ⇒ «cochain»(t)∈«factor»(t).carrier",
			Derive(func(c *Argument) {
				t := c.FixAs[overlapTuple]("t")
				valid := c.Assume()
				f, g := c.TermAs[M]("fst(snd(t,0))"), c.TermAs[M]("snd(snd(t,0))")
				c.Show(
					"restrict the section over the member along the leg",
					Simp(Fwd(valid)),
					By(
						valid,
						cech_complex.OverlapZeroTupleCoordinates.At(C, S, t),
						sectionEveryCover.At(f),
						restrictionCloses.At(g, c.TermAs[D]("u(fst(snd(t,0)))"))))
			}))
		off := b.Have(
			"the cochain takes the local zero elsewhere",
			"∀t:prod(num,num→prod(M,M)). t∉overlap_tuples(C,S,0) ⇒ «cochain»(t)=«factor»(t).zero",
			Derive(func(c *Argument) {
				c.FixAs[overlapTuple]("t")
				c.Show(
					"evaluate the inactive branch",
					Simp(Fwd(c.Assume())),
					Basic())
			}))
		naturality := b.Have(
			"the cochain is natural under pulling back tuples",
			Statement{
				Binders: "∀t:prod(num, num → prod(M, M)). ∀k:M.",
				Hypotheses: []string{
					"t ∈ overlap_tuples(C, S, 0)",
					"k ∈ C.morphisms",
					"C.target(k) = overlap_source(C, t)",
				},
				Conclusion: "«cochain»(overlap_pull(C, t, k)) = res(k, «cochain»(t))",
			},
			Derive(func(c *Argument) {
				t, k := c.FixAs[overlapTuple]("t"), c.FixAs[M]("k")
				valid := c.Assume()
				f, g := c.TermAs[M]("fst(snd(t,0))"), c.TermAs[M]("snd(snd(t,0))")
				composite := c.TermAs[M]("C.compose(snd(snd(t,0)),k)")
				shape := c.Have(
					"the sole entry describes the tuple source and leg",
					"t=«single»(snd(t,0)) ∧ "+
						"fst(snd(t,0))∈S ∧ "+
						"snd(snd(t,0))∈C.morphisms ∧ "+
						"C.target(snd(snd(t,0)))=C.source(fst(snd(t,0))) ∧ "+
						"overlap_source(C,t)=C.source(snd(snd(t,0)))",
					By(
						Normalized,
						valid,
						cech_complex.OverlapZeroTupleCoordinates.At(C, S, t),
						pairs.PairEta.At(c.TermAs[Prod[M, M]]("snd(t,0)"))))
				arrow := c.Have(
					"the composite leg remains an arrow into the same member",
					"C.compose(snd(snd(t,0)),k)∈C.morphisms ∧ "+
						"C.target(C.compose(snd(snd(t,0)),k))=C.source(fst(snd(t,0)))",
					By(valid, shape, category.CompositeMorphism.Read(siteCategory).AsFact().At(k, g)))
				uValue := c.TermAs[D]("u(fst(snd(t,0)))")
				evaluate := c.Have(
					"the cochain at the pulled tuple is restriction along the composite",
					"«cochain»(overlap_pull(C,t,k))=res(C.compose(snd(snd(t,0)),k),u(fst(snd(t,0))))",
					By(
						valid,
						shape,
						arrow,
						pairs.PairEta.At(c.TermAs[Prod[M, M]]("snd(t,0)")),
						cech_complex.OverlapZeroTuplePrecompose.At(C, f, g, k),
						coordinates.At(f, composite)))
				c.Show(
					"the carrier presheaf composes restrictions",
					By(
						valid,
						shape,
						evaluate,
						sectionEveryCover.At(f),
						coordinates.At(f, g),
						pairs.PairEta.At(c.TermAs[Prod[M, M]]("snd(t,0)")),
						compositionLaw.At(k, g, uValue)))
			}))
		b.Show(
			"the normalized natural sections form a cochain with the asserted evaluations",
			By(in, off, naturality, coordinates, cech_complex.InSiteCechTerms.At(C, F, res, S, zero, input)))
	}),
})}

// refinementTriangleCocycle — the cocycle identity on a triangle: for a
// 1-cocycle α and three compatible legs p, q, r of S,
// α(p, q) + α(q, r) = α(p, r), read off the three faces of the triangle.
var refinementTriangleCocycle = refinementTriangleCocycleThm{family.Add(registry.ProofEntry{
	Name: "refinementTriangleCocycle",
	Key:  "prop_62171bb31abf9d99",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A,M). " +
			"∀F:(A→module_ops(B,D)). " +
			"∀res:(M→D→D). " +
			"∀S:set(M). " +
			"∀α:(prod(num,num→prod(M,M))→D). " +
			"∀p q r:prod(M,M).",
		Hypotheses: []string{
			"module_site_presheaf(R,C,F,res)",
			"α∈cocycles(«cech»(S),1)",
			"«leg»(p)",
			"«leg»(q)",
			"«leg»(r)",
			"C.source(snd(p))=C.source(snd(q))",
			"C.source(snd(p))=C.source(snd(r))",
			"C.compose(fst(p),snd(p))=C.compose(fst(q),snd(q))",
			"C.compose(fst(p),snd(p))=C.compose(fst(r),snd(r))",
		},
		Conclusion: "«N».add(α(«edge»(p,q)),α(«edge»(q,r)))=α(«edge»(p,r))",
		Abbrev: Abbrev{
			{Name: "triangle", Text: "(2,λj:num. COND(j=0,p,COND(j=1,q,COND(j=2,r,junk))))"},
			{Name: "leg", Text: "λp:prod(M,M). " +
				"    fst(p)∈S ∧ snd(p)∈C.morphisms ∧ C.target(snd(p))=C.source(fst(p))"},
			{Name: "N", Text: "F(C.source(snd(p)))"},
			{Name: "value", Text: "λj:num. α(overlap_delete(«triangle»,j))"},
			{Name: "term", Text: "λj:num. «N».smul(alternating_sign(R.one,R.neg,j),«value»(j))"},
			{Name: "sum", Text: "module_sum(«N».add,«N».zero)"},
			{Name: "pq", Text: "α(«edge»(p,q))"},
			{Name: "qr", Text: "α(«edge»(q,r))"},
			{Name: "pr", Text: "α(«edge»(p,r))"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		S *Expr[Set[M]],
		α *Arrow[overlapTuple, D],
		p, q, r *Expr[Prod[M, M]],
		given Fact,
	) {
		presheaf := b.Have(
			"the coefficients form a presheaf of modules",
			"module_site_presheaf(R,C,F,res)",
			By(given))
		cat := b.Have(
			"the base is a category",
			"category(C)",
			By(site.ModulePresheafSets.Read(presheaf), site.SitePresheafDef))
		cocycle := b.Have(
			"α is a degree-one cocycle",
			"α∈cocycles(«cech»(S),1)",
			By(given))
		triangle := b.TermAs[overlapTuple]("«triangle»")
		zero, one, two := b.Ctx().Nat(0), b.Ctx().Nat(1), b.Ctx().Nat(2)
		shape := b.Have(
			"the triangle records its three faces over one source",
			"«triangle»∈overlap_tuples(C,S,2) ∧ "+
				"overlap_source(C,«triangle»)=C.source(snd(p)) ∧ "+
				"overlap_delete(«triangle»,0)=«edge»(q,r) ∧ "+
				"overlap_delete(«triangle»,1)=«edge»(p,r) ∧ "+
				"overlap_delete(«triangle»,2)=«edge»(p,q)",
			By(given, refinementTriangleTuple.At(C, S, p, q, r)))
		on := b.Have(
			"local sections form a module",
			"module_on(R,«N»)",
			By(
				cat,
				shape,
				cech_complex.OverlapSourceObject.At(C, S, two, triangle),
				Read(site.ModulePresheafModule, presheaf).At(b.TermAs[A]("C.source(snd(p))"))))
		eq2 := b.Have(
			"the successor of one is two",
			"1+1=2",
			ByArith())
		cochain := b.Have(
			"the cocycle has section values on degree-one tuples",
			"∀v:prod(num,num→prod(M,M)). v∈overlap_tuples(C,S,1) ⇒ α(v)∈F(overlap_source(C,v)).carrier",
			By(
				cocycle,
				cech_complex.CechCocycleTerms.At(R, C, F, res, S, one, α),
				cech_complex.InSiteCechTerms.At(C, F, res, S, one, α)))
		values := b.Have(
			"all three face values lie in the local module",
			"∀j:num. «value»(j)∈«N».carrier",
			Derive(func(c *Argument) {
				j := c.FixAs[Nat]("j")
				c.Show(
					"the face has degree one over the common source",
					By(
						shape,
						eq2,
						cech_complex.OverlapFaceTuple.At(C, S, one, j, triangle),
						cochain.At(c.TermAs[overlapTuple]("overlap_delete(«triangle»,j)"))))
			}))
		signs := b.Have(
			"the first three signs are one, minus one, and one",
			"alternating_sign(R.one,R.neg,0)=R.one ∧ "+
				"alternating_sign(R.one,R.neg,1)=R.neg(R.one) ∧ "+
				"alternating_sign(R.one,R.neg,2)=R.one",
			Derive(func(c *Argument) {
				suc2 := c.Have(
					"two is the successor of one",
					"2=suc(1)",
					ByArith())
				c.Show(
					"each successor negates the sign",
					Simp(Fwd(suc2), Fwd(nat_arith.OneIsSucZero), Fwd(group.AlternatingSignDef)),
					By(
						comm_ring.OneIn.Read(site.ModulePresheafRing.Read(presheaf)),
						group.InvInvOn.Read(abelian_group.GroupOn.Read(
							comm_ring.AddGroupOn.Read(site.ModulePresheafRing.Read(presheaf)))).AsFact().At(
							c.TermAs[B]("R.one"))))
			}))
		entry := b.Have(
			"the terms are the three face values with signs +, -, +",
			"«term»(0)=«qr» ∧ «term»(1)=«N».neg(«pr») ∧ «term»(2)=«pq»",
			By(
				shape,
				signs,
				values.At(zero),
				values.At(one),
				values.At(two),
				module.SmulOne.Read(on).AsFact().At(b.TermAs[D]("«value»(0)")),
				module.NegOneSmul.Read(on).AsFact().At(b.TermAs[D]("«value»(1)")),
				module.SmulOne.Read(on).AsFact().At(b.TermAs[D]("«value»(2)"))))
		g := module.AddGroupOn.Read(on)
		in := b.Have(
			"all three signed terms are in the section module",
			"«term»(0)∈«N».carrier ∧ «term»(1)∈«N».carrier ∧ «term»(2)∈«N».carrier",
			By(
				shape,
				entry,
				values.At(zero),
				values.At(one),
				values.At(two),
				group.InvIn.Read(g).AsFact().At(b.TermAs[D]("«pr»"))))
		s0, s1 := b.TermAs[Set[Nat]]("{0}"), b.TermAs[Set[Nat]]("{1,0}")
		terms := b.TermAs[Fun[Nat, D]]("«term»")
		monoid := module.AddMonoidOn.Read(on)
		sum0 := b.Have(
			"the first singleton contributes its one term",
			"«sum»({0},«term»)=«qr»",
			By(
				in,
				entry,
				At(finite_sum.ModuleSumSingle.Read(monoid), s0, zero, terms),
				set_basic.InSing.At(zero, zero),
				set_order.SubsetRefl.At(s0)))
		sum1 := b.Have(
			"inserting one adds the middle term",
			"«sum»({1,0},«term»)=«N».add(«N».neg(«pr»),«qr»)",
			BySets(
				in,
				entry,
				sum0,
				At(finite_sum.ModuleSumInsert.Read(monoid), s0, one, terms),
				finite_set.FiniteSing.At(zero),
				nat_arith.OneNotZero))
		sum2 := b.Have(
			"inserting two adds the final term",
			"«sum»({2,1,0},«term»)=«N».add(«pq»,«N».add(«N».neg(«pr»),«qr»))",
			Derive(func(c *Argument) {
				finite := c.Have(
					"the first two indices are a finite set",
					"finite({1,0})",
					By(finite_set.FiniteSing.At(zero), finite_set.FiniteInsert.At(one, s0)))
				separate := c.Have(
					"the final index is distinct from both earlier indices",
					"2≠0 ∧ 2≠1",
					ByArith())
				c.Show(
					"add the last signed face value",
					BySets(
						in,
						entry,
						sum1,
						finite,
						separate,
						At(finite_sum.ModuleSumInsert.Read(monoid), s1, two, terms)))
			}))
		rangeEq := b.Have(
			"the differential sums over the three indices",
			"0 .. 2={2,1,0}",
			Simp(Fwd(set_basic.Extension)),
			Derive(func(c *Argument) {
				j := c.FixAs[Nat]("j")
				indices := c.Have(
					"j is at most two exactly when it is one of these three indices",
					"j≤2 ⇔ j=0 ∨ j=1 ∨ j=2",
					ByArith())
				c.Show(
					"read the interval and the finite set",
					BySets(indices, num_segment.MembershipFromZero.At(j, two)))
			}))
		differential := b.Have(
			"the differential of the cocycle is zero at the triangle",
			"site_cech_differential(R,C,F,S,1,α,«triangle»)=«N».zero",
			Derive(func(c *Argument) {
				killed := c.Have(
					"the differential of a cocycle is the complex zero",
					"«cech»(S).d(1,α)=«cech»(S).zero",
					BySets(cocycle, At(cochain_complex.CocyclesDef, c.Term("«cech»(S)"), one)))
				d := c.Simplified(
					killed,
					Fwd(cech_complex.SiteCechComplexDef),
					Fwd(chain_complex.ComplexDifferentialDef))
				c.Show(
					"the degree zero vector has the local zero coordinate",
					By(
						d,
						shape,
						cech_complex.CechDegreeOperations.At(R, C, F, res, S, one),
						At(chain_complex.ComplexModuleDef, c.Term("«cech»(S)"), one),
						module_record.ModZeroDef))
			}))
		equation := b.Have(
			"the signed triangle sum vanishes",
			"«N».add(«pq»,«N».add(«N».neg(«pr»),«qr»))=«N».zero",
			By(
				b.Simplified(differential, Fwd(cech_complex.SiteCechDifferentialDef), Fwd(eq2)),
				shape,
				rangeEq,
				sum2))
		commute := b.Have(
			"the negative middle face can be placed first",
			"«N».add(«pq»,«N».add(«N».neg(«pr»),«qr»))=«N».add(«N».neg(«pr»),«N».add(«pq»,«qr»))",
			By(
				in,
				entry,
				comm_monoid.LeftCommOn.Read(monoid).AsFact().At(
					b.TermAs[D]("«pq»"), b.TermAs[D]("«N».neg(«pr»)"), b.TermAs[D]("«qr»"))))
		b.Show(
			"cancel the middle face to obtain the cocycle triangle identity",
			By(
				shape,
				values.At(one),
				in,
				entry,
				equation,
				commute,
				group.MulIn.Read(g).AsFact().At(b.TermAs[D]("«pq»"), b.TermAs[D]("«qr»")),
				group.InvMulEqOneOn.Read(g).AsFact().At(b.TermAs[D]("«pr»"), b.TermAs[D]("«N».add(«pq»,«qr»)"))))
	}),
})}

// refinementShiftDifference — in a module, if v − u = w and a + w = b
// then v − b = u − a: the shift of a primitive changes by the increment of
// the primitive and of the cocycle alike.
var refinementShiftDifference = refinementShiftDifferenceThm{family.Add(registry.ProofEntry{
	Name: "refinementShiftDifference",
	Key:  "prop_d1d20574cd9d8b8c",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). ∀N:module_ops(B,D). ∀u v a b w:D.",
		Hypotheses: []string{
			"module_on(R,N)",
			"u∈N.carrier",
			"v∈N.carrier",
			"a∈N.carrier",
			"w∈N.carrier",
			"N.add(N.neg(u),v)=w",
			"N.add(a,w)=b",
		},
		Conclusion: "N.add(v,N.neg(b))=N.add(u,N.neg(a))",
	}, func(
		c *Argument,
		R *Expr[RingOps[B]],
		N *Expr[ModuleOps[B, D]],
		u, v, a, b, w *Expr[D],
		module, uIn, vIn, aIn, wIn, primitives, shifts Fact,
	) {
		c.Show(
			"an identity of the abelian group",
			ByChase(Depth(0), module, uIn, vIn, aIn, wIn, primitives, shifts))
	}),
})}

// refinementDifferenceOfShifts — in a module, if x + y = z then
// (u − z) subtracted from u − y is x: two shifts of one primitive differ by
// the edge between them.
var refinementDifferenceOfShifts = refinementDifferenceOfShiftsThm{family.Add(registry.ProofEntry{
	Name: "refinementDifferenceOfShifts",
	Key:  "prop_c31ba8cd1c6c3960",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). ∀N:module_ops(B,D). ∀u x y z:D.",
		Hypotheses: []string{
			"module_on(R,N)",
			"u∈N.carrier",
			"x∈N.carrier",
			"y∈N.carrier",
			"z∈N.carrier",
			"N.add(x,y)=z",
		},
		Conclusion: "N.add(N.neg(N.add(u,N.neg(z))),N.add(u,N.neg(y)))=x",
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		N *Expr[ModuleOps[B, D]],
		u, x, y, z *Expr[D],
		module, uIn, xIn, yIn, zIn, edges Fact,
	) {
		b.Show(
			"an identity of the abelian group",
			ByChase(Depth(0), module, uIn, xIn, yIn, zIn, edges))
	}),
})}

// refinementShiftEdge — for two legs v, w of S over one composite and a leg p
// of S' factoring it, the shifts at v and at w differ by α on the edge of v
// and w: the cocycle identity on the triangle (v, w, refined p).
var refinementShiftEdge = refinementShiftEdgeThm{family.Add(registry.ProofEntry{
	Name: "refinementShiftEdge",
	Key:  "prop_25c59ce7c256c605",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A,M). " +
			"∀F:(A→module_ops(B,D)). " +
			"∀res:(M→D→D). " +
			"∀S S':set(M). " +
			"∀ρ:(M→prod(M,M)). " +
			"∀α β:(prod(num,num→prod(M,M))→D). " +
			"∀v w p:prod(M,M).",
		Hypotheses: []string{
			"module_site_presheaf(R,C,F,res)",
			"S⊆C.morphisms",
			"S'⊆C.morphisms",
			"site_refinement(C,S,S',ρ)",
			"α∈cocycles(«cech»(S),1)",
			"β∈site_cech_terms(C,F,res,S',0)",
			"«cech»(S').d(0,β)=site_cech_refinement(C,F,S',ρ,α)",
			"«leg of»(S,v)",
			"«leg of»(S,w)",
			"«leg of»(S',p)",
			"C.source(snd(v))=C.source(snd(w))",
			"C.source(snd(v))=C.source(snd(p))",
			"«leg composite»(v)=«leg composite»(w)",
			"«leg composite»(v)=«leg composite»(p)",
		},
		Conclusion: "«N»(v).add(«N»(v).neg(«shift»(v,p)),«shift»(w,p))=α(«edge»(v,w))",
		Abbrev: Abbrev{
			{Name: "primitive", Text: "λp:prod(M,M). β(«single»(p))"},
			{Name: "N", Text: "λp:prod(M,M). F(C.source(snd(p)))"},
			{Name: "shift", Text: "λv:prod(M,M). λp:prod(M,M). " +
				"    «N»(v).add(«primitive»(p),«N»(v).neg(α(«edge»(v,«refined leg»(p)))))"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		S, SPrime *Expr[Set[M]],
		ρ *Arrow[M, Prod[M, M]],
		α, β *Arrow[overlapTuple, D],
		v, w, p *Expr[Prod[M, M]],
		given Fact,
	) {
		presheaf := b.Have(
			"the coefficients form a module presheaf",
			"module_site_presheaf(R,C,F,res)",
			By(given))
		cat := b.Have(
			"the base is a category",
			"category(C)",
			By(site.ModulePresheafSets.Read(presheaf), site.SitePresheafDef))
		on := b.Have(
			"the common source has a section module",
			"module_on(R,«N»(v))",
			By(
				given,
				category.MorphismEnds.Read(cat).AsFact().At(b.TermAs[M]("snd(v)")),
				Read(site.ModulePresheafModule, presheaf).At(b.TermAs[A]("C.source(snd(v))"))))
		refined := b.Have(
			"the refined leg has the common source and composite",
			"«leg of»(S,«refined leg»(p)) ∧ "+
				"C.source(snd(«refined leg»(p)))=C.source(snd(v)) ∧ "+
				"«leg composite»(«refined leg»(p))=«leg composite»(v)",
			By(cat, given, refinementLeg.At(C, S, SPrime, ρ, p)))
		p1 := b.TermAs[Prod[M, M]]("«refined leg»(p)")
		cochain := b.Have(
			"the cocycle belongs to degree one",
			"α∈site_cech_terms(C,F,res,S,1)",
			By(given, cech_complex.CechCocycleTerms.At(R, C, F, res, S, b.Ctx().Nat(1), α)))
		values := b.Have(
			"the cocycle gives section values on its active edges",
			"∀t:prod(num,num→prod(M,M)). t∈overlap_tuples(C,S,1) ⇒ α(t)∈F(overlap_source(C,t)).carrier",
			By(cochain, cech_complex.InSiteCechTerms.At(C, F, res, S, b.Ctx().Nat(1), α)))
		xIn := b.Have(
			"the edge of v and w has a value in the common section module",
			"α(«edge»(v,w))∈«N»(v).carrier",
			By(
				Normalized,
				given,
				refined,
				pairs.PairEta.At(v),
				pairs.PairEta.At(w),
				values.At(b.TermAs[overlapTuple]("«edge»(v,w)")),
				At(
					cech_complex.OneOverlapTuple,
					C,
					S,
					b.TermAs[M]("fst(v)"),
					b.TermAs[M]("fst(w)"),
					b.TermAs[M]("snd(v)"),
					b.TermAs[M]("snd(w)"))))
		yIn := b.Have(
			"the edge of w and the refined leg of p has a value in the common section module",
			"α(«edge»(w,«refined leg»(p)))∈«N»(v).carrier",
			By(
				Normalized,
				given,
				refined,
				pairs.PairEta.At(w),
				pairs.PairEta.At(p1),
				values.At(b.TermAs[overlapTuple]("«edge»(w,«refined leg»(p))")),
				At(
					cech_complex.OneOverlapTuple,
					C,
					S,
					b.TermAs[M]("fst(w)"),
					b.TermAs[M]("fst(«refined leg»(p))"),
					b.TermAs[M]("snd(w)"),
					b.TermAs[M]("snd(«refined leg»(p))"))))
		zIn := b.Have(
			"the edge of v and the refined leg of p has a value in the common section module",
			"α(«edge»(v,«refined leg»(p)))∈«N»(v).carrier",
			By(
				Normalized,
				given,
				refined,
				pairs.PairEta.At(v),
				pairs.PairEta.At(p1),
				values.At(b.TermAs[overlapTuple]("«edge»(v,«refined leg»(p))")),
				At(
					cech_complex.OneOverlapTuple,
					C,
					S,
					b.TermAs[M]("fst(v)"),
					b.TermAs[M]("fst(«refined leg»(p))"),
					b.TermAs[M]("snd(v)"),
					b.TermAs[M]("snd(«refined leg»(p))"))))
		uIn := b.Have(
			"the common primitive value is a section at the source",
			"«primitive»(p)∈«N»(v).carrier",
			By(
				Normalized,
				given,
				pairs.PairEta.At(p),
				cech_complex.ZeroOverlapTuple.At(C, SPrime, b.TermAs[M]("fst(p)"), b.TermAs[M]("snd(p)")),
				cech_complex.InSiteCechTerms.At(C, F, res, SPrime, b.Ctx().Nat(0), β)))
		triangle := b.Have(
			"the cocycle relates the shifts through the original edge",
			"«N»(v).add(α(«edge»(v,w)),α(«edge»(w,«refined leg»(p))))=α(«edge»(v,«refined leg»(p)))",
			By(Normalized, given, refined, refinementTriangleCocycle.At(R, C, F, res, S, α, v, w, p1)))
		b.Show(
			"subtract the two shifts using the common primitive",
			By(
				Normalized,
				given,
				on,
				uIn,
				xIn,
				yIn,
				zIn,
				triangle,
				At(
					refinementDifferenceOfShifts,
					R,
					b.TermAs[ModuleOps[B, D]]("«N»(v)"),
					b.TermAs[D]("«primitive»(p)"),
					b.TermAs[D]("α(«edge»(v,w))"),
					b.TermAs[D]("α(«edge»(w,«refined leg»(p)))"),
					b.TermAs[D]("α(«edge»(v,«refined leg»(p)))"))))
	}),
})}

// refinementShiftPull — the shift at a leg v of S and a factoring leg p of S'
// is a section over the source of v, and restricting it along k is the shift
// of the two legs pulled back along k: α and β are natural.
var refinementShiftPull = refinementShiftPullThm{family.Add(registry.ProofEntry{
	Name: "refinementShiftPull",
	Key:  "prop_cef0e2f06d8ec865",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A,M). " +
			"∀F:(A→module_ops(B,D)). " +
			"∀res:(M→D→D). " +
			"∀S S':set(M). " +
			"∀ρ:(M→prod(M,M)). " +
			"∀α β:(prod(num,num→prod(M,M))→D). " +
			"∀v p:prod(M,M).",
		Hypotheses: []string{
			"module_site_presheaf(R,C,F,res)",
			"S⊆C.morphisms",
			"S'⊆C.morphisms",
			"site_refinement(C,S,S',ρ)",
			"α∈cocycles(«cech»(S),1)",
			"β∈site_cech_terms(C,F,res,S',0)",
			"«cech»(S').d(0,β)=site_cech_refinement(C,F,S',ρ,α)",
			"«leg of»(S,v)",
			"«leg of»(S',p)",
			"C.source(snd(v))=C.source(snd(p))",
			"«leg composite»(v)=«leg composite»(p)",
		},
		Conclusion: "«shift»(v,p)∈«N»(v).carrier ∧ " +
			"(∀k:M. " +
			"    k∈C.morphisms ∧ C.target(k)=C.source(snd(v)) ⇒ " +
			"    res(k,«shift»(v,p))=«shift»(«pull leg»(v,k),«pull leg»(p,k)))",
		Abbrev: Abbrev{
			{Name: "primitive", Text: "λp:prod(M,M). β(«single»(p))"},
			{Name: "N", Text: "λp:prod(M,M). F(C.source(snd(p)))"},
			{Name: "shift", Text: "λv:prod(M,M). λp:prod(M,M). " +
				"    «N»(v).add(«primitive»(p),«N»(v).neg(α(«edge»(v,«refined leg»(p)))))"},
			{Name: "vertex", Text: "«single»(p)"},
			{Name: "joining edge", Text: "«edge»(v,«refined leg»(p))"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		S, SPrime *Expr[Set[M]],
		ρ *Arrow[M, Prod[M, M]],
		α, β *Arrow[overlapTuple, D],
		v, p *Expr[Prod[M, M]],
		given Fact,
	) {
		presheaf := b.Have(
			"the coefficients form a module presheaf",
			"module_site_presheaf(R,C,F,res)",
			By(given))
		cat := b.Have(
			"the base is a category",
			"category(C)",
			By(site.ModulePresheafSets.Read(presheaf), site.SitePresheafDef))
		local := b.Have(
			"the common source has a section module",
			"module_on(R,«N»(v))",
			By(
				given,
				category.MorphismEnds.Read(cat).AsFact().At(b.TermAs[M]("snd(v)")),
				Read(site.ModulePresheafModule, presheaf).At(b.TermAs[A]("C.source(snd(v))"))))
		one, zero := b.Ctx().Nat(1), b.Ctx().Nat(0)
		p1 := b.TermAs[Prod[M, M]]("«refined leg»(p)")
		refined := b.Have(
			"the refined leg has the common source and composite",
			"«leg of»(S,«refined leg»(p)) ∧ "+
				"C.source(snd(«refined leg»(p)))=C.source(snd(v)) ∧ "+
				"«leg composite»(«refined leg»(p))=«leg composite»(v)",
			By(cat, given, refinementLeg.At(C, S, SPrime, ρ, p)))
		f, g := b.TermAs[M]("fst(p)"), b.TermAs[M]("snd(p)")
		vertex := b.Have(
			"the lift gives a zero tuple over the common source",
			"«vertex»∈overlap_tuples(C,S',0) ∧ overlap_source(C,«vertex»)=C.source(snd(v))",
			By(Normalized, given, pairs.PairEta.At(p), cech_complex.ZeroOverlapTuple.At(C, SPrime, f, g)))
		join := b.Have(
			"the joining edge lives over the common source",
			"«joining edge»∈overlap_tuples(C,S,1) ∧ overlap_source(C,«joining edge»)=C.source(snd(v))",
			By(
				Normalized,
				given,
				refined,
				pairs.PairEta.At(v),
				pairs.PairEta.At(p1),
				At(
					cech_complex.OneOverlapTuple,
					C,
					S,
					b.TermAs[M]("fst(v)"),
					b.TermAs[M]("fst(«refined leg»(p))"),
					b.TermAs[M]("snd(v)"),
					b.TermAs[M]("snd(«refined leg»(p))"))))
		αIn := b.Have(
			"the cocycle is a degree-one cochain",
			"α∈site_cech_terms(C,F,res,S,1)",
			By(given, cech_complex.CechCocycleTerms.At(R, C, F, res, S, one, α)))
		a, aIn := b.TermAs[D]("α(«joining edge»)"), b.Have(
			"the joining edge value is a section",
			"α(«joining edge»)∈«N»(v).carrier",
			By(join, αIn, cech_complex.InSiteCechTerms.At(C, F, res, S, one, α)))
		c, cIn := b.TermAs[D]("«primitive»(p)"), b.Have(
			"the vertex value is a section",
			"«primitive»(p)∈«N»(v).carrier",
			By(given, vertex, cech_complex.InSiteCechTerms.At(C, F, res, SPrime, zero, β)))
		gp := module.AddGroupOn.Read(local)
		negIn := b.Have(
			"the negative joining value lies in the common section module",
			"«N»(v).neg(α(«joining edge»))∈«N»(v).carrier",
			By(aIn, group.InvIn.Read(gp).AsFact().At(a)))
		b.Show(
			"the shifted primitive is a natural section at every compatible pair",
			SplitConj(
				Case(
					"the shifted primitive remains a section",
					By(cIn, negIn, group.MulIn.Read(gp).AsFact().At(c, b.TermAs[D]("«N»(v).neg(α(«joining edge»))")))),
				Case(
					"its restriction is the shifted primitive of the pulled legs",
					Derive(func(d *Argument) {
						k := d.FixAs[M]("k")
						arrow := d.Assume()
						pulled := d.Have(
							"the pulled first leg has source the source of k",
							"C.source(snd(«pull leg»(v,k)))=C.source(k)",
							By(cat, given, arrow, refinementPullLeg.At(C, S, v, k)))
						linear := d.Have(
							"restriction is linear between the two coefficient modules",
							"module_homomorphism(R,«N»(v),«N»(«pull leg»(v,k)),res(k))",
							By(arrow, pulled, Read(site.ModulePresheafLinear, presheaf).At(k)))
						naturalVertex := d.Have(
							"the primitive at the pulled lift is the restricted primitive",
							"res(k,«primitive»(p))=«primitive»(«pull leg»(p,k))",
							By(
								Normalized,
								given,
								vertex,
								arrow,
								pairs.PairEta.At(p),
								cech_complex.OverlapZeroTuplePrecompose.At(C, f, g, k),
								cech_complex.InSiteCechTerms.At(C, F, res, SPrime, zero, β)))
						naturalEdge := d.Have(
							"the joining value at the pulled legs is the restricted edge value",
							"res(k,α(«joining edge»))=α(«edge»(«pull leg»(v,k),«refined leg»(«pull leg»(p,k))))",
							By(
								Normalized,
								cat,
								given,
								αIn,
								join,
								arrow,
								refinementEdgePull.At(C, v, p1, k),
								refinementPullRefinedLeg.At(C, S, SPrime, ρ, p, k),
								cech_complex.InSiteCechTerms.At(C, F, res, S, one, α)))
						d.Show(
							"linearity and the two evaluation laws allow restriction inside the difference",
							By(
								cIn,
								aIn,
								negIn,
								naturalVertex,
								naturalEdge,
								module_homomorphism.HomAdd.Read(linear).AsFact().At(
									c, d.TermAs[D]("«N»(v).neg(α(«joining edge»))")),
								module_homomorphism.HomNeg.Read(linear).AsFact().At(a)))
					})),
			))
	}),
})}

// refinementShiftIndependent — the shift does not depend on the factoring leg
// of S': for two of them p and q the change in β is α on the edge of the
// refined legs, which the cocycle identity cancels.
var refinementShiftIndependent = refinementShiftIndependentThm{family.Add(registry.ProofEntry{
	Name: "refinementShiftIndependent",
	Key:  "prop_58e490e4375b2f39",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A,M). " +
			"∀F:(A→module_ops(B,D)). " +
			"∀res:(M→D→D). " +
			"∀S S':set(M). " +
			"∀ρ:(M→prod(M,M)). " +
			"∀α β:(prod(num,num→prod(M,M))→D). " +
			"∀v p q:prod(M,M).",
		Hypotheses: []string{
			"module_site_presheaf(R,C,F,res)",
			"S⊆C.morphisms",
			"S'⊆C.morphisms",
			"site_refinement(C,S,S',ρ)",
			"α∈cocycles(«cech»(S),1)",
			"β∈site_cech_terms(C,F,res,S',0)",
			"«cech»(S').d(0,β)=site_cech_refinement(C,F,S',ρ,α)",
			"«leg of»(S,v)",
			"«leg of»(S',p)",
			"«leg of»(S',q)",
			"C.source(snd(v))=C.source(snd(p))",
			"C.source(snd(v))=C.source(snd(q))",
			"«leg composite»(v)=«leg composite»(p)",
			"«leg composite»(v)=«leg composite»(q)",
		},
		Conclusion: "«shift»(v,p)=«shift»(v,q)",
		Abbrev: Abbrev{
			{Name: "primitive", Text: "λp:prod(M,M). β(«single»(p))"},
			{Name: "N", Text: "λp:prod(M,M). F(C.source(snd(p)))"},
			{Name: "shift", Text: "λv:prod(M,M). λp:prod(M,M). " +
				"    «N»(v).add(«primitive»(p),«N»(v).neg(α(«edge»(v,«refined leg»(p)))))"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		S, SPrime *Expr[Set[M]],
		ρ *Arrow[M, Prod[M, M]],
		α, β *Arrow[overlapTuple, D],
		v, p, q *Expr[Prod[M, M]],
		given Fact,
	) {
		presheaf := b.Have(
			"the coefficients form a module presheaf",
			"module_site_presheaf(R,C,F,res)",
			By(given))
		cat := b.Have(
			"the base is a category",
			"category(C)",
			By(site.ModulePresheafSets.Read(presheaf), site.SitePresheafDef))
		on := b.Have(
			"the common source has a section module",
			"module_on(R,«N»(v))",
			By(
				given,
				category.MorphismEnds.Read(cat).AsFact().At(b.TermAs[M]("snd(v)")),
				Read(site.ModulePresheafModule, presheaf).At(b.TermAs[A]("C.source(snd(v))"))))
		left := b.Have(
			"the refined leg of p keeps the source and the composite",
			"«leg of»(S,«refined leg»(p)) ∧ "+
				"C.source(snd(«refined leg»(p)))=C.source(snd(v)) ∧ "+
				"«leg composite»(«refined leg»(p))=«leg composite»(v)",
			By(cat, given, refinementLeg.At(C, S, SPrime, ρ, p)))
		right := b.Have(
			"so does the refined leg of q",
			"«leg of»(S,«refined leg»(q)) ∧ "+
				"C.source(snd(«refined leg»(q)))=C.source(snd(v)) ∧ "+
				"«leg composite»(«refined leg»(q))=«leg composite»(v)",
			By(cat, given, refinementLeg.At(C, S, SPrime, ρ, q)))
		refinedP := b.TermAs[Prod[M, M]]("«refined leg»(p)")
		refinedQ := b.TermAs[Prod[M, M]]("«refined leg»(q)")
		edgeValues := b.Have(
			"the cocycle gives section values on its active edges",
			"∀t:prod(num,num→prod(M,M)). t∈overlap_tuples(C,S,1) ⇒ α(t)∈F(overlap_source(C,t)).carrier",
			Derive(func(c *Argument) {
				one := c.Ctx().Nat(1)
				cochain := c.Have(
					"the cocycle belongs to degree one",
					"α∈site_cech_terms(C,F,res,S,1)",
					By(given, cech_complex.CechCocycleTerms.At(R, C, F, res, S, one, α)))
				c.Show(
					"a cochain gives local sections",
					By(cochain, cech_complex.InSiteCechTerms.At(C, F, res, S, one, α)))
			}))
		aIn := b.Have(
			"the edge of v and the refined leg of p has a value in the common section module",
			"α(«edge»(v,«refined leg»(p)))∈«N»(v).carrier",
			By(
				Normalized,
				given,
				left,
				right,
				pairs.PairEta.At(v),
				pairs.PairEta.At(refinedP),
				edgeValues.At(b.TermAs[overlapTuple]("«edge»(v,«refined leg»(p))")),
				At(
					cech_complex.OneOverlapTuple,
					C,
					S,
					b.TermAs[M]("fst(v)"),
					b.TermAs[M]("fst(«refined leg»(p))"),
					b.TermAs[M]("snd(v)"),
					b.TermAs[M]("snd(«refined leg»(p))"))))
		wIn := b.Have(
			"the edge of the two refined legs has a value in the common section module",
			"α(«edge»(«refined leg»(p),«refined leg»(q)))∈«N»(v).carrier",
			By(
				Normalized,
				given,
				left,
				right,
				pairs.PairEta.At(refinedP),
				pairs.PairEta.At(refinedQ),
				edgeValues.At(b.TermAs[overlapTuple]("«edge»(«refined leg»(p),«refined leg»(q))")),
				At(
					cech_complex.OneOverlapTuple,
					C,
					S,
					b.TermAs[M]("fst(«refined leg»(p))"),
					b.TermAs[M]("fst(«refined leg»(q))"),
					b.TermAs[M]("snd(«refined leg»(p))"),
					b.TermAs[M]("snd(«refined leg»(q))"))))
		uIn := b.Have(
			"the primitive at p is a section over the common source",
			"«primitive»(p)∈«N»(v).carrier",
			By(
				Normalized,
				given,
				pairs.PairEta.At(p),
				cech_complex.ZeroOverlapTuple.At(C, SPrime, b.TermAs[M]("fst(p)"), b.TermAs[M]("snd(p)")),
				cech_complex.InSiteCechTerms.At(C, F, res, SPrime, b.Ctx().Nat(0), β)))
		vIn := b.Have(
			"so is the primitive at q",
			"«primitive»(q)∈«N»(v).carrier",
			By(
				Normalized,
				given,
				pairs.PairEta.At(q),
				cech_complex.ZeroOverlapTuple.At(C, SPrime, b.TermAs[M]("fst(q)"), b.TermAs[M]("snd(q)")),
				cech_complex.InSiteCechTerms.At(C, F, res, SPrime, b.Ctx().Nat(0), β)))
		difference := b.Have(
			"the change in the primitive is the value on the refined edge",
			"«N»(v).add(«N»(v).neg(«primitive»(p)),«primitive»(q))=α( "+
				"    «edge»(«refined leg»(p),«refined leg»(q)))",
			By(Normalized, given, refinementCoboundaryCoordinates.At(R, C, F, res, S, SPrime, ρ, α, β, p, q)))
		triangle := b.Have(
			"the shift changes by the same edge value",
			"«N»(v).add(α(«edge»(v,«refined leg»(p))),α(«edge»(«refined leg»(p),«refined leg»(q))))=α( "+
				"    «edge»(v,«refined leg»(q)))",
			By(
				Normalized,
				given,
				left,
				right,
				refinementTriangleCocycle.At(R, C, F, res, S, α, v, refinedP, refinedQ)))
		b.Show(
			"subtracting the two shifts cancels the common change",
			By(
				on,
				uIn,
				vIn,
				aIn,
				wIn,
				difference,
				triangle,
				refinementShiftDifference.At(R,
					b.TermAs[ModuleOps[B, D]]("«N»(v)"), b.TermAs[D]("«primitive»(p)"), b.TermAs[D]("«primitive»(q)"),
					b.TermAs[D]("α(«edge»(v,«refined leg»(p)))"), b.TermAs[D]("α(«edge»(v,«refined leg»(q)))"),
					b.TermAs[D]("α(«edge»(«refined leg»(p),«refined leg»(q)))"))))
	}),
})}

// refinementShiftsAgreeOnPullback — two shifts over a member f of S, along legs
// k and l, agree when restricted to a common refinement of k and l: both
// become the shift of one pulled-back leg.
var refinementShiftsAgreeOnPullback = refinementShiftsAgreeOnPullbackThm{family.Add(registry.ProofEntry{
	Name: "refinementShiftsAgreeOnPullback",
	Key:  "prop_39ebe7f6aa07796d",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A,M). " +
			"∀F:(A→module_ops(B,D)). " +
			"∀res:(M→D→D). " +
			"∀S S':set(M). " +
			"∀ρ:(M→prod(M,M)). " +
			"∀α β:(prod(num,num→prod(M,M))→D). " +
			"∀f k l a b:M. " +
			"∀p q:prod(M,M).",
		Hypotheses: []string{
			"module_site_presheaf(R,C,F,res)",
			"S⊆C.morphisms",
			"S'⊆C.morphisms",
			"site_refinement(C,S,S',ρ)",
			"α∈cocycles(«cech»(S),1)",
			"β∈site_cech_terms(C,F,res,S',0)",
			"«cech»(S').d(0,β)=site_cech_refinement(C,F,S',ρ,α)",
			"f∈S",
			"k∈C.morphisms",
			"l∈C.morphisms",
			"C.target(k)=C.source(f)",
			"C.target(l)=C.source(f)",
			"«factorizes»(k,p)",
			"«factorizes»(l,q)",
			"a∈C.morphisms",
			"b∈C.morphisms",
			"C.target(a)=C.source(k)",
			"C.target(b)=C.source(l)",
			"C.source(a)=C.source(b)",
			"C.compose(k,a)=C.compose(l,b)",
		},
		Conclusion: "res(a,«shift»((f,k),p))=res(b,«shift»((f,l),q))",
		Abbrev: Abbrev{
			{Name: "primitive", Text: "λp:prod(M,M). β(«single»(p))"},
			{Name: "N", Text: "λp:prod(M,M). F(C.source(snd(p)))"},
			{Name: "shift", Text: "λv:prod(M,M). λp:prod(M,M). " +
				"    «N»(v).add(«primitive»(p),«N»(v).neg(α(«edge»(v,«refined leg»(p)))))"},
			{Name: "factorizes", Text: "λk:M. λp:prod(M,M). " +
				"    «leg of»(S',p) ∧ C.source(snd(p))=C.source(k) ∧ «leg composite»(p)=C.compose(f,k)"},
		},
	}, func(
		arg *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		S, SPrime *Expr[Set[M]],
		ρ *Arrow[M, Prod[M, M]],
		α, β *Arrow[overlapTuple, D],
		f, k, l, a, b *Expr[M],
		p, q *Expr[Prod[M, M]],
		given Fact,
	) {
		cat := arg.Have(
			"the base is a category",
			"category(C)",
			By(
				given,
				site.ModuleSitePresheafDef.At(R, C, F, res),
				site.SitePresheafDef.At(C, arg.TermAs[Fun2[A, D, Bool]]("λW:A. F(W).carrier"), res)))
		v, w := arg.TermAs[Prod[M, M]]("(f,k)"), arg.TermAs[Prod[M, M]]("(f,l)")
		va := arg.TermAs[Prod[M, M]]("«pull leg»((f,k),a)")
		pa, qb := arg.TermAs[Prod[M, M]]("«pull leg»(p,a)"), arg.TermAs[Prod[M, M]]("«pull leg»(q,b)")
		pullFirst := arg.Have(
			"the first restriction is the shift of the pulled legs",
			"res(a,«shift»((f,k),p))=«shift»(«pull leg»((f,k),a),«pull leg»(p,a))",
			By(
				Normalized,
				given,
				pairs.Fst.At(f, k),
				pairs.Snd.At(f, k),
				refinementShiftPull.At(R, C, F, res, S, SPrime, ρ, α, β, v, p)))
		pullSecond := arg.Have(
			"the second restriction is the shift of the pulled legs",
			"res(b,«shift»((f,l),q))=«shift»(«pull leg»((f,l),b),«pull leg»(q,b))",
			By(
				Normalized,
				given,
				pairs.Fst.At(f, l),
				pairs.Snd.At(f, l),
				refinementShiftPull.At(R, C, F, res, S, SPrime, ρ, α, β, w, q)))
		baseFirst := arg.Have(
			"the first pair of pulled legs remains compatible",
			"«leg of»(S,«pull leg»((f,k),a)) ∧ "+
				"«leg of»(S',«pull leg»(p,a)) ∧ "+
				"C.source(snd(«pull leg»((f,k),a)))=C.source(a) ∧ "+
				"C.source(snd(«pull leg»(p,a)))=C.source(a) ∧ "+
				"«leg composite»(«pull leg»((f,k),a))=«leg composite»(«pull leg»(p,a))",
			By(
				Normalized,
				cat,
				given,
				pairs.Fst.At(f, k),
				pairs.Snd.At(f, k),
				refinementPullLeg.At(C, S, v, a),
				refinementPullLeg.At(C, SPrime, p, a)))
		baseSecond := arg.Have(
			"the second pair of pulled legs remains compatible",
			"«leg of»(S,«pull leg»((f,l),b)) ∧ "+
				"«leg of»(S',«pull leg»(q,b)) ∧ "+
				"C.source(snd(«pull leg»((f,l),b)))=C.source(b) ∧ "+
				"C.source(snd(«pull leg»(q,b)))=C.source(b) ∧ "+
				"«leg composite»(«pull leg»((f,l),b))=«leg composite»(«pull leg»(q,b))",
			By(
				Normalized,
				cat,
				given,
				pairs.Fst.At(f, l),
				pairs.Snd.At(f, l),
				refinementPullLeg.At(C, S, w, b),
				refinementPullLeg.At(C, SPrime, q, b)))
		same := arg.Have(
			"the pulled legs to the original cover member are equal",
			"«pull leg»((f,k),a)=«pull leg»((f,l),b)",
			Simp(Fwd(pairs.Fst), Fwd(pairs.Snd)),
			By(given))
		shift := arg.Have(
			"both choices give the same shift over the pulled source",
			"«shift»(«pull leg»((f,k),a),«pull leg»(p,a))=«shift»(«pull leg»((f,k),a),«pull leg»(q,b))",
			By(
				Normalized,
				given,
				baseFirst,
				baseSecond,
				same,
				refinementShiftIndependent.At(R, C, F, res, S, SPrime, ρ, α, β, va, pa, qb)))
		arg.Show(
			"naturality and independence identify the two restrictions",
			By(Normalized, pullFirst, pullSecond, same, shift))
	}),
})}

// refinementCoboundaryCoordinates — on two legs p, q of S' over one composite,
// β(q) − β(p) is α on the edge of the refined legs, since d(β) is the
// refinement of α.
var refinementCoboundaryCoordinates = refinementCoboundaryCoordinatesThm{family.Add(registry.ProofEntry{
	Name: "refinementCoboundaryCoordinates",
	Key:  "prop_fc16d2247bec9970",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A,M). " +
			"∀F:(A→module_ops(B,D)). " +
			"∀res:(M→D→D). " +
			"∀S S':set(M). " +
			"∀ρ:(M→prod(M,M)). " +
			"∀α β:(prod(num,num→prod(M,M))→D). " +
			"∀p q:prod(M,M).",
		Hypotheses: []string{
			"module_site_presheaf(R,C,F,res)",
			"S⊆C.morphisms",
			"S'⊆C.morphisms",
			"site_refinement(C,S,S',ρ)",
			"α∈cocycles(«cech»(S),1)",
			"β∈site_cech_terms(C,F,res,S',0)",
			"«cech»(S').d(0,β)=site_cech_refinement(C,F,S',ρ,α)",
			"«leg of»(S',p)",
			"«leg of»(S',q)",
			"C.source(snd(p))=C.source(snd(q))",
			"«leg composite»(p)=«leg composite»(q)",
		},
		Conclusion: "«N»(p).add(«N»(p).neg(«primitive»(p)),«primitive»(q))=α( " +
			"    «edge»(«refined leg»(p),«refined leg»(q)))",
		Abbrev: Abbrev{
			{Name: "primitive", Text: "λp:prod(M,M). β(«single»(p))"},
			{Name: "N", Text: "λp:prod(M,M). F(C.source(snd(p)))"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		S, SPrime *Expr[Set[M]],
		ρ *Arrow[M, Prod[M, M]],
		α, β *Arrow[overlapTuple, D],
		p, q *Expr[Prod[M, M]],
		given Fact,
	) {
		one := b.Ctx().Nat(1)
		h := b.Have(
			"the source is a module presheaf",
			"module_site_presheaf(R,C,F,res)",
			By(given))
		cat := b.Have(
			"the base is a category",
			"category(C)",
			By(
				h,
				site.ModuleSitePresheafDef.At(R, C, F, res),
				site.SitePresheafDef.At(C, b.TermAs[Fun2[A, D, Bool]]("λW:A. F(W).carrier"), res)))
		cochain := b.Have(
			"the cocycle is a degree-one source cochain",
			"α∈site_cech_terms(C,F,res,S,1)",
			By(given, cech_complex.CechCocycleTerms.At(R, C, F, res, S, one, α)))
		edge := b.TermAs[overlapTuple]("«edge»(p,q)")
		shape := b.Have(
			"the edge is a refining pair with the two prescribed vertices",
			"«edge»(p,q)∈overlap_tuples(C,S',1) ∧ "+
				"overlap_source(C,«edge»(p,q))=C.source(snd(p)) ∧ "+
				"overlap_delete(«edge»(p,q),0)=«single»(q) ∧ "+
				"overlap_delete(«edge»(p,q),1)=«single»(p)",
			By(
				Normalized,
				given,
				pairs.PairEta.At(p),
				pairs.PairEta.At(q),
				cech_complex.OneOverlapTuple.At(C, SPrime,
					b.TermAs[M]("fst(p)"), b.TermAs[M]("fst(q)"), b.TermAs[M]("snd(p)"), b.TermAs[M]("snd(q)"))))
		diff := b.Have(
			"the differential computes the signed difference on this edge",
			"«cech»(S').d(0,β,«edge»(p,q))=«N»(p).add(«N»(p).neg(«primitive»(p)),«primitive»(q))",
			By(given, shape, cech_complex.CechZeroDifferentialFormula.At(R, C, F, res, SPrime, β, edge)))
		mapped := b.Have(
			"the refinement reads the two refined legs",
			"site_cech_refinement(C,F,S',ρ,α,«edge»(p,q))=α(«edge»(«refined leg»(p),«refined leg»(q)))",
			By(
				cat,
				given,
				shape,
				cochain,
				CechRefinementAtDegree.At(C, F, res, S, SPrime, ρ, one, α, edge),
				refinementEdgeRead.At(C, ρ, p, q)))
		b.Show(
			"the primitive equation identifies the two evaluations",
			By(Normalized, given, diff, mapped))
	}),
})}

// refinementMemberSection — over a member f of S the shifts glue: pulling S'
// back along f covers the source of f, the shifts agree on overlaps, and the
// glued section restricts to the shift along every factoring leg.
var refinementMemberSection = refinementMemberSectionThm{family.Add(registry.ProofEntry{
	Name: "refinementMemberSection",
	Key:  "prop_664b0cd31025b6e2",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A,M). " +
			"∀F:(A→module_ops(B,D)). " +
			"∀res:(M→D→D). " +
			"∀S S':set(M). " +
			"∀ρ:(M→prod(M,M)). " +
			"∀α β:(prod(num,num→prod(M,M))→D). " +
			"∀J:(A→set(set(M))). " +
			"∀U:A. " +
			"∀f:M.",
		Hypotheses: []string{
			"module_site_presheaf(R,C,F,res)",
			"S⊆C.morphisms",
			"S'⊆C.morphisms",
			"site_refinement(C,S,S',ρ)",
			"α∈cocycles(«cech»(S),1)",
			"β∈site_cech_terms(C,F,res,S',0)",
			"«cech»(S').d(0,β)=site_cech_refinement(C,F,S',ρ,α)",
			"coverage(C,J)",
			"module_site_sheaf(R,C,J,F,res)",
			"U∈C.objects",
			"∀g:M. g∈S ⇒ C.target(g)=U",
			"S'∈J(U)",
			"f∈S",
		},
		Conclusion: "∃s:D. " +
			"    s∈F(C.source(f)).carrier ∧ " +
			"    (∀k:M. ∀p:prod(M,M). " +
			"        k∈C.morphisms ∧ C.target(k)=C.source(f) ∧ «factorizes»(k,p) ⇒ res(k,s)=«shift»((f,k),p))",
		Abbrev: Abbrev{
			{Name: "primitive", Text: "λp:prod(M,M). β(«single»(p))"},
			{Name: "N", Text: "λp:prod(M,M). F(C.source(snd(p)))"},
			{Name: "shift", Text: "λv:prod(M,M). λp:prod(M,M). " +
				"    «N»(v).add(«primitive»(p),«N»(v).neg(α(«edge»(v,«refined leg»(p)))))"},
			{Name: "factorizes", Text: "λk:M. λp:prod(M,M). " +
				"    «leg of»(S',p) ∧ C.source(snd(p))=C.source(k) ∧ «leg composite»(p)=C.compose(f,k)"},
			{Name: "choice", Text: "λk:M. εp:prod(M,M). «factorizes»(k,p)"},
			{Name: "local", Text: "λk:M. «shift»((f,k),«choice»(k))"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		S, SPrime *Expr[Set[M]],
		ρ *Arrow[M, Prod[M, M]],
		α, β *Arrow[overlapTuple, D],
		J *Arrow2[A, Set[M], Bool],
		U *Expr[A],
		f *Expr[M],
		given Fact,
	) {
		coverage := b.Have(
			"C has the given coverage",
			"coverage(C,J)",
			By(given))
		covers := b.Conjuncts(
			b.Unfolded(coverage, site.CoverageDef),
			"the category",
			"covering arrows",
			"identities",
			"pullbacks",
			"composition")
		sheaf := b.Have(
			"the section carriers form a sheaf",
			"site_sheaf(C,J,λW:A. F(W).carrier,res)",
			By(given, site.ModuleSiteSheafDef.At(R, C, J, F, res)))
		sheafLaws := b.Conjuncts(
			b.Unfolded(sheaf, site.SiteSheafDef),
			"the carrier presheaf",
			"separatedness",
			"gluing")
		presheaf := b.Conjuncts(
			b.Unfolded(sheafLaws[0], site.SitePresheafDef),
			"the category of the presheaf",
			"restrictions are closed",
			"identity law",
			"composition law")
		V := b.TermAs[A]("C.source(f)")
		fArrow := b.Have(
			"f is a morphism into U",
			"f∈C.morphisms ∧ C.target(f)=U",
			BySets(given))
		fSource := b.Have(
			"the source of f is a site object",
			"C.source(f)∈C.objects",
			By(fArrow, category.MorphismEnds.Read(covers[0]).AsFact().At(f)))
		T, Tdata := b.ObtainAs[Set[M]](
			"pull back the refining cover along f",
			"∃T:set(M). "+
				"    T∈J(C.source(f)) ∧ "+
				"    (∀k:M. "+
				"        k∈T ⇒ "+
				"        ∃h l:M. "+
				"            h∈S' ∧ "+
				"            l∈C.morphisms ∧ "+
				"            C.source(l)=C.source(k) ∧ "+
				"            C.target(l)=C.source(h) ∧ "+
				"            C.compose(h,l)=C.compose(f,k))",
			By(given, fArrow, covers[3].At(U, SPrime, f)))
		Tparts := b.Conjuncts(
			Tdata,
			"the pulled cover",
			"the factorizations through its members")
		arrows := b.Have(
			"the pulled members are arrows into the source of f",
			"∀k:M. k∈T ⇒ k∈C.morphisms ∧ C.target(k)=C.source(f)",
			Derive(func(c *Argument) {
				k := c.FixAs[M]("k")
				c.Show(
					"read the coverage law at the member",
					By(c.Assume(), fSource, Tparts[0], covers[1].At(V, T, k)))
			}))
		choices := b.Have(
			"the chosen lift realizes the same composite",
			"∀k:M. k∈T ⇒ «factorizes»(k,«choice»(k))",
			Derive(func(c *Argument) {
				k := c.FixAs[M]("k")
				kIn := c.Assume()
				exists := c.Have(
					"a refining lift exists through the given member",
					"∃p:prod(M,M). «factorizes»(k,p)",
					Derive(func(d *Argument) {
						_, _, lift := d.Obtain2As[M, M](
							"choose the member and its lift",
							"∃h l:M. "+
								"    h∈S' ∧ "+
								"    l∈C.morphisms ∧ "+
								"    C.source(l)=C.source(k) ∧ "+
								"    C.target(l)=C.source(h) ∧ "+
								"    C.compose(h,l)=C.compose(f,k)",
							By(kIn, Tparts[1].At(k)))
						d.Take(d.TermAs[Prod[M, M]]("(h,l)"))
						d.Show(
							"pack the factoring pair",
							Simp(Fwd(pairs.Fst), Fwd(pairs.Snd)),
							By(lift))
					}))
				c.Show(
					"the chosen factorization has the required equations",
					By(exists))
			}))
		locals := b.Have(
			"the local shifts are sections over the pulled cover",
			"∀k:M. k∈T ⇒ «local»(k)∈F(C.source(k)).carrier",
			Derive(func(c *Argument) {
				k := c.FixAs[M]("k")
				c.Show(
					"the shifted primitive is a section over the common source",
					By(
						Normalized,
						given,
						c.Assume(),
						arrows.At(k),
						choices.At(k),
						pairs.Fst.At(f, k),
						pairs.Snd.At(f, k),
						At(
							refinementShiftPull,
							R,
							C,
							F,
							res,
							S,
							SPrime,
							ρ,
							α,
							β,
							c.TermAs[Prod[M, M]]("(f,k)"),
							c.TermAs[Prod[M, M]]("«choice»(k)"))))
			}))
		match := b.Have(
			"the local shifts agree over every overlap of the pulled cover",
			Statement{
				Binders: "∀k l a b:M.",
				Hypotheses: []string{
					"k ∈ T",
					"l ∈ T",
					"a ∈ C.morphisms",
					"b ∈ C.morphisms",
					"C.target(a) = C.source(k)",
					"C.target(b) = C.source(l)",
					"C.source(a) = C.source(b)",
					"C.compose(k, a) = C.compose(l, b)",
				},
				Conclusion: "res(a, «local»(k)) = res(b, «local»(l))",
			},
			Derive(func(c *Argument) {
				k, l, a, b := c.FixAs[M]("k"), c.FixAs[M]("l"), c.FixAs[M]("a"), c.FixAs[M]("b")
				c.Show(
					"the pulled shifts agree on the common composite",
					By(
						given,
						c.Assume(),
						arrows.At(k),
						arrows.At(l),
						choices.At(k),
						choices.At(l),
						refinementShiftsAgreeOnPullback.At(R, C, F, res, S, SPrime, ρ, α, β, f, k, l, a, b,
							c.TermAs[Prod[M, M]]("«choice»(k)"), c.TermAs[Prod[M, M]]("«choice»(l)"))))
			}))
		glue, glued := b.ObtainAs[D](
			"glue these shifts over the source of f",
			"∃s:D. s∈F(C.source(f)).carrier ∧ (∀k:M. k∈T ⇒ res(k,s)=«local»(k))",
			By(fSource, Tparts[0], locals, match, sheafLaws[2].At(V, T, b.TermAs[Fun[M, D]]("«local»"))))
		glueParts := b.Conjuncts(
			glued,
			"the glued section",
			"its cover restrictions")
		b.Take(glue)
		b.Show(
			"the section has all prescribed restrictions",
			SplitConj(
				Case(
					"it is a section on the source of f",
					By(glueParts[0])),
				Case(
					"it realizes an arbitrary factoring lift",
					Derive(func(c *Argument) {
						k, p := c.FixAs[M]("k"), c.FixAs[Prod[M, M]]("p")
						lift := c.Assume()
						W := c.TermAs[A]("C.source(k)")
						left, right := c.TermAs[D]("res(k,s)"), c.TermAs[D]("«shift»((f,k),p)")
						elements := c.Have(
							"both sides are sections over the source of k",
							"res(k,s)∈F(C.source(k)).carrier ∧ «shift»((f,k),p)∈F(C.source(k)).carrier",
							By(
								Normalized,
								given,
								lift,
								glueParts[0],
								presheaf[1].At(k, glue),
								pairs.Fst.At(f, k),
								pairs.Snd.At(f, k),
								refinementShiftPull.At(R, C, F, res, S, SPrime, ρ, α, β, c.TermAs[Prod[M, M]]("(f,k)"), p)))
						Wo := c.Have(
							"the source of k is an object",
							"C.source(k)∈C.objects",
							By(lift, category.MorphismEnds.Read(covers[0]).AsFact().At(k)))
						L, Ldata := c.ObtainAs[Set[M]](
							"pull back the gluing cover along k",
							"∃L:set(M). "+
								"    L∈J(C.source(k)) ∧ "+
								"    (∀w:M. "+
								"        w∈L ⇒ "+
								"        ∃l m:M. "+
								"            l∈T ∧ "+
								"            m∈C.morphisms ∧ "+
								"            C.source(m)=C.source(w) ∧ "+
								"            C.target(m)=C.source(l) ∧ "+
								"            C.compose(l,m)=C.compose(k,w))",
							By(fSource, Tparts[0], lift, covers[3].At(V, T, k)))
						agree := c.Have(
							"the two sections agree over each member of the pullback cover",
							"∀w:M. w∈L ⇒ res(w,res(k,s))=res(w,«shift»((f,k),p))",
							Derive(func(d *Argument) {
								w := d.FixAs[M]("w")
								in := d.Assume()
								wArrow := d.Have(
									"w is an arrow into the source of k",
									"w∈C.morphisms ∧ C.target(w)=C.source(k)",
									By(Wo, in, Ldata, covers[1].At(W, L, w)))
								l, m, lm := d.Obtain2As[M, M](
									"choose the factoring arrows of w",
									"∃l m:M. "+
										"    l∈T ∧ "+
										"    m∈C.morphisms ∧ "+
										"    C.source(m)=C.source(w) ∧ "+
										"    C.target(m)=C.source(l) ∧ "+
										"    C.compose(l,m)=C.compose(k,w)",
									By(in, Ldata))
								compose := d.Have(
									"the glue restricts along the alternative factorization",
									"res(w,res(k,s))=res(m,«local»(l))",
									By(
										Normalized,
										lift,
										wArrow,
										lm,
										glueParts[0],
										arrows.At(l),
										glueParts[1].At(l),
										presheaf[3].At(w, k, glue),
										presheaf[3].At(m, l, glue)))
								shift := d.Have(
									"the two local shifts agree over this factorization",
									"res(w,«shift»((f,k),p))=res(m,«local»(l))",
									By(
										Normalized,
										given,
										lift,
										wArrow,
										lm,
										arrows.At(l),
										choices.At(l),
										At(
											refinementShiftsAgreeOnPullback,
											R,
											C,
											F,
											res,
											S,
											SPrime,
											ρ,
											α,
											β,
											f,
											k,
											l,
											w,
											m,
											p,
											d.TermAs[Prod[M, M]]("«choice»(l)"))))
								d.Show(
									"both restrictions agree with the indicated local section",
									By(compose, shift))
							}))
						c.Show(
							"separatedness on the pullback cover identifies the two sections",
							By(Wo, Ldata, elements, agree, sheafLaws[1].At(W, L, left, right)))
					})),
			))
	}),
})}

// refinementMemberEdge — for the glued sections u over the members of S, the
// difference of the restrictions of u along the two legs of an edge of S is
// α on the edge: the two agree on a covering of the edge's source, by the
// shift formula and refinementShiftEdge.
var refinementMemberEdge = refinementMemberEdgeThm{family.Add(registry.ProofEntry{
	Name: "refinementMemberEdge",
	Key:  "prop_db64da56c7bb5778",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A,M). " +
			"∀F:(A→module_ops(B,D)). " +
			"∀res:(M→D→D). " +
			"∀S S':set(M). " +
			"∀ρ:(M→prod(M,M)). " +
			"∀α β:(prod(num,num→prod(M,M))→D). " +
			"∀J:(A→set(set(M))). " +
			"∀U:A. " +
			"∀u:(M→D). " +
			"∀v w:prod(M,M).",
		Hypotheses: []string{
			"module_site_presheaf(R,C,F,res)",
			"S⊆C.morphisms",
			"S'⊆C.morphisms",
			"site_refinement(C,S,S',ρ)",
			"α∈cocycles(«cech»(S),1)",
			"β∈site_cech_terms(C,F,res,S',0)",
			"«cech»(S').d(0,β)=site_cech_refinement(C,F,S',ρ,α)",
			"coverage(C,J)",
			"module_site_sheaf(R,C,J,F,res)",
			"U∈C.objects",
			"∀g:M. g∈S ⇒ C.target(g)=U",
			"S'∈J(U)",
			"∀f:M. f∈S ⇒ «member section»(f,u(f))",
			"«leg of»(S,v)",
			"«leg of»(S,w)",
			"C.source(snd(v))=C.source(snd(w))",
			"«leg composite»(v)=«leg composite»(w)",
		},
		Conclusion: "«difference»=α(«edge»(v,w))",
		Abbrev: Abbrev{
			{Name: "primitive", Text: "λp:prod(M,M). β(«single»(p))"},
			{Name: "N", Text: "λp:prod(M,M). F(C.source(snd(p)))"},
			{Name: "shift", Text: "λv:prod(M,M). λp:prod(M,M). " +
				"    «N»(v).add(«primitive»(p),«N»(v).neg(α(«edge»(v,«refined leg»(p)))))"},
			{Name: "member factors", Text: "λf:M. λk:M. λp:prod(M,M). " +
				"    «leg of»(S',p) ∧ C.source(snd(p))=C.source(k) ∧ «leg composite»(p)=C.compose(f,k)"},
			{Name: "member section", Text: "λf:M. λs:D. " +
				"    s∈F(C.source(f)).carrier ∧ " +
				"    (∀k:M. ∀p:prod(M,M). " +
				"        k∈C.morphisms ∧ C.target(k)=C.source(f) ∧ «member factors»(f,k,p) ⇒ " +
				"        res(k,s)=«shift»((f,k),p))"},
			{Name: "v value", Text: "res(snd(v),u(fst(v)))"},
			{Name: "w value", Text: "res(snd(w),u(fst(w)))"},
			{Name: "difference", Text: "«N»(v).add(«N»(v).neg(«v value»),«w value»)"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		S, SPrime *Expr[Set[M]],
		ρ *Arrow[M, Prod[M, M]],
		α, β *Arrow[overlapTuple, D],
		J *Arrow2[A, Set[M], Bool],
		U *Expr[A],
		u *Arrow[M, D],
		v, w *Expr[Prod[M, M]],
		given Fact,
	) {
		coverage := b.Have(
			"the category has a coverage",
			"coverage(C,J)",
			By(given))
		covers := b.Conjuncts(
			b.Unfolded(coverage, site.CoverageDef),
			"the site category",
			"covering arrows",
			"identities",
			"pullbacks",
			"composites")
		presheaf := b.Have(
			"the section modules form a presheaf",
			"module_site_presheaf(R,C,F,res)",
			By(given))
		sheaf := b.Have(
			"the carriers form a sheaf",
			"site_sheaf(C,J,λW:A. F(W).carrier,res)",
			By(given, site.ModuleSiteSheafDef.At(R, C, J, F, res)))
		sheafLaws := b.Conjuncts(
			b.Unfolded(sheaf, site.SiteSheafDef),
			"the carrier presheaf",
			"separatedness",
			"gluing")
		setLaws := b.Conjuncts(
			b.Unfolded(sheafLaws[0], site.SitePresheafDef),
			"the category",
			"restrictions are closed",
			"identity law",
			"composition law")
		f, g := b.TermAs[M]("fst(v)"), b.TermAs[M]("snd(v)")
		f1, g1 := b.TermAs[M]("fst(w)"), b.TermAs[M]("snd(w)")
		obj := b.TermAs[A]("C.source(snd(v))")
		base := b.TermAs[M]("«leg composite»(v)")
		legEnds := b.Have(
			"the first member of the cover is an arrow into U",
			"fst(v)∈C.morphisms ∧ C.target(fst(v))=U",
			BySets(given))
		baseEnds := b.Have(
			"the two-legged composite has source the edge object and target U",
			"«leg composite»(v)∈C.morphisms ∧ "+
				"C.source(«leg composite»(v))=C.source(snd(v)) ∧ "+
				"C.target(«leg composite»(v))=U",
			By(given, legEnds, category.CompositeMorphism.Read(covers[0]).AsFact().At(g, f)))
		object := b.Have(
			"the edge lies over a site object",
			"C.source(snd(v))∈C.objects",
			By(given, category.MorphismEnds.Read(covers[0]).AsFact().At(g)))
		local := b.Have(
			"the edge source carries a module of sections",
			"module_on(R,«N»(v))",
			By(object, Read(site.ModulePresheafModule, presheaf).At(obj)))
		shape := b.Have(
			"the edge of the two original legs is a degree-one tuple over their common source",
			"«edge»(v,w)∈overlap_tuples(C,S,1) ∧ overlap_source(C,«edge»(v,w))=C.source(snd(v))",
			By(
				given,
				pairs.PairEta.At(v),
				pairs.PairEta.At(w),
				cech_complex.OneOverlapTuple.At(C, S, f, f1, g, g1)))
		αIn := b.Have(
			"α is a degree-one cochain",
			"α∈site_cech_terms(C,F,res,S,1)",
			By(given, cech_complex.CechCocycleTerms.At(R, C, F, res, S, b.Ctx().Nat(1), α)))
		memberLaw := b.Have(
			"the glued member sections agree with all their local shifts",
			"∀f:M. f∈S ⇒ «member section»(f,u(f))",
			By(given))
		inV := b.Have(
			"the restriction to the first leg is a section at the edge source",
			"«v value»∈«N»(v).carrier",
			By(given, memberLaw.At(f), setLaws[1].At(g, b.TermAs[D]("u(fst(v))"))))
		inW := b.Have(
			"the restriction to the second leg is a section at the edge source",
			"«w value»∈«N»(v).carrier",
			By(given, memberLaw.At(f1), setLaws[1].At(g1, b.TermAs[D]("u(fst(w))"))))
		vv := b.TermAs[D]("«v value»")
		ww := b.TermAs[D]("«w value»")
		gp := module.AddGroupOn.Read(local)
		neg := b.Have(
			"the inverse of the first value belongs to the carrier",
			"«N»(v).neg(«v value»)∈«N»(v).carrier",
			By(inV, group.InvIn.Read(gp).AsFact().At(vv)))
		elements := b.Have(
			"the difference and the edge value are sections at the edge source",
			"«difference»∈«N»(v).carrier ∧ α(«edge»(v,w))∈«N»(v).carrier",
			By(
				inW,
				neg,
				shape,
				αIn,
				group.MulIn.Read(gp).AsFact().At(b.TermAs[D]("«N»(v).neg(«v value»)"), ww),
				cech_complex.InSiteCechTerms.At(C, F, res, S, b.Ctx().Nat(1), α)))
		T, cover := b.ObtainAs[Set[M]](
			"pull back the refining cover along the common composite",
			"∃T:set(M). "+
				"    T∈J(C.source(snd(v))) ∧ "+
				"    (∀k:M. "+
				"        k∈T ⇒ "+
				"        ∃h l:M. "+
				"            h∈S' ∧ "+
				"            l∈C.morphisms ∧ "+
				"            C.source(l)=C.source(k) ∧ "+
				"            C.target(l)=C.source(h) ∧ "+
				"            C.compose(h,l)=C.compose(«leg composite»(v),k))",
			By(given, baseEnds, covers[3].At(U, SPrime, base)))
		coverParts := b.Conjuncts(
			cover,
			"the pullback cover",
			"its local factorizations")
		agree := b.Have(
			"the two sections have equal restrictions on this cover",
			"∀k:M. k∈T ⇒ res(k,«difference»)=res(k,α(«edge»(v,w)))",
			Derive(func(c *Argument) {
				k := c.FixAs[M]("k")
				in := c.Assume()
				kArrow := c.Have(
					"k is an arrow to the edge source",
					"k∈C.morphisms ∧ C.target(k)=C.source(snd(v))",
					By(in, object, coverParts[0], covers[1].At(obj, T, k)))
				h, l, hl := c.Obtain2As[M, M](
					"choose a refining member and its lift",
					"∃h l:M. "+
						"    h∈S' ∧ "+
						"    l∈C.morphisms ∧ "+
						"    C.source(l)=C.source(k) ∧ "+
						"    C.target(l)=C.source(h) ∧ "+
						"    C.compose(h,l)=C.compose(«leg composite»(v),k)",
					By(in, coverParts[1].At(k)))
				p := c.TermAs[Prod[M, M]]("(h,l)")
				pv, pw := c.TermAs[Prod[M, M]]("«pull leg»(v,k)"), c.TermAs[Prod[M, M]]("«pull leg»(w,k)")
				pulled := c.Have(
					"the pulled legs lie over the common composite and over the source of k",
					"«leg of»(S,«pull leg»(v,k)) ∧ "+
						"«leg of»(S,«pull leg»(w,k)) ∧ "+
						"C.source(snd(«pull leg»(v,k)))=C.source(k) ∧ "+
						"C.source(snd(«pull leg»(w,k)))=C.source(k) ∧ "+
						"«leg composite»(«pull leg»(v,k))=C.compose(«leg composite»(v),k) ∧ "+
						"«leg composite»(«pull leg»(w,k))=C.compose(«leg composite»(v),k)",
					By(given, kArrow, covers[0], refinementPullLeg.At(C, S, v, k), refinementPullLeg.At(C, S, w, k)))
				memberArrowV := c.Have(
					"the member of v is a morphism",
					"fst(v)∈C.morphisms",
					BySets(given))
				endsV := c.Have(
					"the leg of v composed with k is an arrow into the source of its member",
					"C.compose(snd(v),k)∈C.morphisms ∧ "+
						"C.source(C.compose(snd(v),k))=C.source(k) ∧ "+
						"C.target(C.compose(snd(v),k))=C.source(fst(v))",
					By(given, kArrow, category.CompositeMorphism.Read(covers[0]).AsFact().At(k, g)))
				lawV := c.Conjuncts(
					c.Have(
						"the gluing laws hold at the member of v",
						"«member section»(fst(v),u(fst(v)))",
						By(given, memberLaw.At(f))),
					"the glued section belongs to the carrier",
					"the local shift formula")
				grabV := c.Have(
					"the glued restriction at the pulled leg of v is its local shift",
					"res(k,«v value»)=«shift»(«pull leg»(v,k),(h,l))",
					By(
						c.Have(
							"the glued section evaluates as the local shift along the composite",
							"res(C.compose(snd(v),k),u(fst(v)))=«shift»((fst(v),C.compose(snd(v),k)),(h,l))",
							By(
								endsV,
								c.Have(
									"the composite factors through the chosen refining member",
									"«member factors»(fst(v),C.compose(snd(v),k),(h,l))",
									By(
										hl,
										endsV,
										given,
										c.Have(
											"the three legs have one composite in either order",
											"C.compose(fst(v),C.compose(snd(v),k))=C.compose(«leg composite»(v),k)",
											By(given, kArrow, memberArrowV, category.Assoc.Read(covers[0]).AsFact().At(k, g, f))),
										pairs.Fst.At(h, l),
										pairs.Snd.At(h, l))),
								lawV[1].At(c.TermAs[M]("C.compose(snd(v),k)"), p))),
						c.Have(
							"successive restrictions are the composite restriction",
							"res(k,«v value»)=res(C.compose(snd(v),k),u(fst(v)))",
							By(given, kArrow, memberLaw.At(f), setLaws[3].At(k, g, c.TermAs[D]("u(fst(v))"))))))
				memberArrowW := c.Have(
					"the member of w is a morphism",
					"fst(w)∈C.morphisms",
					BySets(given))
				endsW := c.Have(
					"the leg of w composed with k is an arrow into the source of its member",
					"C.compose(snd(w),k)∈C.morphisms ∧ "+
						"C.source(C.compose(snd(w),k))=C.source(k) ∧ "+
						"C.target(C.compose(snd(w),k))=C.source(fst(w))",
					By(given, kArrow, category.CompositeMorphism.Read(covers[0]).AsFact().At(k, g1)))
				lawW := c.Conjuncts(
					c.Have(
						"the gluing laws hold at the member of w",
						"«member section»(fst(w),u(fst(w)))",
						By(given, memberLaw.At(f1))),
					"the glued section belongs to the carrier",
					"the local shift formula")
				grabW := c.Have(
					"the glued restriction at the pulled leg of w is its local shift",
					"res(k,«w value»)=«shift»(«pull leg»(w,k),(h,l))",
					By(
						c.Have(
							"the glued section evaluates as the local shift along the composite",
							"res(C.compose(snd(w),k),u(fst(w)))=«shift»((fst(w),C.compose(snd(w),k)),(h,l))",
							By(
								endsW,
								c.Have(
									"the composite factors through the chosen refining member",
									"«member factors»(fst(w),C.compose(snd(w),k),(h,l))",
									By(
										hl,
										endsW,
										given,
										c.Have(
											"the three legs have one composite in either order",
											"C.compose(fst(w),C.compose(snd(w),k))=C.compose(«leg composite»(w),k)",
											By(given, kArrow, memberArrowW, category.Assoc.Read(covers[0]).AsFact().At(k, g1, f1))),
										pairs.Fst.At(h, l),
										pairs.Snd.At(h, l))),
								lawW[1].At(c.TermAs[M]("C.compose(snd(w),k)"), p))),
						c.Have(
							"successive restrictions are the composite restriction",
							"res(k,«w value»)=res(C.compose(snd(w),k),u(fst(w)))",
							By(given, kArrow, memberLaw.At(f1), setLaws[3].At(k, g1, c.TermAs[D]("u(fst(w))"))))))
				restrict := c.Have(
					"restriction is linear over the pulled edge source",
					"module_homomorphism(R,«N»(v),«N»(«pull leg»(v,k)),res(k))",
					By(kArrow, pulled, Read(site.ModulePresheafLinear, presheaf).At(k)))
				αPull := c.Have(
					"the pulled edge value is the restriction of α",
					"res(k,α(«edge»(v,w)))=α(«edge»(«pull leg»(v,k),«pull leg»(w,k)))",
					By(
						αIn,
						kArrow,
						shape,
						refinementEdgePull.At(C, v, w, k),
						cech_complex.InSiteCechTerms.At(C, F, res, S, b.Ctx().Nat(1), α)))
				diff := c.Have(
					"the local shift difference is the pulled edge value",
					"«N»(«pull leg»(v,k)).add(«N»(«pull leg»(v,k)).neg(«shift»(«pull leg»(v,k),(h,l))),«shift»(«pull leg»(w,k),(h,l)))=α( "+
						"    «edge»(«pull leg»(v,k),«pull leg»(w,k)))",
					By(
						given,
						pulled,
						hl,
						pairs.Fst.At(h, l),
						pairs.Snd.At(h, l),
						refinementShiftEdge.At(R, C, F, res, S, SPrime, ρ, α, β, pv, pw, p)))
				c.Show(
					"restrict the difference and apply the local shift equation",
					By(
						Normalized,
						inV,
						inW,
						neg,
						grabV,
						grabW,
						αPull,
						diff,
						module_homomorphism.HomAdd.Read(restrict).AsFact().At(c.TermAs[D]("«N»(v).neg(«v value»)"), ww),
						module_homomorphism.HomNeg.Read(restrict).AsFact().At(vv)))
			}))
		b.Show(
			"separatedness gives the difference formula on the edge source",
			By(
				object,
				coverParts[0],
				elements,
				agree,
				sheafLaws[1].At(obj, T, b.TermAs[D]("«difference»"), b.TermAs[D]("α(«edge»(v,w))"))))
	}),
})}

// refinementReflectCoboundary — the descent: a 1-cocycle α on S whose
// refinement is the coboundary of β on S' is the coboundary of the 0-cochain
// of the glued sections over the members of S.
var refinementReflectCoboundary = refinementReflectCoboundaryThm{family.Add(registry.ProofEntry{
	Name: "refinementReflectCoboundary",
	Key:  "prop_4e9daf29979dd3d3",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A,M). " +
			"∀F:(A→module_ops(B,D)). " +
			"∀res:(M→D→D). " +
			"∀S S':set(M). " +
			"∀ρ:(M→prod(M,M)). " +
			"∀α β:(prod(num,num→prod(M,M))→D). " +
			"∀J:(A→set(set(M))). " +
			"∀U:A.",
		Hypotheses: []string{
			"module_site_presheaf(R,C,F,res)",
			"S⊆C.morphisms",
			"S'⊆C.morphisms",
			"site_refinement(C,S,S',ρ)",
			"α∈cocycles(«cech»(S),1)",
			"β∈site_cech_terms(C,F,res,S',0)",
			"«cech»(S').d(0,β)=site_cech_refinement(C,F,S',ρ,α)",
			"coverage(C,J)",
			"module_site_sheaf(R,C,J,F,res)",
			"U∈C.objects",
			"∀g:M. g∈S ⇒ C.target(g)=U",
			"S'∈J(U)",
		},
		Conclusion: "∃γ:(prod(num,num→prod(M,M))→D). γ∈site_cech_terms(C,F,res,S,0) ∧ «cech»(S).d(0,γ)=α",
		Abbrev: Abbrev{
			{Name: "primitive", Text: "λp:prod(M,M). β(«single»(p))"},
			{Name: "N", Text: "λp:prod(M,M). F(C.source(snd(p)))"},
			{Name: "shift", Text: "λv:prod(M,M). λp:prod(M,M). " +
				"    «N»(v).add(«primitive»(p),«N»(v).neg(α(«edge»(v,«refined leg»(p)))))"},
			{Name: "member factors", Text: "λf:M. λk:M. λp:prod(M,M). " +
				"    «leg of»(S',p) ∧ C.source(snd(p))=C.source(k) ∧ «leg composite»(p)=C.compose(f,k)"},
			{Name: "member section", Text: "λf:M. λs:D. " +
				"    s∈F(C.source(f)).carrier ∧ " +
				"    (∀k:M. ∀p:prod(M,M). " +
				"        k∈C.morphisms ∧ C.target(k)=C.source(f) ∧ «member factors»(f,k,p) ⇒ " +
				"        res(k,s)=«shift»((f,k),p))"},
			{Name: "chosen sections", Text: "λf:M. εs:D. «member section»(f,s)"},
			{Name: "built cochain", Text: "λt:prod(num,num→prod(M,M)). " +
				"    COND(t∈overlap_tuples(C,S,0), " +
				"        res(snd(snd(t,0)),«chosen sections»(fst(snd(t,0)))),F(overlap_source(C,t)).zero)"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		S, SPrime *Expr[Set[M]],
		ρ *Arrow[M, Prod[M, M]],
		α, β *Arrow[overlapTuple, D],
		J *Arrow2[A, Set[M], Bool],
		U *Expr[A],
		given Fact,
	) {
		choices := b.Have(
			"each chosen member section has its prescribed local shifts",
			"∀f:M. f∈S ⇒ «member section»(f,«chosen sections»(f))",
			Derive(func(c *Argument) {
				f := c.FixAs[M]("f")
				exists := c.Have(
					"a section with these restrictions exists",
					"∃s:D. «member section»(f,s)",
					By(given, c.Assume(), refinementMemberSection.At(R, C, F, res, S, SPrime, ρ, α, β, J, U, f)))
				c.Show(
					"choose the section with those restrictions",
					By(exists))
			}))
		u := b.TermAs[Fun[M, D]]("«chosen sections»")
		γ := b.TermAs[Fun[overlapTuple, D]]("«built cochain»")
		one := b.Ctx().Nat(1)
		γIn := b.Have(
			"the chosen member sections determine a zero cochain",
			"«built cochain»∈site_cech_terms(C,F,res,S,0)",
			By(given, choices, CechRefinementZeroFromSections.At(R, C, F, res, S, u)))
		coordinates := b.Have(
			"the zero cochain is the restriction along each leg",
			Statement{
				Binders: "∀f g:M.",
				Hypotheses: []string{
					"f ∈ S",
					"g ∈ C.morphisms",
					"C.target(g) = C.source(f)",
				},
				Conclusion: "«built cochain»(«single»((f, g))) = res(g, «chosen sections»(f))",
			},
			By(given, choices, CechRefinementZeroFromSections.At(R, C, F, res, S, u)))
		αIn := b.Have(
			"α belongs to the first cochain degree",
			"α∈site_cech_terms(C,F,res,S,1)",
			By(given, cech_complex.CechCocycleTerms.At(R, C, F, res, S, one, α)))
		differential := b.Have(
			"the constructed cochain has differential α",
			"«cech»(S).d(0,«built cochain»)=α",
			Funext(),
			Derive(func(c *Argument) {
				t := c.FixAs[overlapTuple]("t")
				c.Cases(c.Term("t∈overlap_tuples(C,S,1)"))
				c.When(
					"an active edge",
					func(d *Argument, at Fact) {
						v, w := d.TermAs[Prod[M, M]]("snd(t,0)"), d.TermAs[Prod[M, M]]("snd(t,1)")
						f, h := d.TermAs[M]("fst(snd(t,0))"), d.TermAs[M]("snd(snd(t,0))")
						g, k := d.TermAs[M]("fst(snd(t,1))"), d.TermAs[M]("snd(snd(t,1))")
						shape := d.Have(
							"the tuple consists of its compatible pair of legs",
							"t=«edge»(snd(t,0),snd(t,1)) ∧ "+
								"«leg of»(S,snd(t,0)) ∧ "+
								"«leg of»(S,snd(t,1)) ∧ "+
								"C.source(snd(snd(t,0)))=C.source(snd(snd(t,1))) ∧ "+
								"«leg composite»(snd(t,0))=«leg composite»(snd(t,1))",
							By(at, refinementOneTupleCoordinates.At(C, S, t)))
						faces := d.Have(
							"deleting the two entries gives the opposite singleton faces",
							"overlap_delete(t,0)=«single»(snd(t,1)) ∧ "+
								"overlap_delete(t,1)=«single»(snd(t,0)) ∧ "+
								"overlap_source(C,t)=C.source(snd(snd(t,0)))",
							By(
								Normalized,
								shape,
								pairs.PairEta.At(v),
								pairs.PairEta.At(w),
								cech_complex.OneOverlapTuple.At(C, S, f, g, h, k)))
						eval := d.Have(
							"the two faces read the restrictions of the chosen member sections",
							"«built cochain»(overlap_delete(t,0))=res(snd(snd(t,1)),«chosen sections»(fst(snd(t,1)))) ∧ "+
								"«built cochain»(overlap_delete(t,1))=res(snd(snd(t,0)),«chosen sections»(fst(snd(t,0))))",
							By(
								Normalized,
								shape,
								faces,
								pairs.PairEta.At(v),
								pairs.PairEta.At(w),
								coordinates.At(f, h),
								coordinates.At(g, k)))
						d.Show(
							"the local difference is the original cocycle edge",
							By(
								Normalized,
								given,
								choices,
								shape,
								faces,
								eval,
								at,
								γIn,
								cech_complex.CechZeroDifferentialFormula.At(R, C, F, res, S, γ, t),
								refinementMemberEdge.At(R, C, F, res, S, SPrime, ρ, α, β, J, U, u, v, w)))
					})
				c.Otherwise(
					"outside the overlap degree",
					func(d *Argument, off Fact) {
						eq := d.Have(
							"one is the successor of zero",
							"0+1=1",
							ByArith())
						d.Show(
							"the differential and the normalized cochain both vanish there",
							Simp(
								Fwd(cech_complex.SiteCechComplexDef),
								Fwd(chain_complex.ComplexDifferentialDef),
								Fwd(cech_complex.SiteCechDifferentialDef),
								Fwd(eq),
								Fwd(off)),
							By(off, αIn, cech_complex.InSiteCechTerms.At(C, F, res, S, one, α)))
					})
			}))
		b.Take(γ)
		b.Show(
			"this cochain is a primitive of the original cocycle",
			By(γIn, differential))
	}),
})}

// CechRefinementFirstInjective — on first Čech cohomology of a sheaf, the
// map of a refinement S' of S is injective when S' covers U and every
// member of S is a morphism into U: a class it sends to zero has a
// representative whose refinement is a coboundary, and the primitive on S'
// descends to S (refinementReflectCoboundary), so the class was zero.
var CechRefinementFirstInjective = cechRefinementFirstInjectiveThm{family.Add(registry.ProofEntry{
	Name: "CechRefinementFirstInjective",
	Key:  "prop_cc3324e8af82420",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀S S':set(M). " +
			"∀ρ:(M → prod(M, M)). " +
			"∀J:(A → set(set(M))). " +
			"∀U:A.",
		Hypotheses: []string{
			"module_site_presheaf(R, C, F, res)",
			"S ⊆ C.morphisms",
			"S' ⊆ C.morphisms",
			"site_refinement(C, S, S', ρ)",
			"coverage(C, J)",
			"module_site_sheaf(R, C, J, F, res)",
			"U ∈ C.objects",
			"∀f:M. f ∈ S ⇒ C.target(f) = U",
			"S' ∈ J(U)",
		},
		Conclusion: "injective_on(cohomology(«cech»(S), 1), «map»)",
		Abbrev: Abbrev{
			{Name: "map degree", Text: "λn:num. site_cech_refinement(C, F, S', ρ)"},
			{Name: "map", Text: "cohomology_map(«cech»(S'), «map degree», 1)"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		S, SPrime *Expr[Set[M]],
		ρ *Arrow[M, Prod[M, M]],
		J *Arrow2[A, Set[M], Bool],
		U *Expr[A],
		given Fact,
	) {
		zero, one := b.Ctx().Nat(0), b.Ctx().Nat(1)
		Q, QPrime := b.Term("«cech»(S)"), b.Term("«cech»(S')")
		complexes := b.Conjuncts(
			b.Have(
				"the two Čech complexes are cochain complexes",
				"cochain_complex(R, «cech»(S)) ∧ cochain_complex(R, «cech»(S'))",
				By(
					given,
					cech_complex.SiteCechComplex.At(R, C, F, res, S),
					cech_complex.SiteCechComplex.At(R, C, F, res, SPrime))),
			"the complex on S",
			"the complex on S'")
		source, target := complexes[0], complexes[1]
		ψ := b.TermAs[Fun3[Nat, Fun[overlapTuple, D], overlapTuple, D]]("«map degree»")
		cochainMap := b.Have(
			"refinement is a map of complexes",
			"cochain_map(R, «cech»(S), «cech»(S'), «map degree»)",
			By(given, CechRefinementCochainMap.At(R, C, F, res, S, SPrime, ρ)))
		classes := b.Have(
			"the classes of degree 1 form the cohomology modules, the coboundaries their zeros",
			"cohomology_module(«cech»(S), 1).carrier = cohomology(«cech»(S), 1) ∧ "+
				"cohomology_module(«cech»(S), 1).zero = coboundaries(«cech»(S), 1) ∧ "+
				"cohomology_module(«cech»(S'), 1).zero = coboundaries(«cech»(S'), 1)",
			By(
				At(cochain_complex.CohomologyClassCarrier, Q, one),
				At(cochain_complex.CohomologyClassCarrier, QPrime, one)))
		linear := b.Have(
			"the induced map on first cohomology is linear",
			"module_homomorphism(R, cohomology_module(«cech»(S), 1), cohomology_module(«cech»(S'), 1), «map»)",
			By(
				cochainMap,
				At(cochain_complex.CohomologyModuleDef, Q, one),
				At(cochain_complex.CohomologyModuleDef, QPrime, one),
				Read(cochain_complex.CohomologyMapHom, source, target).At(ψ, one)))
		reflection := b.Have(
			"a class the refinement sends to zero was zero",
			Statement{
				Binders: "∀κ:set(prod(num, num → prod(M, M)) → D).",
				Hypotheses: []string{
					"κ ∈ cohomology(«cech»(S), 1)",
					"«map»(κ) = coboundaries(«cech»(S'), 1)",
				},
				Conclusion: "κ = coboundaries(«cech»(S), 1)",
			},
			Derive(func(c *Argument) {
				κ := c.FixAs[Set[Fun[overlapTuple, D]]]("κ")
				in := c.Assume()
				successor := c.Have(
					"1 is the successor of 0",
					"0 + 1 = 1",
					ByArith())
				α, representative := c.ObtainAs[Fun[overlapTuple, D]](
					"choose a cocycle representing κ",
					"∃α:(prod(num, num → prod(M, M)) → D). "+
						"    κ = left_coset(«cech»(S).add, α, coboundaries(«cech»(S), 1)) ∧ α ∈ cocycles(«cech»(S), 1)",
					By(in, cochain_complex.InCohomology.Read(source).AsFact().At(one, κ)))
				refined := c.Have(
					"its refinement is a cocycle on S'",
					"«map degree»(1, α) ∈ cocycles(«cech»(S'), 1)",
					BySets(
						representative,
						cochainMap,
						Read(cochain_complex.CochainMapCocycles, source, target).At(ψ, one)))
				mapped := c.Have(
					"whose class is zero, so it is a coboundary",
					"«map degree»(1, α) ∈ coboundaries(«cech»(S'), 1)",
					By(
						in,
						representative,
						refined,
						cochainMap,
						Read(cochain_complex.CohomologyMapCoset, source, target).At(ψ, one, α),
						cochain_complex.CohomologyClassEq.Read(target).AsFact().At(one)))
				_, primitive := c.ObtainAs[Fun[overlapTuple, D]](
					"choose its primitive on S'",
					"∃β:(prod(num, num → prod(M, M)) → D). "+
						"    β ∈ site_cech_terms(C, F, res, S', 0) ∧ «cech»(S').d(0, β) = «map degree»(1, α)",
					BySets(
						mapped,
						successor,
						cochain_complex.CoboundariesSucc.Read(target).AsFact().At(zero),
						cech_complex.SiteCechComplexDef.At(R, C, F, res, SPrime),
						chain_complex.ComplexTermsDef,
						set_basic.InImage))
				_, descended := c.ObtainAs[Fun[overlapTuple, D]](
					"descend the primitive to S",
					"∃γ:(prod(num, num → prod(M, M)) → D). "+
						"    γ ∈ site_cech_terms(C, F, res, S, 0) ∧ «cech»(S).d(0, γ) = α",
					By(
						given,
						representative,
						primitive,
						refinementReflectCoboundary.At(R, C, F, res, S, SPrime, ρ, α,
							c.TermAs[Fun[overlapTuple, D]]("β"), J, U)))
				boundary := c.Have(
					"so α is a coboundary on S",
					"α ∈ coboundaries(«cech»(S), 1)",
					BySets(
						descended,
						successor,
						cochain_complex.CoboundariesSucc.Read(source).AsFact().At(zero),
						cech_complex.SiteCechComplexDef.At(R, C, F, res, S),
						chain_complex.ComplexTermsDef,
						set_basic.InImage))
				c.Show(
					"and its class is zero",
					By(representative, boundary, cochain_complex.CohomologyClassEq.Read(source).AsFact().At(one)))
			}))
		b.Show(
			"a linear map sending only the zero class to zero is injective",
			By(Normalized, classes, reflection, module_homomorphism.ZeroKernelInjective.Read(linear)))
	}),
})}
