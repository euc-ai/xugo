// cech_zero.go — Čech cohomology in degree zero. A 0-cochain is a cocycle
// exactly when it agrees on the two faces of every tuple of degree one; the
// augmentation, restricting a section over U along the composite of each
// tuple, is a cocycle; and for a sheaf on a covering family it is an
// isomorphism of the sections over U onto the 0-cocycles: separation makes
// it injective and gluing onto.

package cech_complex

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/chain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/function_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/category/category"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/registry"
)

// CechZeroDifferentialFormula — the differential of a 0-cochain α at a
// tuple t of degree 1 is the difference of α at the two faces of t:
// d(0, α, t) = α(t with entry 0 deleted) − α(t with entry 1 deleted). The
// alternating sum over 0 .. 1 has the two terms α at the faces, with signs
// one and minus one.
var CechZeroDifferentialFormula = cechZeroDifferentialFormulaThm{family.Add(registry.ProofEntry{
	Name: "CechZeroDifferentialFormula",
	Key:  "prop_b4dedf564af1b46a",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀S:set(M). " +
			"∀α:(prod(num, num → prod(M, M)) → D). " +
			"∀t:prod(num, num → prod(M, M)).",
		Hypotheses: []string{
			"module_site_presheaf(R, C, F, res)",
			"α ∈ site_cech_terms(C, F, res, S, 0)",
			"t ∈ overlap_tuples(C, S, 1)",
		},
		Conclusion: "site_cech_complex(R, C, F, res, S).d(0, α, t) = " +
			"«sections».add(«sections».neg(α(overlap_delete(t, 1))), α(overlap_delete(t, 0)))",
		Abbrev: Abbrev{
			{Name: "sections", Text: "F(overlap_source(C, t))"},
			{Name: "summands", Text: "λj:num. " +
				"    «sections».smul(alternating_sign(R.one, R.neg, j), α(overlap_delete(t, j)))"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		S *Expr[Set[M]],
		α *Arrow[overlapTuple, D],
		t *Expr[overlapTuple],
		presheaf, cochain, tuple Fact,
	) {
		zero, one := b.Ctx().Nat(0), b.Ctx().Nat(1)
		indices := b.Have(
			"the two indices are zero and one",
			"∀j:num. j ≤ 1 ⇔ j = 0 ∨ j = 1",
			ByArith())
		segment := b.Have(
			"the interval consists of both indices",
			"0 .. 1 = {1, 0}",
			BySets(
				indices,
				b.Have(
					"natural indices are nonnegative",
					"∀j:num. 0 ≤ j",
					ByArith())))
		sections := b.Have(
			"sections on the tuple's object form a module",
			"module_on(R, «sections»)",
			By(
				tuple,
				b.Have(
					"the base is a category",
					"category(C)",
					By(site.ModulePresheafSets.Read(presheaf), site.SitePresheafDef)),
				OverlapSourceObject.At(C, S, one, t),
				site.ModulePresheafModule.Read(presheaf)))
		successor := b.Have(
			"zero plus one is one",
			"0 + 1 = 1",
			ByArith())
		x := b.TermAs[D]("α(overlap_delete(t, 1))")
		y := b.TermAs[D]("α(overlap_delete(t, 0))")
		values := b.Have(
			"the two faces are evaluated in the same section module",
			"α(overlap_delete(t, 1)) ∈ «sections».carrier ∧ α(overlap_delete(t, 0)) ∈ «sections».carrier",
			By(
				b.Have(
					"t belongs to degree 0 + 1",
					"t ∈ overlap_tuples(C, S, 0 + 1)",
					By(tuple, successor)),
				cochain,
				OverlapFaceTuple.At(C, S, zero, zero, t),
				OverlapFaceTuple.At(C, S, zero, one, t),
				InSiteCechTerms.At(C, F, res, S, zero, α)))
		summands := b.TermAs[Fun[Nat, D]]("«summands»")
		terms := b.Have(
			"the terms are the second face and minus the first face",
			"«summands»(0) = α(overlap_delete(t, 0)) ∧ «summands»(1) = «sections».neg(α(overlap_delete(t, 1)))",
			By(
				values,
				b.Have(
					"the two signs are one and minus one",
					"alternating_sign(R.one, R.neg, 0) = R.one ∧ alternating_sign(R.one, R.neg, 1) = R.neg(R.one)",
					Simp(Fwd(nat_arith.OneIsSucZero), Fwd(group.AlternatingSignDef)),
					Basic()),
				module.SmulOne.Read(sections).AsFact().At(y),
				module.NegOneSmul.Read(sections).AsFact().At(x)))
		inside := b.Have(
			"both terms lie in the section module",
			"«summands»(0) ∈ «sections».carrier ∧ «summands»(1) ∈ «sections».carrier",
			By(values, terms, group.InvIn.Read(module.AddGroupOn.Read(sections)).AsFact().At(x)))
		monoid := module.AddMonoidOn.Read(sections)
		singleton := b.TermAs[Set[Nat]]("{0}")
		total := b.Have(
			"summing both faces gives their difference",
			"module_sum(«sections».add, «sections».zero, {1, 0}, «summands») = "+
				"«sections».add(«sections».neg(α(overlap_delete(t, 1))), α(overlap_delete(t, 0)))",
			BySets(
				inside,
				terms,
				b.Have(
					"the sum over {0} is the second face",
					"module_sum(«sections».add, «sections».zero, {0}, «summands») = α(overlap_delete(t, 0))",
					By(
						inside,
						terms,
						At(finite_sum.ModuleSumSingle.Read(monoid), singleton, zero, summands),
						set_basic.InSing.At(zero, zero),
						set_order.SubsetRefl.At(singleton))),
				At(finite_sum.ModuleSumInsert.Read(monoid), singleton, one, summands),
				finite_set.FiniteSing.At(zero),
				set_basic.InSing,
				nat_arith.OneNotZero))
		b.Show(
			"the differential is the alternating sum over the two faces",
			Simp(
				Fwd(SiteCechComplexDef),
				Fwd(chain_complex.ComplexDifferentialDef),
				Fwd(SiteCechDifferentialDef),
				Fwd(successor),
				Fwd(tuple),
				Fwd(segment)),
			By(total))
	}),
})}

// cechZeroDifferential — the differential of a 0-cochain vanishes at a
// tuple of degree 1 exactly when the cochain takes one value at its two
// faces: by CechZeroDifferentialFormula it is the difference of the two.
var cechZeroDifferential = cechZeroDifferentialThm{family.Add(registry.ProofEntry{
	Name: "cechZeroDifferential",
	Key:  "prop_d13eaf7523448257",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀S:set(M). " +
			"∀α:(prod(num, num → prod(M, M)) → D). " +
			"∀t:prod(num, num → prod(M, M)).",
		Hypotheses: []string{
			"module_site_presheaf(R, C, F, res)",
			"α ∈ site_cech_terms(C, F, res, S, 0)",
			"t ∈ overlap_tuples(C, S, 1)",
		},
		Conclusion: "(site_cech_complex(R, C, F, res, S).d(0, α, t) = «sections».zero) ⇔ " +
			"α(overlap_delete(t, 1)) = α(overlap_delete(t, 0))",
		Abbrev: Abbrev{
			{Name: "sections", Text: "F(overlap_source(C, t))"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		S *Expr[Set[M]],
		α *Arrow[overlapTuple, D],
		t *Expr[overlapTuple],
		presheaf, cochain, tuple Fact,
	) {
		zero, one := b.Ctx().Nat(0), b.Ctx().Nat(1)
		sections := b.Have(
			"sections on the tuple's object form a module",
			"module_on(R, «sections»)",
			By(
				tuple,
				b.Have(
					"the base is a category",
					"category(C)",
					By(site.ModulePresheafSets.Read(presheaf), site.SitePresheafDef)),
				OverlapSourceObject.At(C, S, one, t),
				site.ModulePresheafModule.Read(presheaf)))
		values := b.Have(
			"the two faces are evaluated in the same section module",
			"α(overlap_delete(t, 1)) ∈ «sections».carrier ∧ α(overlap_delete(t, 0)) ∈ «sections».carrier",
			By(
				b.Have(
					"t belongs to degree 0 + 1",
					"t ∈ overlap_tuples(C, S, 0 + 1)",
					By(
						tuple,
						b.Have(
							"zero plus one is one",
							"0 + 1 = 1",
							ByArith()))),
				cochain,
				OverlapFaceTuple.At(C, S, zero, zero, t),
				OverlapFaceTuple.At(C, S, zero, one, t),
				InSiteCechTerms.At(C, F, res, S, zero, α)))
		b.Show(
			"a difference vanishes exactly when the faces agree",
			By(
				values,
				presheaf,
				cochain,
				tuple,
				CechZeroDifferentialFormula.At(R, C, F, res, S, α, t),
				group.InvMulEqOneOn.Read(module.AddGroupOn.Read(sections)).AsFact().At(
					b.TermAs[D]("α(overlap_delete(t, 1))"), b.TermAs[D]("α(overlap_delete(t, 0))"))))
	}),
})}

// cechZeroCocycle characterizes closed degree-zero cochains by equality
// of the two face values on each degree-one tuple.
var cechZeroCocycle = cechZeroCocycleThm{family.Add(registry.ProofEntry{
	Name: "cechZeroCocycle",
	Key:  "prop_48721e2cedb179aa",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀S:set(M). " +
			"∀α:(prod(num, num → prod(M, M)) → D).",
		Hypotheses: []string{"module_site_presheaf(R, C, F, res)"},
		Conclusion: "(α ∈ cocycles(«complex», 0)) ⇔ " +
			"α ∈ site_cech_terms(C, F, res, S, 0) ∧ " +
			"(∀t:prod(num, num → prod(M, M)). " +
			"    t ∈ overlap_tuples(C, S, 1) ⇒ α(overlap_delete(t, 1)) = α(overlap_delete(t, 0)))",
		Abbrev: Abbrev{{Name: "complex", Text: "site_cech_complex(R, C, F, res, S)"}},
	}, func(b *Argument, R *Expr[RingOps[B]], C *Expr[CategoryOps[A, M]], F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D], S *Expr[Set[M]], α *Arrow[overlapTuple, D], presheaf Fact) {
		Q := b.TermAs[chain_complex.ComplexOps[B, Fun[overlapTuple, D]]]("«complex»")
		zero := b.Ctx().Nat(0)
		term := b.Have(
			"the degree-zero terms are the natural cochains",
			"«complex».terms(0) = site_cech_terms(C, F, res, S, 0)",
			Simp(Fwd(SiteCechComplexDef), Fwd(chain_complex.ComplexTermsDef)),
			Refl())
		zeros := b.Have(
			"the zero cochain is the coordinate zero function",
			"«complex».zero = (λt:prod(num, num → prod(M, M)). F(overlap_source(C, t)).zero)",
			Simp(
				Fwd(SiteCechComplexDef),
				Fwd(chain_complex.ComplexZeroDef),
				Fwd(function_module.IndexedProductModuleDef),
				Fwd(module_record.ModZeroDef)),
			Refl())
		b.Iff()
		b.Forward(
			"a cocycle has equal face values",
			func(c *Argument, closed Fact) {
				rules := c.Have(
					"the cochain is in degree zero and its differential is zero",
					"α ∈ site_cech_terms(C, F, res, S, 0) ∧ «complex».d(0, α) = «complex».zero",
					BySets(closed, cochain_complex.CocyclesDef.At(Q, zero), term))
				parts := c.Conjuncts(
					rules,
					"degree-zero membership",
					"zero differential")
				c.Do(SplitConj(
					Case(
						"the natural degree-zero cochains contain α",
						By(parts[0])),
					Case(
						"the two faces have equal values",
						Derive(func(d *Argument) {
							t := d.FixAs[overlapTuple]("t")
							valid := d.Assume()
							d.Show(
								"apply the expression for the differential",
								By(presheaf, valid, parts[0], parts[1], zeros, cechZeroDifferential.At(R, C, F, res, S, α, t)))
						})),
				))
			})
		b.Backward(
			"equal face values give a cocycle",
			func(c *Argument, equal Fact) {
				parts := c.Conjuncts(
					equal,
					"degree-zero membership",
					"equal face values")
				differential := c.Have(
					"the differential is the zero cochain",
					"«complex».d(0, α) = «complex».zero",
					Funext(),
					Derive(func(d *Argument) {
						t := d.FixAs[overlapTuple]("t")
						d.Cases(d.Term("t ∈ overlap_tuples(C, S, 1)"))
						d.When(
							"a degree-one tuple",
							func(e *Argument, valid Fact) {
								e.Show(
									"the two faces cancel",
									By(
										presheaf,
										valid,
										parts[0],
										parts[1].At(t),
										zeros,
										cechZeroDifferential.At(R, C, F, res, S, α, t)))
							})
						d.Otherwise(
							"outside degree one",
							func(e *Argument, off Fact) {
								zeroPlusOne := e.Have(
									"zero plus one is one",
									"0 + 1 = 1",
									ByArith())
								e.Show(
									"the differential is normalized to zero",
									Simp(
										Fwd(SiteCechComplexDef),
										Fwd(chain_complex.ComplexDifferentialDef),
										Fwd(SiteCechDifferentialDef),
										Fwd(zeroPlusOne),
										Fwd(off)),
									By(zeros))
							})
					}))
				c.Show(
					"α belongs to the cocycles",
					BySets(cochain_complex.CocyclesDef.At(Q, zero), term, parts[0], differential))
			})
	}),
})}

// zeroFaceComposite says that the two faces of a degree-one tuple
// both refine the same morphism.
var zeroFaceComposite = zeroFaceCompositeThm{family.Add(registry.ProofEntry{
	Name: "zeroFaceComposite",
	Key:  "prop_b67972cf017e1ede",
	Build: family.Theorem(Statement{
		Binders:    "∀C:category_ops(A, M). ∀S:set(M). ∀t:prod(num, num → prod(M, M)).",
		Hypotheses: []string{"t ∈ overlap_tuples(C, S, 1)"},
		Conclusion: "«composite»(overlap_delete(t, 1)) = «composite»(overlap_delete(t, 0))",
		Abbrev: Abbrev{
			{Name: "composite", Text: "λu:prod(num, num → prod(M, M)). " +
				"    C.compose(fst(snd(u, 0)), snd(snd(u, 0)))"},
		},
	}, func(
		b *Argument,
		C *Expr[CategoryOps[A, M]],
		S *Expr[Set[M]],
		t *Expr[overlapTuple],
		given Fact,
	) {
		laws := b.Conjuncts(
			b.Unfolded(given, OverlapTuplesDef),
			"the tuple has degree one",
			"the entries share a composite",
			"the rest is padding")
		degree, composite := laws[0], laws[1]
		small := b.Have(
			"both zero and one are valid and only zero is below one",
			"0 ≤ 1 ∧ 1 ≤ 1 ∧ 0 < 1 ∧ ¬(0 < 0) ∧ 0 + 1 = 1",
			ByArith())
		b.Show(
			"the composite of either face is the composite of its retained entry",
			Simp(Fwd(OverlapDeleteDef), Fwd(pairs.Snd), Fwd(degree)),
			By(small, composite.At(b.Ctx().Nat(1))))
	}),
})}

// zeroTupleComposite — a tuple of degree zero on a family of arrows into U
// composes to an arrow into U from the object the tuple lives over.
var zeroTupleComposite = zeroTupleCompositeThm{family.Add(registry.ProofEntry{
	Name: "zeroTupleComposite",
	Key:  "prop_dc0fad5a8aca6b5c",
	Build: family.Theorem(Statement{
		Binders: "∀C:category_ops(A, M). ∀U:A. ∀S:set(M). ∀t:prod(num, num → prod(M, M)).",
		Hypotheses: []string{
			"category(C)",
			"S ⊆ C.morphisms",
			"∀f:M. f ∈ S ⇒ C.target(f) = U",
			"t ∈ overlap_tuples(C, S, 0)",
		},
		Conclusion: "«composite» ∈ C.morphisms ∧ " +
			"C.source(«composite») = overlap_source(C, t) ∧ " +
			"C.target(«composite») = U",
		Abbrev: Abbrev{
			{Name: "composite", Text: "C.compose(fst(snd(t, 0)), snd(snd(t, 0)))"},
		},
	}, func(
		a *Argument,
		C *Expr[CategoryOps[A, M]],
		U *Expr[A],
		S *Expr[Set[M]],
		t *Expr[overlapTuple],
		isCategory, inMorphisms, intoU, tuple Fact,
	) {
		entries := a.Have(
			"the entries of t are composable arrows, the first into U",
			"fst(snd(t, 0)) ∈ C.morphisms ∧ "+
				"C.target(fst(snd(t, 0))) = U ∧ "+
				"snd(snd(t, 0)) ∈ C.morphisms ∧ "+
				"C.target(snd(snd(t, 0))) = C.source(fst(snd(t, 0)))",
			BySets(tuple, inMorphisms, intoU, OverlapZeroTupleCoordinates.At(C, S, t)))
		a.Show(
			"their composite runs from the tuple's object to U",
			By(
				entries,
				category.CompositeMorphism.Read(isCategory).AsFact().At(
					a.TermAs[M]("snd(snd(t, 0))"), a.TermAs[M]("fst(snd(t, 0))")),
				OverlapSourceDef.At(C, t)))
	}),
})}

// CechAugmentationCocycle — restricting a section over U along the
// composite of each tuple of degree zero gives a 0-cocycle on a family of
// arrows into U: it is natural, and the two faces of a tuple of degree one
// have one composite.
var CechAugmentationCocycle = cechAugmentationCocycleThm{family.Add(registry.ProofEntry{
	Name: "CechAugmentationCocycle",
	Key:  "prop_4a813f87c93c8d6e",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀U:A. " +
			"∀S:set(M). " +
			"∀s:D.",
		Hypotheses: []string{
			"module_site_presheaf(R, C, F, res)",
			"S ⊆ C.morphisms",
			"∀f:M. f ∈ S ⇒ C.target(f) = U",
			"s ∈ F(U).carrier",
		},
		Conclusion: "«aug» ∈ cocycles(site_cech_complex(R, C, F, res, S), 0)",
		Abbrev: Abbrev{
			{Name: "aug", Text: "site_cech_augmentation(C, F, res, S, s)"},
			{Name: "composite", Text: "λt:prod(num, num → prod(M, M)). " +
				"    C.compose(fst(snd(t, 0)), snd(snd(t, 0)))"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		U *Expr[A],
		S *Expr[Set[M]],
		s *Expr[D],
		presheaf, inMorphisms, intoU, section Fact,
	) {
		sections := b.Conjuncts(
			b.Unfolded(site.ModulePresheafSets.Read(presheaf), site.SitePresheafDef),
			"C is a category",
			"restrictions carry sections",
			"restrictions along identities",
			"restrictions along composites")
		isCategory := sections[0]
		aug := b.TermAs[Fun[overlapTuple, D]]("«aug»")
		eval := b.Have(
			"on the tuples the augmentation reads a restriction",
			"∀t:prod(num, num → prod(M, M)). t ∈ overlap_tuples(C, S, 0) ⇒ «aug»(t) = res(«composite»(t), s)",
			Derive(func(c *Argument) {
				c.FixAs[overlapTuple]("t")
				tuple := c.Assume()
				c.Show(
					"compute the augmentation",
					Simp(Fwd(SiteCechAugmentationDef), Fwd(tuple)),
					Basic())
			}))
		onTuples := b.Have(
			"the values over tuples are sections",
			Statement{
				Binders:    "∀t:prod(num, num → prod(M, M)).",
				Hypotheses: []string{"t ∈ overlap_tuples(C, S, 0)"},
				Conclusion: "«aug»(t) ∈ F(overlap_source(C, t)).carrier",
			},
			Derive(func(c *Argument) {
				t := c.FixAs[overlapTuple]("t")
				tuple := c.Assume()
				c.Show(
					"restrictions carry sections to sections",
					By(
						tuple,
						section,
						eval.At(t),
						isCategory,
						inMorphisms,
						intoU,
						zeroTupleComposite.At(C, U, S, t),
						sections[1].At(c.TermAs[M]("«composite»(t)"), s)))
			}))
		offTuples := b.Have(
			"values off the tuples are the coordinate zero",
			Statement{
				Binders:    "∀t:prod(num, num → prod(M, M)).",
				Hypotheses: []string{"t ∉ overlap_tuples(C, S, 0)"},
				Conclusion: "«aug»(t) = F(overlap_source(C, t)).zero",
			},
			Derive(func(c *Argument) {
				c.FixAs[overlapTuple]("t")
				off := c.Assume()
				c.Show(
					"read the normalization",
					Simp(Fwd(SiteCechAugmentationDef), Fwd(off)),
					Basic())
			}))
		natural := b.Have(
			"the augmentation commutes with restrictions",
			Statement{
				Binders: "∀t:prod(num, num → prod(M, M)). ∀h:M.",
				Hypotheses: []string{
					"t ∈ overlap_tuples(C, S, 0)",
					"h ∈ C.morphisms",
					"C.target(h) = overlap_source(C, t)",
				},
				Conclusion: "«aug»(overlap_pull(C, t, h)) = res(h, «aug»(t))",
			},
			Derive(func(c *Argument) {
				t, h := c.FixAs[overlapTuple]("t"), c.FixAs[M]("h")
				arrow := c.Assume()
				f, g := c.TermAs[M]("fst(snd(t, 0))"), c.TermAs[M]("snd(snd(t, 0))")
				pulled := c.TermAs[overlapTuple]("overlap_pull(C, t, h)")
				entries := c.Have(
					"the entries of t are composable with each other and with h",
					"fst(snd(t, 0)) ∈ C.morphisms ∧ "+
						"snd(snd(t, 0)) ∈ C.morphisms ∧ "+
						"C.target(h) = C.source(snd(snd(t, 0))) ∧ "+
						"C.target(snd(snd(t, 0))) = C.source(fst(snd(t, 0)))",
					BySets(arrow, inMorphisms, OverlapZeroTupleCoordinates.At(C, S, t)))
				composite := c.Have(
					"the pulled tuple's composite is the composite of t followed by h",
					"«composite»(overlap_pull(C, t, h)) = C.compose(«composite»(t), h)",
					c.Have(
						"the pulled tuple reads the composite leg at zero",
						"overlap_pull(C, t, h) = "+
							"(0, λj:num. COND(j = 0, (fst(snd(t, 0)), C.compose(snd(snd(t, 0)), h)), junk))",
						By(arrow, OverlapZeroTupleCoordinates.At(C, S, t), OverlapZeroTuplePrecompose.At(C, f, g, h))).Rw(),
					Simp(Fwd(pairs.Fst), Fwd(pairs.Snd)),
					By(arrow, entries, category.Assoc.Read(isCategory).AsFact().At(h, g, f)))
				c.Show(
					"restriction along a composite is restriction in two steps",
					By(
						arrow,
						section,
						composite,
						isCategory,
						inMorphisms,
						intoU,
						OverlapPullTuple.At(C, S, c.Ctx().Nat(0), t, h),
						zeroTupleComposite.At(C, U, S, t),
						eval.At(t),
						eval.At(pulled),
						sections[3].At(h, c.TermAs[M]("«composite»(t)"), s)))
			}))
		faces := b.Have(
			"the two faces of a tuple of degree one have one composite",
			Statement{
				Binders:    "∀t:prod(num, num → prod(M, M)).",
				Hypotheses: []string{"t ∈ overlap_tuples(C, S, 1)"},
				Conclusion: "«aug»(overlap_delete(t, 1)) = «aug»(overlap_delete(t, 0))",
			},
			Derive(func(c *Argument) {
				t := c.FixAs[overlapTuple]("t")
				tuple := c.Assume()
				zero, one := c.Ctx().Nat(0), c.Ctx().Nat(1)
				c.Show(
					"the restrictions agree because the composites agree",
					By(
						c.Have(
							"the tuple is in the successor degree",
							"t ∈ overlap_tuples(C, S, 0 + 1)",
							ByArith(tuple)),
						tuple,
						zeroFaceComposite.At(C, S, t),
						OverlapFaceTuple.At(C, S, zero, one, t),
						OverlapFaceTuple.At(C, S, zero, zero, t),
						eval.At(c.TermAs[overlapTuple]("overlap_delete(t, 1)")),
						eval.At(c.TermAs[overlapTuple]("overlap_delete(t, 0)"))))
			}))
		b.Show(
			"a natural cochain of degree zero whose faces agree is a cocycle",
			By(
				presheaf,
				b.Have(
					"the augmentation belongs to degree zero",
					"«aug» ∈ site_cech_terms(C, F, res, S, 0)",
					By(onTuples, offTuples, natural, InSiteCechTerms.At(C, F, res, S, b.Ctx().Nat(0), aug))),
				faces,
				cechZeroCocycle.At(R, C, F, res, S, aug)))
	}),
})}

// cechAugmentationIdentity recovers the restriction along a cover
// member at its identity tuple.
var cechAugmentationIdentity = cechAugmentationIdentityThm{family.Add(registry.ProofEntry{
	Name: "cechAugmentationIdentity",
	Key:  "prop_ea55109f2e41f8e1",
	Build: family.Theorem(Statement{
		Binders: "∀C:category_ops(A, M). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀S:set(M). " +
			"∀f:M. " +
			"∀s:D.",
		Hypotheses: []string{"category(C)", "S ⊆ C.morphisms", "f ∈ S"},
		Conclusion: "site_cech_augmentation(C, F, res, S, s, «tuple») = res(f, s)",
		Abbrev: Abbrev{
			{Name: "tuple", Text: "(0, λj:num. COND(j = 0, (f, C.identity(C.source(f))), junk))"},
		},
	}, func(
		b *Argument,
		C *Expr[CategoryOps[A, M]],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		S *Expr[Set[M]],
		f *Expr[M],
		s *Expr[D],
		given Fact,
	) {
		laws := b.Conjuncts(
			given,
			"the category",
			"S is a family of morphisms",
			"f lies in S")
		siteCategory, morphisms, member := laws[0], laws[1], laws[2]
		morph := b.Have(
			"the member f is a morphism",
			"f ∈ C.morphisms",
			BySets(morphisms, member))
		source := b.Have(
			"the source of f is an object",
			"C.source(f) ∈ C.objects",
			By(morph, category.MorphismEnds.Read(siteCategory).AsFact().At(f)))
		W := b.TermAs[A]("C.source(f)")
		id := b.TermAs[M]("C.identity(C.source(f))")
		valid := b.Have(
			"the identity tuple lies in degree zero",
			"«tuple» ∈ overlap_tuples(C, S, 0)",
			By(
				source,
				member,
				category.IdentityMorphism.Read(siteCategory).AsFact().At(W),
				ZeroOverlapTuple.At(C, S, f, id)))
		b.Show(
			"the composite with the identity is f",
			Simp(Fwd(SiteCechAugmentationDef), Fwd(valid), Fwd(pairs.Fst), Fwd(pairs.Snd)),
			By(Normalized, morph, category.RightUnit.Read(siteCategory).AsFact().At(f)))
	}),
})}

// CechZeroGlue recovers a section by gluing the values of a cocycle at
// the degree-zero tuples whose legs are identities.
var CechZeroGlue = cechZeroGlueThm{family.Add(registry.ProofEntry{
	Name: "CechZeroGlue",
	Key:  "prop_c67034d737291b9a",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀J:(A → set(set(M))). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀U:A. " +
			"∀S:set(M). " +
			"∀α:(prod(num, num → prod(M, M)) → D).",
		Hypotheses: []string{
			"coverage(C, J)",
			"module_site_sheaf(R, C, J, F, res)",
			"U ∈ C.objects",
			"S ∈ J(U)",
			"α ∈ cocycles(site_cech_complex(R, C, F, res, S), 0)",
		},
		Conclusion: "∃s:D. s ∈ F(U).carrier ∧ site_cech_augmentation(C, F, res, S, s) = α",
		Abbrev: Abbrev{
			{Name: "tuple", Text: "λf:M. λg:M. (0, λj:num. COND(j = 0, (f, g), junk))"},
			{Name: "sections", Text: "λf:M. α(«tuple»(f, C.identity(C.source(f))))"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		J *Arrow2[A, Set[M], Bool],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		U *Expr[A],
		S *Expr[Set[M]],
		α *Arrow[overlapTuple, D],
		given Fact,
	) {
		hypotheses := b.Conjuncts(
			given,
			"the coverage",
			"the sheaf of modules",
			"U is an object",
			"S covers U",
			"the cocycle")
		coverage, sheafModules, uObject, sCoversU, cocycle2 :=
			hypotheses[0], hypotheses[1], hypotheses[2], hypotheses[3], hypotheses[4]
		siteCategory := b.Have(
			"the site is a category",
			"category(C)",
			By(coverage, site.CoverageCategory.At(C, J)))
		sheaf := b.Conjuncts(
			b.Unfolded(sheafModules, site.ModuleSiteSheafDef),
			"the module presheaf",
			"the carrier sheaf")
		gluing := b.Conjuncts(
			b.Unfolded(sheaf[1], site.SiteSheafDef),
			"the carrier presheaf",
			"separatedness",
			"gluing")
		restrictions := b.Conjuncts(
			b.Unfolded(gluing[0], site.SitePresheafDef),
			"the site category",
			"restriction carries sections",
			"restriction along identities",
			"restriction along composites")
		arrows := b.Have(
			"the arrows in S have target U",
			"∀f:M. f ∈ S ⇒ f ∈ C.morphisms ∧ C.target(f) = U",
			Derive(func(c *Argument) {
				f := c.FixAs[M]("f")
				c.Show(
					"apply the coverage arrow law",
					By(coverage, uObject, sCoversU, c.Assume(), site.CoverageArrows.At(C, J, U, S, f)))
			}))
		subset := b.Have(
			"S consists of morphisms",
			"S ⊆ C.morphisms",
			BySets(arrows))
		closed := b.Have(
			"a cocycle is a degree-zero cochain with equal faces",
			"α ∈ site_cech_terms(C, F, res, S, 0) ∧ "+
				"(∀t:prod(num, num → prod(M, M)). "+
				"    t ∈ overlap_tuples(C, S, 1) ⇒ α(overlap_delete(t, 1)) = α(overlap_delete(t, 0)))",
			By(sheaf[0], cocycle2, cechZeroCocycle.At(R, C, F, res, S, α)))
		cocycle := b.Conjuncts(
			closed,
			"the degree-zero cochain",
			"the face equality")
		laws := b.Have(
			"read the cochain at its tuples and their pullbacks",
			"(∀t:prod(num, num → prod(M, M)). "+
				"    t ∈ overlap_tuples(C, S, 0) ⇒ α(t) ∈ F(overlap_source(C, t)).carrier) ∧ "+
				"(∀t:prod(num, num → prod(M, M)). "+
				"    t ∉ overlap_tuples(C, S, 0) ⇒ α(t) = F(overlap_source(C, t)).zero) ∧ "+
				"(∀t:prod(num, num → prod(M, M)). ∀g:M. "+
				"    t ∈ overlap_tuples(C, S, 0) ∧ g ∈ C.morphisms ∧ C.target(g) = overlap_source(C, t) ⇒ "+
				"    α(overlap_pull(C, t, g)) = res(g, α(t)))",
			By(cocycle[0], InSiteCechTerms.At(C, F, res, S, b.Ctx().Nat(0), α)))
		cochain := b.Conjuncts(
			laws,
			"the cochain gives sections",
			"the cochain is zero off degree zero",
			"the cochain is natural")
		values := b.Have(
			"the values at identities are sections",
			"∀f:M. f ∈ S ⇒ «sections»(f) ∈ F(C.source(f)).carrier",
			Derive(func(c *Argument) {
				f := c.FixAs[M]("f")
				in := c.Assume()
				W := c.TermAs[A]("C.source(f)")
				id := c.TermAs[M]("C.identity(C.source(f))")
				t := c.TermAs[overlapTuple]("«tuple»(f, C.identity(C.source(f)))")
				end := c.Have(
					"the source of the member f is an object",
					"C.source(f) ∈ C.objects",
					By(in, arrows.At(f), category.MorphismEnds.Read(siteCategory).AsFact().At(f)))
				identity := c.Have(
					"the identity is an arrow with both ends at the source of f",
					"C.identity(C.source(f)) ∈ C.morphisms ∧ "+
						"C.source(C.identity(C.source(f))) = C.source(f) ∧ "+
						"C.target(C.identity(C.source(f))) = C.source(f)",
					By(end, category.IdentityMorphism.Read(siteCategory).AsFact().At(W)))
				c.Show(
					"the identity tuple lies over the source of its family member",
					By(in, identity, ZeroOverlapTuple.At(C, S, f, id), cochain[0].At(t)))
			}))
		pulled := b.Have(
			"the value on a tuple is the restriction of the value at its identity",
			Statement{
				Binders: "∀f g:M.",
				Hypotheses: []string{
					"f ∈ S",
					"g ∈ C.morphisms",
					"C.target(g) = C.source(f)",
				},
				Conclusion: "α(«tuple»(f, g)) = res(g, «sections»(f))",
			},
			Derive(func(c *Argument) {
				f, g := c.FixAs[M]("f"), c.FixAs[M]("g")
				in := c.Assume()
				id := c.TermAs[overlapTuple]("«tuple»(f, C.identity(C.source(f)))")
				idTuple := c.Have(
					"the tuple is pulled from the identity tuple",
					"«tuple»(f, C.identity(C.source(f))) ∈ overlap_tuples(C, S, 0) ∧ "+
						"overlap_source(C, «tuple»(f, C.identity(C.source(f)))) = C.source(f) ∧ "+
						"overlap_pull(C, «tuple»(f, C.identity(C.source(f))), g) = «tuple»(f, g)",
					By(in, subset, siteCategory, OverlapZeroTupleIdentityPull.At(C, S, f, g)))
				c.Show(
					"apply naturality to the pullback of the identity tuple",
					By(in, idTuple, cochain[2].At(id, g)))
			}))
		compatible := b.Have(
			"the sections agree on common refinements",
			Statement{
				Binders: "∀f f' g g':M.",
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
				Conclusion: "res(g, «sections»(f)) = res(g', «sections»(f'))",
			},
			Derive(func(c *Argument) {
				f, fPrime, g, gPrime := c.FixAs[M]("f"), c.FixAs[M]("f'"), c.FixAs[M]("g"), c.FixAs[M]("g'")
				in := c.Assume()
				t := c.TermAs[overlapTuple]("(1, λj:num. COND(j = 0, (f, g), COND(j = 1, (f', g'), junk)))")
				faces := c.Have(
					"the two pairs are the faces of a degree-one tuple",
					"(1, λj:num. COND(j = 0, (f, g), COND(j = 1, (f', g'), junk))) ∈ overlap_tuples(C, S, 1) ∧ "+
						"overlap_delete((1, λj:num. COND(j = 0, (f, g), COND(j = 1, (f', g'), junk))), 0) = "+
						"«tuple»(f', g') ∧ "+
						"overlap_delete((1, λj:num. COND(j = 0, (f, g), COND(j = 1, (f', g'), junk))), 1) = «tuple»(f, g)",
					By(in, OneOverlapTuple.At(C, S, f, fPrime, g, gPrime)))
				c.Show(
					"the cocycle equality compares the restrictions",
					By(in, faces, cocycle[1].At(t), pulled.At(f, g), pulled.At(fPrime, gPrime)))
			}))
		s, glue := b.ObtainAs[D](
			"glue the compatible sections over the cover",
			"∃s:D. s ∈ F(U).carrier ∧ (∀f:M. f ∈ S ⇒ res(f, s) = «sections»(f))",
			By(uObject, sCoversU, values, compatible, gluing[2].At(U, S, b.TermAs[Fun[M, D]]("«sections»"))))
		parts := b.Conjuncts(
			glue,
			"the glued section over U",
			"its restrictions are the given family")
		b.Take(s)
		b.Do(SplitConj(
			Case(
				"the glued section lies over U",
				By(parts[0])),
			Case(
				"its augmentation is the original cocycle",
				Funext(),
				Derive(func(c *Argument) {
					t := c.FixAs[overlapTuple]("t")
					c.Cases(c.Term("t ∈ overlap_tuples(C, S, 0)"))
					c.When(
						"a tuple in degree zero",
						func(d *Argument, valid Fact) {
							f, g := d.TermAs[M]("fst(snd(t, 0))"), d.TermAs[M]("snd(snd(t, 0))")
							data := d.Have(
								"read the arrows of the tuple",
								"t = «tuple»(fst(snd(t, 0)), snd(snd(t, 0))) ∧ "+
									"fst(snd(t, 0)) ∈ S ∧ "+
									"snd(snd(t, 0)) ∈ C.morphisms ∧ "+
									"C.target(snd(snd(t, 0))) = C.source(fst(snd(t, 0)))",
								By(valid, OverlapZeroTupleCoordinates.At(C, S, t)))
							d.Show(
								"the augmentation agrees by restriction along the composite",
								Simp(Fwd(SiteCechAugmentationDef), Fwd(valid)),
								By(data, parts[0], parts[1].At(f), arrows.At(f), pulled.At(f, g), restrictions[3].At(g, f, s)))
						})
					c.Otherwise(
						"outside degree zero",
						func(d *Argument, off Fact) {
							d.Show(
								"both functions take the coordinate zero",
								Simp(Fwd(SiteCechAugmentationDef), Fwd(off)),
								By(off, cochain[1].At(t)))
						})
				})),
		))
	}),
})}

// CechZero — For a sheaf, the 0-cocycles on a covering family of U are the
// sections over U: the augmentation, restricting a section along the
// composite of each tuple of degree zero, is an isomorphism onto them.
// It is linear into the product over all tuples, the family of the
// restrictions (function_module.IndexedFamilyHom); separation makes it
// injective and gluing makes every cocycle an augmentation, so it is an
// isomorphism onto its image (module_homomorphism.IsomorphismOntoImage).
var CechZero = cechZeroThm{family.Add(registry.ProofEntry{
	Name: "CechZero",
	Key:  "prop_a30ed4fe5de52e8",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀J:(A → set(set(M))). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀U:A. " +
			"∀S:set(M).",
		Hypotheses: []string{
			"coverage(C, J)",
			"module_site_sheaf(R, C, J, F, res)",
			"U ∈ C.objects",
			"S ∈ J(U)",
		},
		Conclusion: "module_isomorphism(R, " +
			"    F(U), " +
			"    restrict_module(complex_module(«cech»(S), 0), cocycles(«cech»(S), 0)), " +
			"    site_cech_augmentation(C, F, res, S))",
		Abbrev: Abbrev{
			{Name: "aug", Text: "site_cech_augmentation(C, F, res, S)"},
			{Name: "composite", Text: "λt:prod(num, num → prod(M, M)). " +
				"    C.compose(fst(snd(t, 0)), snd(snd(t, 0)))"},
			{Name: "all", Text: "{t:prod(num, num → prod(M, M)) | t ∈ overlap_tuples(C, S, fst(t))}"},
		},
	}, func(
		a *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		J *Arrow2[A, Set[M], Bool],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		U *Expr[A],
		S *Expr[Set[M]],
		coverage, sheaf, object, covering Fact,
	) {
		arrows := a.Conjuncts(
			GroupPremises(coverage, object, covering, site.CoveringFamilyArrows.At(C, J, U, S)),
			"S consists of morphisms",
			"the members of S are arrows into U")
		parts := a.Conjuncts(
			a.Unfolded(sheaf, site.ModuleSiteSheafDef),
			"F is a presheaf of modules",
			"its sections are a sheaf of sets")
		presheaf := parts[0]
		separated := a.Conjuncts(
			a.Unfolded(parts[1], site.SiteSheafDef),
			"the sections are a presheaf of sets",
			"sections agreeing on a covering family are equal",
			"compatible families of sections glue")[1]
		category := a.Have(
			"the base is a category",
			"category(C)",
			By(site.ModulePresheafSets.Read(presheaf), site.SitePresheafDef))
		zero := a.Ctx().Nat(0)
		augmentation := a.TermAs[Fun2[D, overlapTuple, D]]("«aug»")
		sections := a.TermAs[Set[D]]("F(U).carrier")
		restrictions := a.Have(
			"at a tuple of degree zero, restriction along its composite is linear",
			Statement{
				Binders:    "∀t:prod(num, num → prod(M, M)).",
				Hypotheses: []string{"t ∈ overlap_tuples(C, S, 0)"},
				Conclusion: "module_homomorphism(R, F(U), F(overlap_source(C, t)), res(«composite»(t)))",
			},
			Derive(func(b *Argument) {
				t := b.FixAs[overlapTuple]("t")
				tuple := b.Assume()
				b.Show(
					"the composite is an arrow into U from the tuple's object",
					By(
						tuple,
						category,
						arrows[0],
						arrows[1],
						zeroTupleComposite.At(C, U, S, t),
						site.ModulePresheafLinear.Read(presheaf).AsFact().At(b.TermAs[M]("«composite»(t)"))))
			}))
		intoProduct := a.Have(
			"into the product over all tuples the augmentation is the family of these restrictions",
			"module_homomorphism(R, F(U), «coordinates», «aug»)",
			By(
				object,
				restrictions,
				site.ModulePresheafModule.Read(presheaf).AsFact().At(U),
				overlapTuplesAmongAll.At(C, S, zero),
				a.Have(
					"over every tuple the sections form a module",
					"∀t:prod(num, num → prod(M, M)). t ∈ «all» ⇒ module_on(R, F(overlap_source(C, t)))",
					Derive(func(b *Argument) {
						t := b.FixAs[overlapTuple]("t")
						b.Show(
							"the tuple lives over an object",
							BySets(b.Assume(), CechCoordinateModule.At(R, C, F, res, S, t), presheaf))
					})),
				a.Have(
					"the augmentation restricts along the composite at a tuple of degree zero and is zero elsewhere",
					"«aug» = "+
						"λs:D. λt:prod(num, num → prod(M, M)). "+
						"    COND(t ∈ overlap_tuples(C, S, 0), res(«composite»(t), s), F(overlap_source(C, t)).zero)",
					Funext(),
					Simp(Fwd(SiteCechAugmentationDef)),
					Basic()),
				function_module.IndexedFamilyHom.At(R,
					F.Apply(U),
					a.TermAs[Set[overlapTuple]]("«all»"),
					a.TermAs[Set[overlapTuple]]("overlap_tuples(C, S, 0)"),
					a.TermAs[Fun[overlapTuple, ModuleOps[B, D]]](
						"λt:prod(num, num → prod(M, M)). F(overlap_source(C, t))"),
					a.TermAs[Fun2[overlapTuple, D, D]]("λt:prod(num, num → prod(M, M)). res(«composite»(t))"))))
		cocycles := a.Have(
			"the augmentation of a section is a cocycle",
			"∀s:D. s ∈ F(U).carrier ⇒ «aug»(s) ∈ cocycles(«cech»(S), 0)",
			By(presheaf, arrows[0], arrows[1], CechAugmentationCocycle))
		intoCochains := a.Have(
			"so it is linear into the cochains of degree zero",
			"module_homomorphism(R, F(U), complex_module(«cech»(S), 0), «aug»)",
			By(
				intoProduct,
				presheaf,
				arrows[0],
				a.Have(
					"the augmentation of a section is a cochain of degree zero",
					"∀s:D. s ∈ F(U).carrier ⇒ «aug»(s) ∈ site_cech_terms(C, F, res, S, 0)",
					Derive(func(b *Argument) {
						s := b.FixAs[D]("s")
						b.Show(
							"a cocycle is a cochain",
							By(
								b.Assume(),
								presheaf,
								cocycles.At(s),
								cechZeroCocycle.At(R, C, F, res, S, b.TermAs[Fun[overlapTuple, D]]("«aug»(s)"))))
					})),
				SiteCechDegreeModule.At(R, C, F, res, S, zero),
				CechDegreeSubmodule.At(R, C, F, res, S, zero),
				module_homomorphism.HomCorestrict))
		injective := a.Have(
			"separation makes the augmentation injective",
			"injective_on(F(U).carrier, «aug»)",
			Simp(Fwd(functions.InjectiveOnDef)),
			Derive(func(b *Argument) {
				s, u := b.FixAs[D]("s"), b.FixAs[D]("u")
				equal := b.Assume()
				b.Show(
					"the two sections restrict alike to every member, read at its identity tuple",
					By(
						object,
						covering,
						equal,
						b.Have(
							"the restrictions of the sections agree along the cover",
							"∀f:M. f ∈ S ⇒ res(f, s) = res(f, u)",
							Derive(func(c *Argument) {
								f := c.FixAs[M]("f")
								c.Show(
									"evaluate the two augmentations at the identity tuple of f",
									By(
										equal,
										c.Assume(),
										category,
										arrows[0],
										cechAugmentationIdentity.At(C, F, res, S, f, s),
										cechAugmentationIdentity.At(C, F, res, S, f, u)))
							})),
						separated.At(U, S, s, u)))
			}))
		image := a.Have(
			"gluing makes every cocycle an augmentation",
			"image(«aug», F(U).carrier) = cocycles(«cech»(S), 0)",
			Simp(Fwd(set_basic.Extension)),
			Derive(func(b *Argument) {
				α := b.FixAs[Fun[overlapTuple, D]]("α")
				inImage := set_basic.InImage.At(augmentation, sections, α)
				b.Iff()
				b.Forward(
					"an augmentation is a cocycle",
					func(c *Argument, member Fact) {
						s, preimage := c.ObtainAs[D](
							"choose a preimage section",
							"∃s:D. s ∈ F(U).carrier ∧ «aug»(s) = α",
							By(member, inImage))
						c.Show(
							"the augmentation of a section is a cocycle",
							By(preimage, cocycles.At(s)))
					})
				b.Backward(
					"a cocycle is the augmentation of the section it glues to",
					func(c *Argument, member Fact) {
						c.Show(
							"the glued section is a preimage",
							By(coverage, sheaf, object, covering, member, CechZeroGlue.At(R, C, J, F, res, U, S, α), inImage))
					})
			}))
		a.Show(
			"an injective linear map is an isomorphism onto its image",
			By(
				intoCochains,
				injective,
				image,
				module_homomorphism.IsomorphismOntoImage.At(
					R,
					F.Apply(U),
					a.TermAs[ModuleOps[B, Fun[overlapTuple, D]]]("complex_module(«cech»(S), 0)"),
					augmentation)))
	}),
	Reading: "Where the empty family covers U both sides are the zero module. " +
		"The coverage is read only for the members of S being morphisms into U.",
})}
