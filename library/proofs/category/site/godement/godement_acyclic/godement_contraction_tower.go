package godement_acyclic

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_germ_families"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/registry"
)

// godementContractionTower — a retraction of the augmentation gives, in every
// degree n, a contraction pair of maps of presheaves on the Godement terms:
// the retraction starts it, and each pair lifts to the next degree through the
// germ comparisons.
var godementContractionTower = godementContractionTowerThm{family.Add(registry.ProofEntry{
	Name: "godementContractionTower",
	Key:  "prop_5633aefcec5446c",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀J:(A → set(set(M))). " +
			"∀X:set(I). " +
			"∀P:(I → A → set(Z)). " +
			"∀a:(I → M → Z → Z). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀p:(A → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))) → D). " +
			"∀n:num.",
		Hypotheses: []string{
			"coverage(C, J)",
			"«sitePoints»",
			"module_site_presheaf(R, C, F, res)",
			"«retractionMap»",
			"«retractionLaw»",
		},
		Conclusion: "∃v w:(A → " +
			"        set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))) → " +
			"        set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). " +
			"    «contractionPair»(n, v, w)",
		Abbrev: Abbrev{
			{Name: "termFamilies", Text: "λk:num. " +
				"    godement_sheaf(C, X, P, a, «godementTerm»(k), «godementRestriction»(k))"},
			{Name: "nextRead", Text: "λk:num. " +
				"λV:A. " +
				"λγ:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). " +
				"λq:prod(I, Z). " +
				"    COND(q ∈ godement_lifts(X, P)(V), " +
				"        ⋃{ " +
				"            (λr:(prod(num, num → prod(I, Z)) → prod(A, prod(Z, set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))))). λq:prod(I, Z). site_germ(C, P(fst(q)), a(fst(q)), λW:A. godement_module(R, C, X, P, a, F, res, k)(W).carrier, godement_restriction(R, C, X, P, a, F, res, k), fst(r(«singlePath»(q))), fst(snd(r(«singlePath»(q)))), snd(snd(r(«singlePath»(q))))))((λt:(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). λc:prod(num, num → prod(I, Z)). (fst(t(c)), fst(snd(t(c))), godement_class(R, C, X, P, a, F, res, k)(fst(t(c)), «subtree»(t, snd(c, 0)))))(t), q):set( " +
				"                prod(A, prod(Z, set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))))) | " +
				"            t:prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)) | " +
				"            t ∈ γ}, " +
				"        (λq:prod(I, Z). " +
				"            site_stalk(C, " +
				"                P(fst(q)), " +
				"                a(fst(q)), " +
				"                godement_module(R, C, X, P, a, F, res, k), " +
				"                godement_restriction(R, C, X, P, a, F, res, k)))(q).zero)"},
			{Name: "baseRead", Text: "λU:A. " +
				"λγ:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). " +
				"λq:prod(I, Z). " +
				"    COND(q ∈ godement_lifts(X, P)(U), " +
				"        ⋃{ " +
				"            (λτ:(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). λq:prod(I, Z). site_germ(C, P(fst(q)), a(fst(q)), λW:A. F(W).carrier, res, fst(τ(«singlePath»(q))), fst(snd(τ(«singlePath»(q)))), snd(snd(τ(«singlePath»(q))))))(τ, q):set( " +
				"                prod(A, prod(Z, D))) | " +
				"            τ:prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)) | " +
				"            τ ∈ γ}, " +
				"        (λq:prod(I, Z). site_stalk(C, P(fst(q)), a(fst(q)), F, res))(q).zero)"},
			{Name: "baseUnit", Text: "godement_unit(R, C, X, P, a, F, res)"},
			{Name: "baseShift", Text: "λW:A. " +
				"    indexed_module_map(godement_lifts(X, P, W), " +
				"        λξ:prod(I, Z). " +
				"            site_stalk(C, P(fst(ξ)), a(fst(ξ)), «godementTerm»(0), «godementRestriction»(0)), " +
				"        λξ:prod(I, Z). " +
				"            site_stalk_map(C, " +
				"                P(fst(ξ)), " +
				"                a(fst(ξ)), " +
				"                λW:A. «godementTerm»(0)(W).carrier, " +
				"                «godementRestriction»(0), " +
				"                «baseUnit»))"},
			{Name: "retractionMap", Text: "site_sheaf_map(R, " +
				"    C, " +
				"    «godementTerm»(0), " +
				"    «godementRestriction»(0), " +
				"    F, " +
				"    res, " +
				"    p)"},
			{Name: "retractionLaw", Text: "∀U:A. ∀z:D. " +
				"    U ∈ C.objects ∧ z ∈ F(U).carrier ⇒ p(U, «baseUnit»(U, z)) = z"},
			{Name: "mapZeroThrough", Text: "λW:A. " +
				"    indexed_module_map(godement_lifts(X, P, W), " +
				"        λξ:prod(I, Z). site_stalk(C, P(fst(ξ)), a(fst(ξ)), F, res), " +
				"        λξ:prod(I, Z). site_stalk_map(C, P(fst(ξ)), a(fst(ξ)), λW:A. F(W).carrier, res, p))"},
			{Name: "firstRetraction", Text: "λv:(A → " +
				"        set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))) → " +
				"        set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). " +
				"    site_sheaf_map(R, " +
				"        C, " +
				"        «godementTerm»(0 + 1), " +
				"        «godementRestriction»(0 + 1), " +
				"        «godementTerm»(0), " +
				"        «godementRestriction»(0), " +
				"        v) ∧ " +
				"    (∀U:A. ∀x:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). " +
				"        U ∈ C.objects ∧ x ∈ «godementTerm»(0 + 1, U).carrier ⇒ " +
				"        «baseRead»(U, v(U, x)) = «mapZeroThrough»(U, «nextRead»(0, U, x)))"},
			{Name: "firstSplitLaws", Text: "λv:(A → " +
				"        set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))) → " +
				"        set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). " +
				"    (∀U:A. ∀x:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). " +
				"        U ∈ C.objects ∧ x ∈ «godementTerm»(0, U).carrier ⇒ " +
				"        v(U, «classCoface»(0, 0, U, x)) = «baseUnit»(U, p(U, x))) ∧ " +
				"    (∀U:A. ∀x:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). " +
				"        U ∈ C.objects ∧ x ∈ «godementTerm»(0, U).carrier ⇒ v(U, «classCoface»(0, 1, U, x)) = x)"},
			{Name: "termMap", Text: "λk:num. " +
				"λv:(A → " +
				"        set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))) → " +
				"        set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). " +
				"    site_sheaf_map(R, " +
				"        C, " +
				"        «godementTerm»(k + 1), " +
				"        «godementRestriction»(k + 1), " +
				"        «godementTerm»(k), " +
				"        «godementRestriction»(k), " +
				"        v)"},
			{Name: "inducedRetraction", Text: "λk:num. " +
				"λv:(A → " +
				"        set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))) → " +
				"        set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). " +
				"λW:A. " +
				"    indexed_module_map(godement_lifts(X, P, W), " +
				"        λξ:prod(I, Z). " +
				"            site_stalk(C, P(fst(ξ)), a(fst(ξ)), «godementTerm»(k), «godementRestriction»(k)), " +
				"        λξ:prod(I, Z). " +
				"            site_stalk_map(C, " +
				"                P(fst(ξ)), " +
				"                a(fst(ξ)), " +
				"                λW:A. «godementTerm»(k)(W).carrier, " +
				"                «godementRestriction»(k), " +
				"                v))"},
			{Name: "usesLowerRetraction", Text: "λk:num. " +
				"λv:(A → " +
				"        set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))) → " +
				"        set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). " +
				"λw:(A → " +
				"        set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))) → " +
				"        set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). " +
				"∀U:A. " +
				"∀x:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). " +
				"    U ∈ C.objects ∧ x ∈ «godementTerm»(k + 1 + 1, U).carrier ⇒ " +
				"    «nextRead»(k, U, w(U, x)) = «inducedRetraction»(k, v, U, «nextRead»(k + 1, U, x))"},
			{Name: "initialCofaceSplits", Text: "λk:num. " +
				"λv:(A → " +
				"        set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))) → " +
				"        set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). " +
				"λw:(A → " +
				"        set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))) → " +
				"        set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). " +
				"∀j:num. " +
				"∀U:A. " +
				"∀x:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). " +
				"    j ≤ k + 1 ∧ U ∈ C.objects ∧ x ∈ «godementTerm»(k + 1, U).carrier ⇒ " +
				"    w(U, «classCoface»(k + 1, j, U, x)) = «classCoface»(k, j, U, v(U, x))"},
			{Name: "lastCofaceSplits", Text: "λk:num. " +
				"λw:(A → " +
				"        set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))) → " +
				"        set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). " +
				"∀U:A. " +
				"∀x:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). " +
				"    U ∈ C.objects ∧ x ∈ «godementTerm»(k + 1, U).carrier ⇒ " +
				"    w(U, «classCoface»(k + 1, k + 1 + 1, U, x)) = x"},
			{Name: "contractionPair", Text: "λk:num. " +
				"λv:(A → " +
				"        set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))) → " +
				"        set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). " +
				"λw:(A → " +
				"        set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))) → " +
				"        set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). " +
				"    «termMap»(k, v) ∧ " +
				"    «termMap»(k + 1, w) ∧ " +
				"    «usesLowerRetraction»(k, v, w) ∧ " +
				"    «initialCofaceSplits»(k, v, w) ∧ " +
				"    «lastCofaceSplits»(k, w)"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		J *Arrow2[A, Set[M], Bool],
		X *Expr[Set[I]],
		P *Expr[Fun3[I, A, Z, Bool]],
		a *Expr[Fun3[I, M, Z, Z]],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		p *Arrow2[A, treeClass, D],
		coverage, points, presheaf, retraction, splitsAugmentation Fact,
	) {
		laws := b.Conjuncts(
			b.Simplified(GroupPremises(
				coverage, points, presheaf, At(godementCofaceComparisonLaws, R, C, J, X, P, a, F, res))),
			"the terms are presheaves of modules",
			"each term reads as the germ families of the one below",
			"the cofaces are maps of presheaves",
			"the first coface reads as the germs of a section",
			"the later cofaces read as the germ maps of the cofaces below",
			"the degree-zero term reads as the germ families of the coefficients",
			"and that reading is a map of presheaves",
			"the augmentation is a map of presheaves",
			"the augmentation reads as the germs of a section",
			"the second coface of degree zero reads as the germ map of the augmentation")
		terms, comparisons, cofaces, firstCofaces, laterCofaces, augmentation, zeroSecondCoface :=
			laws[0], laws[1], laws[2], laws[3], laws[4], laws[7], laws[9]
		n := b.FixAs[Nat]("n")
		b.Induct(n)
		b.Base(
			"the retraction of the augmentation starts the contraction, and its germ map continues it",
			func(c *Argument) {
				zero, one, two := c.TermAs[Nat]("0"), c.TermAs[Nat]("0 + 1"), c.TermAs[Nat]("0 + 1 + 1")
				v, first := c.ObtainAs[Fun2[A, treeClass, treeClass]](
					"the first contraction comes from the augmentation retraction",
					"∃v:(A → "+
						"        set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))) → "+
						"        set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). "+
						"    «firstRetraction»(v) ∧ «firstSplitLaws»(v)",
					By(
						coverage,
						points,
						presheaf,
						retraction,
						splitsAugmentation,
						At(godementContractionAtZero, R, C, J, X, P, a, F, res, p)))
				w, second := c.ObtainAs[Fun2[A, treeClass, treeClass]](
					"lift v to degree one by taking germs",
					"∃w:(A → "+
						"        set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))) → "+
						"        set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). "+
						"    «termMap»(0 + 1, w) ∧ «usesLowerRetraction»(0, v, w)",
					By(
						coverage,
						points,
						first,
						terms.At(zero),
						terms.At(one),
						terms.At(two),
						comparisons.At(zero),
						comparisons.At(one),
						godement_germ_families.GodementFamiliesLiftMap.At(
							R,
							C,
							J,
							X,
							P,
							a,
							c.TermAs[Fun[A, ModuleOps[B, treeClass]]]("«godementTerm»(0 + 1)"),
							c.TermAs[Fun2[M, treeClass, treeClass]]("«godementRestriction»(0 + 1)"),
							c.TermAs[Fun[A, ModuleOps[B, treeClass]]]("«godementTerm»(0)"),
							c.TermAs[Fun2[M, treeClass, treeClass]]("«godementRestriction»(0)"),
							v,
							c.TermAs[Fun[A, ModuleOps[B, treeClass]]]("«godementTerm»(0 + 1 + 1)"),
							c.TermAs[Fun2[M, treeClass, treeClass]]("«godementRestriction»(0 + 1 + 1)"),
							c.TermAs[Fun[A, ModuleOps[B, treeClass]]]("«godementTerm»(0 + 1)"),
							c.TermAs[Fun2[M, treeClass, treeClass]]("«godementRestriction»(0 + 1)"),
							c.TermAs[Fun2[A, treeClass, subtreeFamily]]("«nextRead»(0 + 1)"),
							c.TermAs[Fun2[A, treeClass, subtreeFamily]]("«nextRead»(0)"))))
				zeroRange := c.Have(
					"the only lower index is zero, which is the augmentation",
					Statement{
						Binders: "∀j:num.",
						Hypotheses: []string{
							"j ≤ 0",
						},
						Conclusion: "site_sheaf_map(R, C, F, res, «godementTerm»(0), «godementRestriction»(0), «baseUnit»)",
					},
					By(augmentation))
				zeroShift := c.Have(
					"at the only lower index the second coface reads the induced augmentation",
					Statement{
						Binders: "∀j:num. ∀U:A. ∀x:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))).",
						Hypotheses: []string{
							"j ≤ 0",
							"U ∈ C.objects",
							"x ∈ «godementTerm»(0, U).carrier",
						},
						Conclusion: "«nextRead»(0, U, «classCoface»(0, j + 1, U, x)) = «baseShift»(U, «baseRead»(U, x))",
					},
					Derive(func(d *Argument) {
						d.FixAs[Nat]("j")
						U, x := d.FixAs[A]("U"), d.FixAs[treeClass]("x")
						in := d.Assume()
						index := d.Have(
							"the shifted index is one",
							"j + 1 = 1",
							ByArith(in))
						d.Show(
							"the second coface of degree zero",
							Simp(Fwd(index)),
							By(in, zeroSecondCoface.At(U, x)))
					}))
				data := c.Conjuncts(
					first,
					"v is a map of presheaves",
					"v reads on germs as the retraction",
					"v takes the first coface to the augmentation of the retraction",
					"v splits the second coface")
				zeroCommute := c.Have(
					"commutation with the lower coface follows from the retraction law in degree zero",
					Statement{
						Binders: "∀j:num. ∀U:A. ∀x:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))).",
						Hypotheses: []string{
							"j ≤ 0",
							"U ∈ C.objects",
							"x ∈ «godementTerm»(0, U).carrier",
						},
						Conclusion: "v(U, «classCoface»(0, j, U, x)) = «baseUnit»(U, p(U, x))",
					},
					Derive(func(d *Argument) {
						d.FixAs[Nat]("j")
						U, x := d.FixAs[A]("U"), d.FixAs[treeClass]("x")
						in := d.Assume()
						index := d.Have(
							"the lower coface has index zero",
							"j = 0",
							ByArith(in))
						d.Show(
							"the first coface identity of v",
							Simp(Fwd(index)),
							By(in, data[2].At(U, x)))
					}))
				last := c.Have(
					"the final coface in degree zero splits",
					Statement{
						Binders: "∀U:A. ∀x:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))).",
						Hypotheses: []string{
							"U ∈ C.objects",
							"x ∈ «godementTerm»(0, U).carrier",
						},
						Conclusion: "v(U, «classCoface»(0, 0 + 1, U, x)) = x",
					},
					Simp(Fwd(nat_arith.AddLeftZeroClause)),
					By(first))
				injective := c.Have(
					"the comparison of degree one reflects equality on sections",
					"∀U:A. U ∈ C.objects ⇒ injective_on(«godementTerm»(0 + 1, U).carrier, «nextRead»(0, U))",
					Derive(func(d *Argument) {
						d.FixAs[A]("U")
						d.Show(
							"the comparison is a module isomorphism",
							By(
								d.Assume(),
								comparisons.At(zero),
								module_homomorphism.ModuleIsomorphismDef.At(
									R,
									d.TermAs[ModuleOps[B, treeClass]]("«godementTerm»(0 + 1, U)"),
									d.TermAs[ModuleOps[B, subtreeFamily]]("«termFamilies»(0, U)"),
									d.TermAs[Fun[treeClass, subtreeFamily]]("«nextRead»(0, U)"))))
					}))
				splits := c.Have(
					"w commutes with the cofaces of degree one below the last and splits the last",
					"«initialCofaceSplits»(0, v, w) ∧ «lastCofaceSplits»(0, w)",
					By(
						points,
						first,
						second,
						terms.At(zero),
						terms.At(one),
						terms.At(two),
						comparisons.At(zero),
						injective,
						cofaces.At(zero),
						cofaces.At(one),
						firstCofaces.At(zero),
						firstCofaces.At(one),
						laterCofaces.At(zero),
						presheaf,
						retraction,
						zeroRange,
						zeroShift,
						zeroCommute,
						last,
						godementContractionCofaces.At(
							R,
							C,
							J,
							X,
							P,
							a,
							F,
							res,
							c.TermAs[Fun[A, ModuleOps[B, treeClass]]]("«godementTerm»(0)"),
							c.TermAs[Fun2[M, treeClass, treeClass]]("«godementRestriction»(0)"),
							c.TermAs[Fun[A, ModuleOps[B, treeClass]]]("«godementTerm»(0 + 1)"),
							c.TermAs[Fun2[M, treeClass, treeClass]]("«godementRestriction»(0 + 1)"),
							c.TermAs[Fun[A, ModuleOps[B, treeClass]]]("«godementTerm»(0 + 1 + 1)"),
							c.TermAs[Fun2[M, treeClass, treeClass]]("«godementRestriction»(0 + 1 + 1)"),
							c.TermAs[Fun2[A, treeClass, germFamily]]("«baseRead»"),
							c.TermAs[Fun2[A, treeClass, subtreeFamily]]("«nextRead»(0)"),
							c.TermAs[Fun2[A, treeClass, subtreeFamily]]("«nextRead»(0 + 1)"),
							p,
							v,
							w,
							c.TermAs[Fun3[Nat, A, D, treeClass]]("λj:num. «baseUnit»"),
							c.TermAs[Fun3[Nat, A, treeClass, treeClass]]("«classCoface»(0)"),
							c.TermAs[Fun3[Nat, A, treeClass, treeClass]]("«classCoface»(0 + 1)"),
							zero)))
				c.Take(v)
				c.Take(w)
				c.Show(
					"the contraction pair of degree zero",
					By(first, second, splits))
			})
		b.Step(
			"the germ map of the upper contraction continues the pair one degree up",
			func(c *Argument, ih Fact) {
				lower, upper, previous := c.Unpack2As[Fun2[A, treeClass, treeClass], Fun2[A, treeClass, treeClass]](
					ih, "v", "w")
				down, one, two, three :=
					c.TermAs[Nat]("n"),
					c.TermAs[Nat]("n + 1"),
					c.TermAs[Nat]("n + 1 + 1"),
					c.TermAs[Nat]("n + 1 + 1 + 1")
				next, lifted := c.ObtainAs[Fun2[A, treeClass, treeClass]](
					"lift w one degree up by taking germs",
					"∃next:(A → "+
						"        set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))) → "+
						"        set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). "+
						"    «termMap»(n + 1 + 1, next) ∧ «usesLowerRetraction»(n + 1, w, next)",
					By(
						coverage,
						points,
						previous,
						terms.At(one),
						terms.At(two),
						terms.At(three),
						comparisons.At(one),
						comparisons.At(two),
						godement_germ_families.GodementFamiliesLiftMap.At(
							R,
							C,
							J,
							X,
							P,
							a,
							c.TermAs[Fun[A, ModuleOps[B, treeClass]]]("«godementTerm»(n + 1 + 1)"),
							c.TermAs[Fun2[M, treeClass, treeClass]]("«godementRestriction»(n + 1 + 1)"),
							c.TermAs[Fun[A, ModuleOps[B, treeClass]]]("«godementTerm»(n + 1)"),
							c.TermAs[Fun2[M, treeClass, treeClass]]("«godementRestriction»(n + 1)"),
							upper,
							c.TermAs[Fun[A, ModuleOps[B, treeClass]]]("«godementTerm»(n + 1 + 1 + 1)"),
							c.TermAs[Fun2[M, treeClass, treeClass]]("«godementRestriction»(n + 1 + 1 + 1)"),
							c.TermAs[Fun[A, ModuleOps[B, treeClass]]]("«godementTerm»(n + 1 + 1)"),
							c.TermAs[Fun2[M, treeClass, treeClass]]("«godementRestriction»(n + 1 + 1)"),
							c.TermAs[Fun2[A, treeClass, subtreeFamily]]("«nextRead»(n + 1 + 1)"),
							c.TermAs[Fun2[A, treeClass, subtreeFamily]]("«nextRead»(n + 1)"))))
				injective := c.Have(
					"the comparison of degree n + 2 reflects equality on sections",
					"∀U:A. U ∈ C.objects ⇒ injective_on(«godementTerm»(n + 1 + 1, U).carrier, «nextRead»(n + 1, U))",
					Derive(func(d *Argument) {
						d.FixAs[A]("U")
						d.Show(
							"the comparison is a module isomorphism",
							By(
								d.Assume(),
								comparisons.At(one),
								module_homomorphism.ModuleIsomorphismDef.At(
									R,
									d.TermAs[ModuleOps[B, treeClass]]("«godementTerm»(n + 1 + 1, U)"),
									d.TermAs[ModuleOps[B, subtreeFamily]]("«termFamilies»(n + 1, U)"),
									d.TermAs[Fun[treeClass, subtreeFamily]]("«nextRead»(n + 1, U)"))))
					}))
				splits := c.Have(
					"next commutes with the cofaces of degree n + 2 below the last and splits the last",
					"«initialCofaceSplits»(n + 1, w, next) ∧ «lastCofaceSplits»(n + 1, next)",
					By(
						points,
						previous,
						lifted,
						terms.At(one),
						terms.At(two),
						terms.At(three),
						comparisons.At(one),
						injective,
						cofaces.At(one),
						cofaces.At(two),
						firstCofaces.At(one),
						firstCofaces.At(two),
						laterCofaces.At(one),
						terms.At(down),
						cofaces.At(down),
						laterCofaces.At(down),
						godementContractionCofaces.At(
							R,
							C,
							J,
							X,
							P,
							a,
							c.TermAs[Fun[A, ModuleOps[B, treeClass]]]("«godementTerm»(n)"),
							c.TermAs[Fun2[M, treeClass, treeClass]]("«godementRestriction»(n)"),
							c.TermAs[Fun[A, ModuleOps[B, treeClass]]]("«godementTerm»(n + 1)"),
							c.TermAs[Fun2[M, treeClass, treeClass]]("«godementRestriction»(n + 1)"),
							c.TermAs[Fun[A, ModuleOps[B, treeClass]]]("«godementTerm»(n + 1 + 1)"),
							c.TermAs[Fun2[M, treeClass, treeClass]]("«godementRestriction»(n + 1 + 1)"),
							c.TermAs[Fun[A, ModuleOps[B, treeClass]]]("«godementTerm»(n + 1 + 1 + 1)"),
							c.TermAs[Fun2[M, treeClass, treeClass]]("«godementRestriction»(n + 1 + 1 + 1)"),
							c.TermAs[Fun2[A, treeClass, subtreeFamily]]("«nextRead»(n)"),
							c.TermAs[Fun2[A, treeClass, subtreeFamily]]("«nextRead»(n + 1)"),
							c.TermAs[Fun2[A, treeClass, subtreeFamily]]("«nextRead»(n + 1 + 1)"),
							lower,
							upper,
							next,
							c.TermAs[Fun3[Nat, A, treeClass, treeClass]]("«classCoface»(n)"),
							c.TermAs[Fun3[Nat, A, treeClass, treeClass]]("«classCoface»(n + 1)"),
							c.TermAs[Fun3[Nat, A, treeClass, treeClass]]("«classCoface»(n + 1 + 1)"),
							one)))
				c.Do(Simp(Fwd(nat_arith.Add1)))
				c.Take(upper)
				c.Take(next)
				c.Show(
					"the contraction pair of degree n + 1",
					By(previous, lifted, splits))
			})
	}),
})}
