package godement_acyclic

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_germ_families"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/registry"
)

// godementContractionAtZero — a retraction p of the augmentation gives the
// degree-zero contraction: a map of presheaves on the degree-zero term that
// splits the initial coface.
var godementContractionAtZero = godementContractionAtZeroThm{family.Add(registry.ProofEntry{
	Name: "godementContractionAtZero",
	Key:  "prop_4eaebb44da75ea87",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀J:(A → set(set(M))). " +
			"∀X:set(I). " +
			"∀P:(I → A → set(Z)). " +
			"∀a:(I → M → Z → Z). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀p:(A → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))) → D).",
		Hypotheses: []string{
			"coverage(C, J)",
			"«sitePoints»",
			"module_site_presheaf(R, C, F, res)",
			"«retractionMap»",
			"«retractionLaw»",
		},
		Conclusion: "∃v:(A → " +
			"        set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))) → " +
			"        set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). " +
			"    «firstRetraction»(v) ∧ «firstSplitLaws»(v)",
		Abbrev: Abbrev{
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
			{Name: "termUnit", Text: "λk:num. " +
				"λV:A. " +
				"λlocalSection:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). " +
				"λξ:prod(I, Z). " +
				"    COND(ξ ∈ godement_lifts(X, P, V), " +
				"        site_germ(C, " +
				"            P(fst(ξ)), " +
				"            a(fst(ξ)), " +
				"            λW:A. «godementTerm»(k)(W).carrier, " +
				"            «godementRestriction»(k))(V, snd(ξ), localSection), " +
				"        site_stalk(C, P(fst(ξ)), a(fst(ξ)), «godementTerm»(k), «godementRestriction»(k)).zero)"},
			{Name: "baseFamilies", Text: "godement_sheaf(C, X, P, a, F, res)"},
			{Name: "baseFamilyRes", Text: "godement_sheaf_restriction(C, X, P, a, F, res)"},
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
			{Name: "baseUnitGerms", Text: "λV:A. λlocalSection:D. λξ:prod(I, Z). " +
				"    COND(ξ ∈ godement_lifts(X, P, V), " +
				"        site_germ(C, P(fst(ξ)), a(fst(ξ)), λW:A. F(W).carrier, res)(V, snd(ξ), localSection), " +
				"        site_stalk(C, P(fst(ξ)), a(fst(ξ)), F, res).zero)"},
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
		terms, comparisons, cofaces, firstCofaces := laws[0], laws[1], laws[2], laws[3]
		baseComparison, baseReading, augmentation, augmentationReads, secondCoface :=
			laws[5], laws[6], laws[7], laws[8], laws[9]
		zero, one := b.TermAs[Nat]("0"), b.TermAs[Nat]("0 + 1")
		Z, z :=
			b.TermAs[Fun[A, ModuleOps[B, treeClass]]]("«godementTerm»(0)"),
			b.TermAs[Fun2[M, treeClass, treeClass]]("«godementRestriction»(0)")
		O, o :=
			b.TermAs[Fun[A, ModuleOps[B, treeClass]]]("«godementTerm»(0 + 1)"),
			b.TermAs[Fun2[M, treeClass, treeClass]]("«godementRestriction»(0 + 1)")
		baseRead := b.TermAs[Fun2[A, treeClass, germFamily]]("«baseRead»")
		v, first := b.ObtainAs[Fun2[A, treeClass, treeClass]](
			"lift the augmentation retraction to the successor term",
			"∃v:(A → "+
				"        set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))) → "+
				"        set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). "+
				"    «firstRetraction»(v)",
			By(
				coverage,
				points,
				presheaf,
				retraction,
				terms.At(zero),
				terms.At(one),
				comparisons.At(zero),
				baseComparison,
				baseReading,
				godement_germ_families.GodementFamiliesLiftMap.At(
					R,
					C,
					J,
					X,
					P,
					a,
					Z,
					z,
					F,
					res,
					p,
					O,
					o,
					Z,
					z,
					b.TermAs[Fun2[A, treeClass, subtreeFamily]]("«nextRead»(0)"),
					baseRead)))
		vLaw := b.Conjuncts(
			first,
			"the contraction is a map of presheaves",
			"its value after the degree zero comparison")
		unit := b.TermAs[Fun2[A, D, treeClass]]("«baseUnit»")
		reflects := b.Have(
			"the degree-zero comparison reflects equality on sections",
			Statement{
				Binders: "∀U:A. ∀x y:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))).",
				Hypotheses: []string{
					"U ∈ C.objects",
					"x ∈ «godementTerm»(0, U).carrier",
					"y ∈ «godementTerm»(0, U).carrier",
					"«baseRead»(U, x) = «baseRead»(U, y)",
				},
				Conclusion: "x = y",
			},
			Derive(func(c *Argument) {
				U := c.FixAs[A]("U")
				c.FixAs[treeClass]("x")
				c.FixAs[treeClass]("y")
				in := c.Assume()
				injective := c.Have(
					"the comparison is a module isomorphism, so injective on sections",
					"injective_on(«godementTerm»(0, U).carrier, «baseRead»(U))",
					By(
						in,
						baseComparison.At(U),
						module_homomorphism.ModuleIsomorphismDef.At(
							R,
							c.TermAs[ModuleOps[B, treeClass]]("«godementTerm»(0, U)"),
							c.TermAs[ModuleOps[B, germFamily]]("«baseFamilies»(U)"),
							c.TermAs[Fun[treeClass, germFamily]]("«baseRead»(U)"))))
				c.Show(
					"injectivity at the two sections",
					By(
						in,
						injective,
						functions.InjectiveOnDef.At(
							c.TermAs[Set[treeClass]]("«godementTerm»(0, U).carrier"),
							c.TermAs[Fun[treeClass, germFamily]]("«baseRead»(U)"))))
			}))
		faces := b.Have(
			"the cofaces of degree zero carry sections to sections of degree one",
			Statement{
				Binders: "∀j:num. ∀U:A. ∀x:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))).",
				Hypotheses: []string{
					"j ≤ 0 + 1",
					"U ∈ C.objects",
					"x ∈ «godementTerm»(0, U).carrier",
				},
				Conclusion: "«classCoface»(0, j, U, x) ∈ «godementTerm»(0 + 1, U).carrier",
			},
			Derive(func(c *Argument) {
				j, U, x := c.FixAs[Nat]("j"), c.FixAs[A]("U"), c.FixAs[treeClass]("x")
				in := c.Assume()
				c.Show(
					"a map of presheaves carries sections to sections",
					By(
						in,
						cofaces.At(zero, j),
						site.SiteSheafMapSections.At(
							R, C, Z, z, O, o, c.TermAs[Fun2[A, treeClass, treeClass]]("«classCoface»(0, j)"), U, x)))
			}))
		b.Take(v)
		b.Show(
			"the first contraction is natural and satisfies the two degree zero coface identities",
			SplitConjAll(
				Case(
					"the first contraction is a natural map",
					By(vLaw[0])),
				Case(
					"it is induced from the augmentation retraction on germ families",
					By(vLaw[1])),
				Case(
					"the first coface commutes with the retraction through the augmentation",
					Derive(func(c *Argument) {
						U, x := c.FixAs[A]("U"), c.FixAs[treeClass]("x")
						in := c.Assume()
						face := c.TermAs[treeClass]("«classCoface»(0, 0, U, x)")
						faceIn := c.Have(
							"the first coface of x is a section of degree one",
							"«classCoface»(0, 0, U, x) ∈ «godementTerm»(0 + 1, U).carrier",
							By(in, faces.At(zero, U, x)))
						leftIn := c.Have(
							"v carries it to a section of degree zero",
							"v(U, «classCoface»(0, 0, U, x)) ∈ «godementTerm»(0, U).carrier",
							By(in, faceIn, vLaw[0], site.SiteSheafMapSections.At(R, C, O, o, Z, z, v, U, face)))
						reading := c.Have(
							"v of the first coface compares through the induced germ map",
							"«baseRead»(U, v(U, «classCoface»(0, 0, U, x))) = "+
								"«mapZeroThrough»(U, «nextRead»(0, U, «classCoface»(0, 0, U, x)))",
							By(in, faceIn, vLaw[1].At(U, face)))
						px := c.TermAs[D]("p(U, x)")
						inside := c.Have(
							"the retraction lands in the coefficient module",
							"p(U, x) ∈ F(U).carrier",
							By(in, retraction, site.SiteSheafMapSections.At(R, C, Z, z, F, res, p, U, x)))
						unitRead := c.Have(
							"the augmentation of the retraction gives its germ family",
							"«baseRead»(U, «baseUnit»(U, p(U, x))) = «baseUnitGerms»(U, p(U, x))",
							By(in, inside, augmentationReads.At(U, px)))
						rightIn := c.Have(
							"the augmentation of the retraction lies in degree zero",
							"«baseUnit»(U, p(U, x)) ∈ «godementTerm»(0, U).carrier",
							By(in, inside, augmentation, site.SiteSheafMapSections.At(R, C, F, res, Z, z, unit, U, px)))
						firstRead := c.Have(
							"the first coface reads the germ family of the input",
							"«nextRead»(0, U, «classCoface»(0, 0, U, x)) = «termUnit»(0, U, x)",
							By(in, firstCofaces.At(zero, U, x)))
						commute := c.Have(
							"the stalkwise retraction commutes with taking germs of a section",
							"«mapZeroThrough»(U, «termUnit»(0, U, x)) = «baseUnitGerms»(U, p(U, x))",
							By(
								in,
								points,
								presheaf,
								retraction,
								terms.At(zero),
								godement_germ_families.GodementFamiliesUnitSquare.At(
									R, C, J, X, P, a, Z, z, F, res, p, U, x)))
						equal := c.Have(
							"the two compared germ families agree",
							"«baseRead»(U, v(U, «classCoface»(0, 0, U, x))) = «baseRead»(U, «baseUnit»(U, p(U, x)))",
							Simp(Fwd(reading), Fwd(firstRead), Fwd(commute), Fwd(unitRead)),
							Basic())
						c.Show(
							"injectivity reflects equality of the sections",
							By(
								in,
								leftIn,
								rightIn,
								equal,
								reflects.At(
									U,
									c.TermAs[treeClass]("v(U, «classCoface»(0, 0, U, x))"),
									c.TermAs[treeClass]("«baseUnit»(U, p(U, x))"))))
					})),
				Case(
					"the second coface splits",
					Derive(func(c *Argument) {
						U, x := c.FixAs[A]("U"), c.FixAs[treeClass]("x")
						in := c.Assume()
						face := c.TermAs[treeClass]("«classCoface»(0, 1, U, x)")
						faceIn := c.Have(
							"the second coface of x is a section of degree one",
							"«classCoface»(0, 1, U, x) ∈ «godementTerm»(0 + 1, U).carrier",
							By(in, faces.At(c.TermAs[Nat]("1"), U, x)))
						leftIn := c.Have(
							"v carries it to a section of degree zero",
							"v(U, «classCoface»(0, 1, U, x)) ∈ «godementTerm»(0, U).carrier",
							By(in, faceIn, vLaw[0], site.SiteSheafMapSections.At(R, C, O, o, Z, z, v, U, face)))
						reading := c.Have(
							"v of the second coface compares through the induced germ map",
							"«baseRead»(U, v(U, «classCoface»(0, 1, U, x))) = "+
								"«mapZeroThrough»(U, «nextRead»(0, U, «classCoface»(0, 1, U, x)))",
							By(in, faceIn, vLaw[1].At(U, face)))
						secondRead := c.Have(
							"the second coface is induced by the augmentation",
							"«nextRead»(0, U, «classCoface»(0, 1, U, x)) = «baseShift»(U, «baseRead»(U, x))",
							By(in, secondCoface.At(U, x)))
						family := c.Have(
							"the input compares to a family of coefficient germs",
							"«baseRead»(U, x) ∈ «baseFamilies»(U).carrier",
							By(
								in,
								baseReading,
								site.SiteSheafMapSections.At(
									R,
									C,
									Z,
									z,
									c.TermAs[Fun[A, ModuleOps[B, germFamily]]]("«baseFamilies»"),
									c.TermAs[Fun2[M, germFamily, germFamily]]("«baseFamilyRes»"),
									baseRead, U, x)))
						identity := c.Have(
							"the identity on the coefficient presheaf is natural",
							"site_sheaf_map(R, C, F, res, F, res, λU:A. λx:D. x)",
							By(presheaf, At(site.SiteSheafMapIdentity, R, C, F, res)))
						id := c.TermAs[Fun2[A, D, D]]("λU:A. λx:D. x")
						read := c.TermAs[germFamily]("«baseRead»(U, x)")
						fixed := c.Have(
							"the identity induces the identity on germ families",
							"(λW:A. "+
								"    indexed_module_map(godement_lifts(X, P, W), "+
								"        λξ:prod(I, Z). site_stalk(C, P(fst(ξ)), a(fst(ξ)), F, res), "+
								"        λξ:prod(I, Z). "+
								"            site_stalk_map(C, P(fst(ξ)), a(fst(ξ)), λW:A. F(W).carrier, res, λU:A. λx:D. x)))( "+
								"    U, «baseRead»(U, x)) = "+
								"«baseRead»(U, x)",
							By(
								points,
								presheaf,
								family,
								At(godement_germ_families.GodementFamiliesIdentity, R, C, J, X, P, a, F, res, U, read)))
						commute := c.Have(
							"the split augmentation induces a split map on germs",
							"«mapZeroThrough»(U, «baseShift»(U, «baseRead»(U, x))) = «baseRead»(U, x)",
							By(
								points,
								presheaf,
								retraction,
								splitsAugmentation,
								terms.At(zero),
								augmentation,
								identity,
								family,
								fixed,
								godement_germ_families.GodementFamiliesSquare.At(
									R, C, J, X, P, a, F, res, Z, z, F, res, F, res, unit, p, id, id, U, read)))
						equal := c.Have(
							"the output compares to the original germ family",
							"«baseRead»(U, v(U, «classCoface»(0, 1, U, x))) = «baseRead»(U, x)",
							Simp(Fwd(reading), Fwd(secondRead), Fwd(commute)),
							Basic())
						c.Show(
							"the two sections consequently coincide",
							By(in, leftIn, equal, reflects.At(U, c.TermAs[treeClass]("v(U, «classCoface»(0, 1, U, x))"), x)))
					})),
			))
	}),
})}
