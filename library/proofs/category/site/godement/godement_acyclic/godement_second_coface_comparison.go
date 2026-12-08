package godement_acyclic

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/function_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/cartesian/carrier"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_complex"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_germ_families"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_terms"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_trees"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/category/site/site_points"
	"github.com/euc-ai/xugo/library/registry"
)

// godementSecondCofaceComparison — the second coface out of degree zero, read
// through the germ comparison of degree one, is the map of germ families
// induced by the augmentation, applied to the germs of the class.
var godementSecondCofaceComparison = godementSecondCofaceComparisonThm{family.Add(registry.ProofEntry{
	Name: "godementSecondCofaceComparison",
	Key:  "prop_a933ae6287ee9627",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀J:(A → set(set(M))). " +
			"∀X:set(I). " +
			"∀P:(I → A → set(Z)). " +
			"∀a:(I → M → Z → Z). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀U:A. " +
			"∀x:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))).",
		Hypotheses: []string{
			"coverage(C, J)",
			"«sitePoints»",
			"module_site_presheaf(R, C, F, res)",
			"U ∈ C.objects",
			"x ∈ «zeroModule»(U).carrier",
		},
		Conclusion: "«readOne»(U, «secondCofaceMap»(U, x)) = «throughUnit»(U, x)",
		Abbrev: Abbrev{
			{Name: "germFactors", Text: "λq:prod(I, Z). site_stalk(C, P(fst(q)), a(fst(q)), F, res)"},
			{Name: "germFamilies", Text: "godement_sheaf(C, X, P, a, F, res)"},
			{Name: "germRestriction", Text: "godement_sheaf_restriction(C, X, P, a, F, res)"},
			{Name: "leafGerm", Text: "λτ:(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). λq:prod(I, Z). " +
				"    site_germ(C, " +
				"        P(fst(q)), " +
				"        a(fst(q)), " +
				"        λW:A. F(W).carrier, " +
				"        res, " +
				"        fst(τ(«singlePath»(q))), " +
				"        fst(snd(τ(«singlePath»(q)))), " +
				"        snd(snd(τ(«singlePath»(q)))))"},
			{Name: "germs", Text: "λU:A. " +
				"λτ:(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). " +
				"λq:prod(I, Z). " +
				"    COND(q ∈ godement_lifts(X, P, U), «leafGerm»(τ, q), «germFactors»(q).zero)"},
			{Name: "readLeaves", Text: "λU:A. " +
				"λγ:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). " +
				"λq:prod(I, Z). " +
				"    COND(q ∈ godement_lifts(X, P, U), " +
				"        ⋃{«leafGerm»(τ, q):set(prod(A, prod(Z, D))) | " +
				"            τ:prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)) | " +
				"            τ ∈ γ}, " +
				"        «germFactors»(q).zero)"},
			{Name: "zeroModule", Text: "godement_module(R, C, X, P, a, F, res, 0)"},
			{Name: "zeroRes", Text: "godement_restriction(R, C, X, P, a, F, res, 0)"},
			{Name: "unitSection", Text: "godement_unit(R, C, X, P, a, F, res)"},
			{Name: "readOne", Text: "λV:A. " +
				"λγ:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). " +
				"λq:prod(I, Z). " +
				"    COND(q ∈ godement_lifts(X, P)(V), " +
				"        ⋃{ " +
				"            (λr:(prod(num, num → prod(I, Z)) → prod(A, prod(Z, set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))))). λq:prod(I, Z). site_germ(C, P(fst(q)), a(fst(q)), λW:A. godement_module(R, C, X, P, a, F, res, 0)(W).carrier, godement_restriction(R, C, X, P, a, F, res, 0), fst(r(«singlePath»(q))), fst(snd(r(«singlePath»(q)))), snd(snd(r(«singlePath»(q))))))((λt:(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). λc:prod(num, num → prod(I, Z)). (fst(t(c)), fst(snd(t(c))), godement_class(R, C, X, P, a, F, res, 0)(fst(t(c)), «subtree»(t, snd(c, 0)))))(t), q):set( " +
				"                prod(A, prod(Z, set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))))) | " +
				"            t:prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)) | " +
				"            t ∈ γ}, " +
				"        (λq:prod(I, Z). " +
				"            site_stalk(C, " +
				"                P(fst(q)), " +
				"                a(fst(q)), " +
				"                godement_module(R, C, X, P, a, F, res, 0), " +
				"                godement_restriction(R, C, X, P, a, F, res, 0)))(q).zero)"},
			{Name: "secondCofaceMap", Text: "λU:A. " +
				"λγ:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). " +
				"    ⋃{godement_class(R, C, X, P, a, F, res, 0 + 1, U, godement_coface(U, 1, t)):set( " +
				"            prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))) | " +
				"        t:prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)) | " +
				"        t ∈ γ}"},
			{Name: "zeroFactors", Text: "λq:prod(I, Z). " +
				"    site_stalk(C, P(fst(q)), a(fst(q)), «zeroModule», «zeroRes»)"},
			{Name: "stalkUnit", Text: "λq:prod(I, Z). " +
				"    site_stalk_map(C, " +
				"        P(fst(q)), " +
				"        a(fst(q)), " +
				"        λW:A. «zeroModule»(W).carrier, " +
				"        «zeroRes», " +
				"        «unitSection»)"},
			{Name: "zeroFamilies", Text: "godement_sheaf(C, X, P, a, «zeroModule», «zeroRes»)"},
			{Name: "zeroFamilyRes", Text: "godement_sheaf_restriction(C, X, P, a, «zeroModule», «zeroRes»)"},
			{Name: "unitFamilyMap", Text: "λU:A. " +
				"    indexed_module_map(godement_lifts(X, P, U), «zeroFactors», «stalkUnit»)"},
			{Name: "throughUnit", Text: "λU:A. λγ:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). " +
				"    «unitFamilyMap»(U, «readLeaves»(U, γ))"},
			{Name: "treeAtFirst", Text: "λU:A. " +
				"λτ:(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). " +
				"λq:prod(I, Z). " +
				"    COND(q ∈ godement_lifts(X, P, U), " +
				"        site_germ(C, " +
				"            P(fst(q)), " +
				"            a(fst(q)), " +
				"            λW:A. «zeroModule»(W).carrier, " +
				"            «zeroRes», " +
				"            fst(τ(«singlePath»(q))), " +
				"            fst(snd(τ(«singlePath»(q)))), " +
				"            godement_class(R, " +
				"                C, " +
				"                X, " +
				"                P, " +
				"                a, " +
				"                F, " +
				"                res, " +
				"                0, " +
				"                fst(τ(«singlePath»(q))), " +
				"                λc:prod(num, num → prod(I, Z)). τ(«prependLift»(q, c)))), " +
				"        «zeroFactors»(q).zero)"},
			{Name: "flatRoot", Text: "λk:num. " +
				"λt:(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). " +
				"λc:prod(num, num → prod(I, Z)). " +
				"    (fst(t(c)), " +
				"        fst(snd(t(c))), " +
				"        godement_class(R, " +
				"            C, " +
				"            X, " +
				"            P, " +
				"            a, " +
				"            F, " +
				"            res, " +
				"            k, " +
				"            fst(t(c)), " +
				"            λd:prod(num, num → prod(I, Z)). t(«prependLift»(snd(c, 0), d))))"},
			{Name: "flatGerms", Text: "λk:num. " +
				"λU:A. " +
				"λt:(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). " +
				"λq:prod(I, Z). " +
				"    COND(q ∈ godement_lifts(X, P, U), " +
				"        site_germ(C, " +
				"            P(fst(q)), " +
				"            a(fst(q)), " +
				"            λW:A. godement_module(R, C, X, P, a, F, res, k, W).carrier, " +
				"            godement_restriction(R, C, X, P, a, F, res, k), " +
				"            fst(«flatRoot»(k, t, «singlePath»(q))), " +
				"            fst(snd(«flatRoot»(k, t, «singlePath»(q)))), " +
				"            snd(snd(«flatRoot»(k, t, «singlePath»(q))))), " +
				"        site_stalk(C, " +
				"            P(fst(q)), " +
				"            a(fst(q)), " +
				"            godement_module(R, C, X, P, a, F, res, k), " +
				"            godement_restriction(R, C, X, P, a, F, res, k)).zero)"},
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
		U *Expr[A],
		x *Expr[treeClass],
		given Fact,
	) {
		h := b.Conjuncts(
			given,
			"the coverage",
			"each index is a point",
			"the source presheaf",
			"the object",
			"the class")
		cat := b.Have(
			"the site has an underlying category",
			"category(C)",
			By(h[0], site.CoverageDef.At(C, J)))
		T, t :=
			b.TermAs[Fun[A, ModuleOps[B, treeClass]]]("«zeroModule»"),
			b.TermAs[Fun2[M, treeClass, treeClass]]("«zeroRes»")
		L, r :=
			b.TermAs[Fun[A, ModuleOps[B, germFamily]]]("«germFamilies»"),
			b.TermAs[Fun2[M, germFamily, germFamily]]("«germRestriction»")
		L1, r1 :=
			b.TermAs[Fun[A, ModuleOps[B, subtreeFamily]]]("«zeroFamilies»"),
			b.TermAs[Fun2[M, subtreeFamily, subtreeFamily]]("«zeroFamilyRes»")
		unit := b.TermAs[Fun2[A, D, treeClass]]("«unitSection»")
		zero, one := b.TermAs[Nat]("0"), b.TermAs[Nat]("1")
		zeroSheaf := b.Have(
			"the degree-zero term is a sheaf",
			"module_site_sheaf(R,C,J,«zeroModule»,«zeroRes»)",
			By(h[0], h[1], h[2], At(godement_terms.GodementZeroSheaf, R, C, J, X, P, a, F, res)))
		zeroPresheaf := b.Have(
			"it is a presheaf of modules",
			"module_site_presheaf(R,C,«zeroModule»,«zeroRes»)",
			By(zeroSheaf, site.ModuleSiteSheafDef.At(R, C, J, T, t)))
		maps := b.Have(
			"the unit and the degree-zero comparison are maps of presheaves",
			"site_sheaf_map(R,C,«zeroModule»,«zeroRes»,«germFamilies»,«germRestriction»,«readLeaves») ∧ "+
				"site_sheaf_map(R,C,F,res,«zeroModule»,«zeroRes»,«unitSection»)",
			By(h[0], h[1], h[2], At(godement_terms.GodementZeroNaturalMaps, R, C, J, X, P, a, F, res)))
		unitMap := b.Conjuncts(
			maps,
			"the degree-zero comparison",
			"the augmentation")[1]
		unitLaws := b.Conjuncts(
			b.Unfolded(unitMap, site.SiteSheafMapDef),
			"the augmentation components are linear",
			"the augmentation commutes with restriction")
		unitIn := b.Have(
			"the augmentation carries original sections to degree-zero sections",
			"∀W:A. ∀u:D. W∈C.objects ∧ u∈F(W).carrier ⇒ «unitSection»(W,u)∈«zeroModule»(W).carrier",
			Derive(func(c *Argument) {
				W, u := c.FixAs[A]("W"), c.FixAs[D]("u")
				in := c.Assume()
				linear := c.Have(
					"the augmentation is linear over the object",
					"module_homomorphism(R,F(W),«zeroModule»(W),«unitSection»(W))",
					By(in, unitLaws[0].At(W)))
				c.Show(
					"the section maps into the degree-zero carrier",
					By(in, module_homomorphism.HomIn.Read(linear).AsFact().At(u)))
			}))
		familiesMap := b.Have(
			"the augmentation induces a map on germ family sheaves",
			"site_sheaf_map( "+
				"    R,C,«germFamilies»,«germRestriction»,«zeroFamilies»,«zeroFamilyRes»,«unitFamilyMap»)",
			By(
				h[0],
				h[1],
				h[2],
				zeroPresheaf,
				unitMap,
				godement_germ_families.GodementFamiliesMap.At(R, C, J, X, P, a, F, res, T, t, unit)))
		composite := b.Have(
			"taking germs and applying the augmentation there is natural and linear",
			"site_sheaf_map(R,C,«zeroModule»,«zeroRes»,«zeroFamilies»,«zeroFamilyRes»,«throughUnit»)",
			By(
				cat,
				maps,
				familiesMap,
				site.SiteSheafMapCompose.At(
					R,
					C,
					T,
					t,
					L,
					r,
					L1,
					r1,
					b.TermAs[Fun2[A, treeClass, germFamily]]("«readLeaves»"),
					b.TermAs[Fun2[A, germFamily, subtreeFamily]]("«unitFamilyMap»"))))
		points := h[1]
		bound := b.Have(
			"the second coface index is admissible in degree zero",
			"1≤0+1",
			ByArith())
		formula := b.Have(
			"the second coface is represented through the augmentation on the fibres",
			Statement{
				Binders: "∀V:A. ∀τ:(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))).",
				Hypotheses: []string{
					"V ∈ C.objects",
					"τ ∈ godement_trees(C, X, P, F, 0, V)",
				},
				Conclusion: "«treeAtFirst»(V, godement_coface(V, 1, τ)) = " +
					"«throughUnit»(V, godement_class(R, C, X, P, a, F, res, 0, V, τ))",
			},
			Derive(func(c *Argument) {
				V, tau := c.FixAs[A]("V"), c.FixAs[germTree]("τ")
				in := c.Assume()
				read := c.Have(
					"the represented degree-zero class is compared to its family of leaf germs",
					"«readLeaves»(V,godement_class(R,C,X,P,a,F,res,0,V,τ))=«germs»(V,τ)",
					By(
						h[0],
						h[1],
						h[2],
						in,
						godement_terms.GodementZeroClassValues.At(R, C, J, X, P, a, F, res, V, tau)))
				valid := c.Have(
					"the second coface tree is valid in the next degree",
					"godement_coface(V,1,τ)∈godement_trees(C,X,P,F,0+1,V)",
					By(in, bound, godement_trees.GodementCofaceTrees.At(C, X, P, F, V, zero, one, tau)))
				c.Show(
					"compare the two germ families coordinate by coordinate",
					Simp(Fwd(read)),
					Funext(),
					Derive(func(d *Argument) {
						q := d.FixAs[pointLift]("q")
						d.Cases(d.Term("q∈godement_lifts(X, P, V)"))
						d.When(
							"at an active lift the subtree is the unit of the original leaf",
							func(e *Argument, active Fact) {
								idx := e.Have(
									"the lift names a point in the family",
									"fst(q)∈X",
									BySets(active, godement_trees.GodementLiftsDef.At(X, P, V)))
								point := e.Have(
									"the lift has its site point",
									"site_point(C,J,P(fst(q)),a(fst(q)))",
									By(idx, points.At(e.TermAs[I]("fst(q)"))))
								W := e.TermAs[A]("fst(τ(«singlePath»(q)))")
								x := e.TermAs[Z]("fst(snd(τ(«singlePath»(q))))")
								v := e.TermAs[D]("snd(snd(τ(«singlePath»(q))))")
								leaf := e.Have(
									"the leaf is a valid representative of its germ",
									"fst(τ(«singlePath»(q)))∈C.objects ∧ "+
										"fst(snd(τ(«singlePath»(q))))∈P(fst(q),fst(τ(«singlePath»(q)))) ∧ "+
										"snd(snd(τ(«singlePath»(q))))∈F(fst(τ(«singlePath»(q)))).carrier",
									By(in, active, godement_trees.GodementDegreeZeroTrees.At(C, X, P, F, V, tau)))
								root := e.Have(
									"the second coface keeps the first pointed neighbourhood",
									"godement_coface(V,1,τ,«singlePath»(q))=τ(«singlePath»(q))",
									By(At(godement_complex.GodementSecondZeroCofaceLeaves, V, tau, q, q)))
								tail := e.Have(
									"the tail class is the augmentation of the leaf section",
									"godement_class(R,C,X,P,a,F,res,0,fst(τ(«singlePath»(q))),λc:prod(num,num→prod(I,Z)). godement_coface(V,1,τ,«prependLift»(q,c)))=«unitSection»( "+
										"    fst(τ(«singlePath»(q))),snd(snd(τ(«singlePath»(q)))))",
									By(
										h[0],
										h[1],
										h[2],
										in,
										valid,
										active,
										At(godement_complex.GodementSecondCofaceUnit, R, C, J, X, P, a, F, res, V, tau, q)))
								mapGerm := site_points.SiteStalkMapGerm.At(
									C,
									e.TermAs[Fun[A, Set[Z]]]("P(fst(q))"),
									e.TermAs[Fun2[M, Z, Z]]("a(fst(q))"),
									e.TermAs[Fun[A, Set[D]]]("λW:A. F(W).carrier"),
									res,
									e.TermAs[Fun[A, Set[treeClass]]]("λW:A. «zeroModule»(W).carrier"),
									t,
									unit,
									W,
									x,
									v)
								e.Show(
									"take the germ of the unit section at the same pointed neighbourhood",
									Simp(Fwd(function_module.IndexedModuleMapDef), Fwd(active), Fwd(root), Fwd(tail)),
									By(
										site_points.SitePointFiltering.Read(point),
										site.ModulePresheafSets.Read(zeroPresheaf),
										unitIn,
										unitLaws[1],
										leaf,
										mapGerm))
							})
						d.Otherwise(
							"outside the active lifts both values are zero",
							func(e *Argument, off Fact) {
								e.Show(
									"the target families use the same normalization",
									Simp(Fwd(function_module.IndexedModuleMapDef), Fwd(off)),
									Basic())
							})
					}))
			}))
		germs := godement_complex.GodementCofaceViaGerms.At(
			R, C, J, X, P, a, F, res, zero, one, b.TermAs[Fun2[A, treeClass, subtreeFamily]]("«throughUnit»"))
		flat := b.Have(
			"the same formula expressed through the flattened tree",
			Statement{
				Binders: "∀V:A. ∀τ:(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))).",
				Hypotheses: []string{
					"V ∈ C.objects",
					"τ ∈ godement_trees(C, X, P, F, 0, V)",
				},
				Conclusion: "«flatGerms»(0, V, godement_coface(V, 1, τ)) = " +
					"«throughUnit»(V, godement_class(R, C, X, P, a, F, res, 0, V, τ))",
			},
			Simp(Fwd(pairs.Fst), Fwd(pairs.Snd), Fwd(carrier.SingleEntry)),
			By(formula))
		all := b.Simplified(GroupPremises(h[0], h[1], h[2], bound, composite, flat, germs))
		laws := b.Conjuncts(
			all,
			"the second coface is a map of module presheaves",
			"its value is the class of the chosen coface",
			"its germ comparison")
		induced := b.Have(
			"the second coface is induced by the augmentation on the germ families at every class",
			Statement{
				Binders: "∀V:A. ∀y:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))).",
				Hypotheses: []string{
					"V ∈ C.objects",
					"y ∈ «zeroModule»(V).carrier",
				},
				Conclusion: "«readOne»(V, «secondCofaceMap»(V, y)) = «throughUnit»(V, y)",
			},
			By(laws[2]))
		b.Show(
			"read the comparison at the given class",
			By(h[3], h[4], induced.At(U, x)))
	}),
})}
