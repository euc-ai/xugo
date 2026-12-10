package godement_acyclic

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_complex"
	"github.com/euc-ai/xugo/library/proofs/category/site/sheaf_cohomology"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// godementSplitAugmentationAcyclic — a presheaf of modules whose Godement
// augmentation has a retraction is sheaf-acyclic: in each degree n the
// retraction gives a contraction pair (v, w), and over every object w is an
// extra codegeneracy of the complex of sections, splitting its last coface
// and commuting with the others, so a cycle x of degree n + 1 is the
// differential of (−1)^(n+1)·v(x) (cochain_complex.LastCodegeneracyPrimitive).
var godementSplitAugmentationAcyclic = godementSplitAugmentationAcyclicThm{family.Add(registry.ProofEntry{
	Name: "godementSplitAugmentationAcyclic",
	Key:  "prop_4ee559cb6c956247",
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
		Conclusion: "sheaf_acyclic(R, C, X, P, a, F, res)",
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
			{Name: "baseUnit", Text: "godement_unit(R, C, X, P, a, F, res)"},
			{Name: "retractionMap", Text: "site_sheaf_map(R, " +
				"    C, " +
				"    «godementTerm»(0), " +
				"    «godementRestriction»(0), " +
				"    F, " +
				"    res, " +
				"    p)"},
			{Name: "retractionLaw", Text: "∀U:A. ∀z:D. " +
				"    U ∈ C.objects ∧ z ∈ F(U).carrier ⇒ p(U, «baseUnit»(U, z)) = z"},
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
			{Name: "complex", Text: "godement_complex(R, C, X, P, a, F, res)"},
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
		b.Show(
			"every positive-degree cocycle lies in the image of the preceding differential",
			Simp(Fwd(sheaf_cohomology.SheafAcyclicDef)),
			Derive(func(c *Argument) {
				U, m := c.FixAs[A]("U"), c.FixAs[Nat]("m")
				in := c.Assume()
				nonzero := c.Have(
					"the degree is positive",
					"m ≠ 0",
					ByArith(in))
				n, degree := c.ObtainAs[Nat](
					"write the positive degree as a successor",
					"∃n:num. m = n + 1",
					By(nonzero, nat_arith.NonzeroIsSucc.At(m)))
				_, _, contraction := c.Obtain2As[Fun2[A, treeClass, treeClass], Fun2[A, treeClass, treeClass]](
					"take the two contraction maps for this degree",
					"∃v w:(A → "+
						"        set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))) → "+
						"        set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). "+
						"    «contractionPair»(n, v, w)",
					By(
						coverage,
						points,
						presheaf,
						retraction,
						splitsAugmentation,
						At(godementContractionTower, R, C, J, X, P, a, F, res, p, n)))
				pair := c.Conjuncts(
					contraction,
					"v is a map of presheaves from degree n + 1 to degree n",
					"w is a map of presheaves from degree n + 2 to degree n + 1",
					"w reads on germs as v",
					"w commutes with the cofaces of degree n + 1 below the last",
					"w splits the last coface of degree n + 1")
				vMap, wMap, commutes, splitsLast := pair[0], pair[1], pair[3], pair[4]
				complex := c.Have(
					"sections over U form a cochain complex",
					"cochain_complex(R, «complex»(U))",
					By(
						coverage,
						points,
						presheaf,
						in,
						At(godement_complex.GodementComplexes, R, C, J, X, P, a, F, res, U)))
				differentials := At(godement_complex.GodementDifferentialValues, R, C, J, X, P, a, F, res)
				lower := c.Have(
					"over U the contraction v is linear",
					"module_homomorphism(R, «godementTerm»(n + 1, U), «godementTerm»(n, U), v(U))",
					By(in, site.SheafMapLinear.Read(vMap).AsFact().At(U)))
				faces := c.Have(
					"over U the cofaces out of degree n + 1 carry sections to sections",
					Statement{
						Binders: "∀i:num. ∀y:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))).",
						Hypotheses: []string{
							"i ≤ n + 1 + 1",
							"y ∈ «godementTerm»(n + 1, U).carrier",
						},
						Conclusion: "«classCoface»(n + 1, i, U, y) ∈ «godementTerm»(n + 1 + 1, U).carrier",
					},
					Derive(func(d *Argument) {
						i, y := d.FixAs[Nat]("i"), d.FixAs[treeClass]("y")
						bound := d.Assume()
						natural := d.Have(
							"the coface is a map of presheaves of modules",
							"site_sheaf_map(R, "+
								"    C, "+
								"    «godementTerm»(n + 1), "+
								"    «godementRestriction»(n + 1), "+
								"    «godementTerm»(n + 1 + 1), "+
								"    «godementRestriction»(n + 1 + 1), "+
								"    «classCoface»(n + 1, i))",
							By(
								coverage,
								points,
								presheaf,
								bound,
								At(godement_complex.GodementCofaces, R, C, J, X, P, a, F, res, d.TermAs[Nat]("n + 1"), i)))
						component := d.Have(
							"its component over U is linear",
							"module_homomorphism(R, "+
								"    «godementTerm»(n + 1, U), "+
								"    «godementTerm»(n + 1 + 1, U), "+
								"    «classCoface»(n + 1, i, U))",
							By(in, site.SheafMapLinear.Read(natural).AsFact().At(U)))
						d.Show(
							"a linear map carries sections to sections",
							By(bound, module_homomorphism.HomIn.Read(component).AsFact().At(y)))
					}))
				sums := c.Have(
					"over U each differential is the alternating sum of the cofaces",
					Statement{
						Binders: "∀k:num. ∀y:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))).",
						Hypotheses: []string{
							"y ∈ «godementTerm»(k, U).carrier",
						},
						Conclusion: "«godementDifferential»(k, U, y) = " +
							"module_sum(«godementTerm»(k + 1, U).add, " +
							"    «godementTerm»(k + 1, U).zero, " +
							"    0 .. k + 1, " +
							"    λi:num. " +
							"        «godementTerm»(k + 1, U).smul(alternating_sign(R.one, R.neg, i), " +
							"            «classCoface»(k, i, U, y)))",
					},
					Derive(func(d *Argument) {
						k := d.FixAs[Nat]("k")
						d.Show(
							"the differential in degree k",
							By(coverage, points, presheaf, in, differentials.At(k, U)))
					}))
				preimages := c.Have(
					"every cycle of degree n + 1 has a preimage of degree n",
					Statement{
						Binders: "∀x:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))).",
						Hypotheses: []string{
							"x ∈ «godementTerm»(n + 1, U).carrier",
							"«godementDifferential»(n + 1, U, x) = «godementTerm»(n + 1 + 1, U).zero",
						},
						Conclusion: "∃y:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). " +
							"    y ∈ «godementTerm»(n, U).carrier ∧ «godementDifferential»(n, U, y) = x",
					},
					Derive(func(d *Argument) {
						x := d.FixAs[treeClass]("x")
						cycle := d.Assume()
						d.Take(
							d.TermAs[treeClass]("«godementTerm»(n, U).smul(alternating_sign(R.one, R.neg, n + 1), v(U, x))"))
						d.Show(
							"the extra codegeneracy w makes x the differential of (−1)^(n+1)·v(x)",
							By(
								coverage,
								points,
								presheaf,
								in,
								differentials.At(n, U),
								faces,
								sums,
								module_homomorphism.HomIn.Read(lower),
								site.SheafMapLinear.Read(wMap).AsFact().At(U),
								commutes,
								splitsLast,
								cycle,
								cochain_complex.LastCodegeneracyPrimitive.At(
									R,
									d.TermAs[Fun[Nat, ModuleOps[B, treeClass]]]("λk:num. «godementTerm»(k, U)"),
									d.TermAs[Fun3[Nat, Nat, treeClass, treeClass]]("λk:num. λj:num. «classCoface»(k, j, U)"),
									d.TermAs[Fun2[Nat, treeClass, treeClass]]("λk:num. «godementDifferential»(k, U)"),
									d.TermAs[Fun[treeClass, treeClass]]("v(U)"),
									d.TermAs[Fun[treeClass, treeClass]]("w(U)"),
									n,
									x)))
					}))
				lifts := c.Have(
					"so every cycle of degree n + 1 is the differential of a section of degree n",
					"group_kernel(«godementTerm»(n + 1 + 1, U).zero, "+
						"    «godementTerm»(n + 1, U).carrier, "+
						"    «godementDifferential»(n + 1, U)) ⊆ "+
						"image(«godementDifferential»(n, U), «godementTerm»(n, U).carrier)",
					Simp(Fwd(set_basic.SubsetDef), Fwd(group_homomorphism.InKernel), Fwd(set_basic.InImage)),
					By(preimages))
				c.Show(
					"the Godement complex is exact in degree n + 1",
					Simp(Fwd(degree)),
					By(complex, lifts, At(godement_complex.GodementExactIffTermOnto, R, C, X, P, a, F, res, U, n)))
			}))
	}),
})}
