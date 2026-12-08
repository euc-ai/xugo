// godement_unit.go — the unit of the resolution: a section's tree of germs
// is a class of degree 0, and the unit is linear, natural, injective by the
// stalks for a conservative family of points, and a map of presheaves that
// commutes with restriction.

package godement_terms

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/function_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/cartesian/carrier"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/category/category"
	"github.com/euc-ai/xugo/library/proofs/category/site/cech/pointed_presheaf"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_germ_families"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_trees"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/category/site/site_points"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/registry"
)

// GodementUnitTree — a section s over U gives the tree of degree 0 that
// chooses U, the lift and s at every chain of one lift.
var GodementUnitTree = godementUnitTreeThm{family.Add(registry.ProofEntry{
	Name: "GodementUnitTree",
	Key:  "prop_fbf371b2be870a24",
	Build: family.Theorem(Statement{
		Binders:    "∀C:category_ops(A,M). ∀X:set(I). ∀P:(I→A→set(Z)). ∀F:(A→module_ops(B,D)). ∀U:A. ∀s:D.",
		Hypotheses: []string{"U∈C.objects", "s∈F(U).carrier"},
		Conclusion: "«unitTree»(s)∈«zeroTrees»",
		Abbrev: Abbrev{
			{Name: "zeroTrees", Text: "godement_trees(C,X,P,F,0,U)"},
			{Name: "unitTree", Text: "λs:D. λc:prod(num,num→prod(I,Z)). (U,snd(snd(c,0)),s)"},
		},
	}, func(
		b *Argument,
		C *Expr[CategoryOps[A, M]],
		X *Expr[Set[I]],
		P *Expr[Fun3[I, A, Z, Bool]],
		F *Arrow[A, ModuleOps[B, D]],
		U *Expr[A],
		s *Expr[D],
		given Fact,
	) {
		entries := b.Have(
			"every active lift carries the given section over U",
			Statement{
				Binders: "∀q:prod(I, Z).",
				Hypotheses: []string{
					"q ∈ godement_lifts(X,P,U)",
				},
				Conclusion: "fst(«unitTree»(s, «singlePath»(q))) ∈ C.objects ∧ " +
					"fst(snd(«unitTree»(s, «singlePath»(q)))) ∈ P(fst(q), fst(«unitTree»(s, «singlePath»(q)))) ∧ " +
					"snd(snd(«unitTree»(s, «singlePath»(q)))) ∈ F(fst(«unitTree»(s, «singlePath»(q)))).carrier",
			},
			Simp(Fwd(pairs.Fst), Fwd(pairs.Snd), Fwd(carrier.SingleEntry)),
			Derive(func(c *Argument) {
				c.FixAs[pointLift]("q")
				c.Show(
					"the point has a lift to U by hypothesis",
					BySets(given, c.Assume(), godement_trees.GodementLiftsDef.At(X, P, U)))
			}))
		b.Show(
			"the section defines a valid tree in degree zero",
			By(
				entries,
				godement_trees.GodementDegreeZeroTrees.At(C, X, P, F, U, b.TermAs[germTree]("«unitTree»(s)"))))
	}),
})}

// GodementUnitValues — the unit of a section is a class of degree 0, and
// reading its germs gives the family of germs of the section.
var GodementUnitValues = godementUnitValuesThm{family.Add(registry.ProofEntry{
	Name: "GodementUnitValues",
	Key:  "prop_c88d7e18699afa54",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A,M). " +
			"∀J:(A→set(set(M))). " +
			"∀X:set(I). " +
			"∀P:(I→A→set(Z)). " +
			"∀a:(I→M→Z→Z). " +
			"∀F:(A→module_ops(B,D)). " +
			"∀res:(M→D→D). " +
			"∀U:A. " +
			"∀s:D.",
		Hypotheses: []string{
			"coverage(C,J)",
			"«sitePoints»",
			"module_site_presheaf(R,C,F,res)",
			"U∈C.objects",
			"s∈F(U).carrier",
		},
		Conclusion: "«unit»(s)∈«termZero».carrier ∧ «germsOfLeaves»(«unit»(s))=«sectionGerms»(s)",
		Abbrev: Abbrev{
			{Name: "germFactors", Text: "λq:prod(I,Z). site_stalk(C,P(fst(q)),a(fst(q)),F,res)"},
			{Name: "leafGerm", Text: "λτ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). λq:prod(I,Z). " +
				"    site_germ(C,P(fst(q)),a(fst(q)),λW:A. F(W).carrier,res, " +
				"        fst(τ(«singlePath»(q))),fst(snd(τ(«singlePath»(q)))),snd(snd(τ(«singlePath»(q)))))"},
			{Name: "treeGerms", Text: "λτ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). λq:prod(I,Z). " +
				"    COND(q∈godement_lifts(X,P,U),«leafGerm»(τ,q),«germFactors»(q).zero)"},
			{Name: "germsOfLeaves", Text: "λγ:set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D)))). " +
				"λq:prod(I,Z). " +
				"    COND( " +
				"        q∈godement_lifts(X,P,U),⋃{«leafGerm»(τ,q):set(prod(A,prod(Z,D))) | τ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))) | τ∈γ},«germFactors»( " +
				"            q).zero)"},
			{Name: "zeroTrees", Text: "godement_trees(C,X,P,F,0,U)"},
			{Name: "unit", Text: "godement_unit(R,C,X,P,a,F,res,U)"},
			{Name: "unitTree", Text: "λs:D. λc:prod(num,num→prod(I,Z)). (U,snd(snd(c,0)),s)"},
			{Name: "termZero", Text: "godement_module(R,C,X,P,a,F,res,0,U)"},
			{Name: "germAt", Text: "λq:prod(I,Z). " +
				"    site_germ(C,P(fst(q)),a(fst(q)),λW:A. F(W).carrier,res,U,snd(q))"},
			{Name: "sectionGerms", Text: "λs:D. λq:prod(I,Z). " +
				"    COND(q∈godement_lifts(X,P,U),«germAt»(q,s),«germFactors»(q).zero)"},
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
		s *Expr[D],
		given Fact,
	) {
		τ := b.Have(
			"the unit tree is a valid representative",
			"«unitTree»(s)∈«zeroTrees»",
			By(given, GodementUnitTree.At(C, X, P, F, U, s)))
		unit := b.Have(
			"the unit is the class of its canonical tree",
			"«unit»(s)=godement_class(R,C,X,P,a,F,res,0,U,«unitTree»(s))",
			Simp(Fwd(GodementUnitDef)),
			Basic())
		membership := b.Have(
			"the unit belongs to the degree-zero class module",
			"«unit»(s)∈«termZero».carrier",
			By(
				unit,
				τ,
				godement_trees.GodementClassCarrier.At(
					R, C, X, P, a, F, res, b.Ctx().Nat(0), U, b.TermAs[treeClass]("«unit»(s)"))))
		read := b.Have(
			"the degree-zero identification reads the leaf germs of the unit tree",
			"«germsOfLeaves»(«unit»(s))=«treeGerms»(«unitTree»(s))",
			By(given, unit, τ, At(GodementZeroClassValues, R, C, J, X, P, a, F, res, U)))
		b.Show(
			"the class gives the stated family of section germs",
			SplitConj(
				Case(
					"the unit is a class in degree zero",
					By(membership)),
				Case(
					"the coordinates are the germs of the section over U",
					Simp(Fwd(read), Fwd(pairs.Fst), Fwd(pairs.Snd), Fwd(carrier.SingleEntry)),
					Basic()),
			))
	}),
})}

// GodementUnitLinear — the unit from the sections over U to the classes of
// degree 0 is linear.
var GodementUnitLinear = godementUnitLinearThm{family.Add(registry.ProofEntry{
	Name: "GodementUnitLinear",
	Key:  "prop_ad6a5892eb38dba7",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A,M). " +
			"∀J:(A→set(set(M))). " +
			"∀X:set(I). " +
			"∀P:(I→A→set(Z)). " +
			"∀a:(I→M→Z→Z). " +
			"∀F:(A→module_ops(B,D)). " +
			"∀res:(M→D→D). " +
			"∀U:A.",
		Hypotheses: []string{
			"coverage(C,J)",
			"«sitePoints»",
			"module_site_presheaf(R,C,F,res)",
			"U∈C.objects",
		},
		Conclusion: "module_homomorphism(R,F(U),«termZero»,«unit»)",
		Abbrev: Abbrev{
			{Name: "germFactors", Text: "λq:prod(I,Z). site_stalk(C,P(fst(q)),a(fst(q)),F,res)"},
			{Name: "leafGerm", Text: "λτ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). λq:prod(I,Z). " +
				"    site_germ(C,P(fst(q)),a(fst(q)),λW:A. F(W).carrier,res, " +
				"        fst(τ(«singlePath»(q))),fst(snd(τ(«singlePath»(q)))),snd(snd(τ(«singlePath»(q)))))"},
			{Name: "germsOfLeaves", Text: "λγ:set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D)))). " +
				"λq:prod(I,Z). " +
				"    COND( " +
				"        q∈godement_lifts(X,P,U),⋃{«leafGerm»(τ,q):set(prod(A,prod(Z,D))) | τ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))) | τ∈γ},«germFactors»( " +
				"            q).zero)"},
			{Name: "zeroFamily", Text: "godement_sheaf(C,X,P,a,F,res,U)"},
			{Name: "unit", Text: "godement_unit(R,C,X,P,a,F,res,U)"},
			{Name: "termZero", Text: "godement_module(R,C,X,P,a,F,res,0,U)"},
			{Name: "germAt", Text: "λq:prod(I,Z). " +
				"    site_germ(C,P(fst(q)),a(fst(q)),λW:A. F(W).carrier,res,U,snd(q))"},
			{Name: "sectionGerms", Text: "λs:D. λq:prod(I,Z). " +
				"    COND(q∈godement_lifts(X,P,U),«germAt»(q,s),«germFactors»(q).zero)"},
			{Name: "readInverse", Text: "inverse_on(«termZero».carrier,«germsOfLeaves»)"},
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
		given Fact,
	) {
		iso := b.Have(
			"the degree-zero module identifies with the indexed family of germs",
			"module_isomorphism(R,«termZero»,«zeroFamily»,«germsOfLeaves»)",
			By(
				given,
				site.CoverageCategory.At(C, J),
				GodementZeroIdentification.At(R, C, J, X, P, a, F, res, U)))
		term := b.TermAs[ModuleOps[B, treeClass]]("«termZero»")
		germ := b.TermAs[ModuleOps[B, germFamily]]("«zeroFamily»")
		read := b.TermAs[Fun[treeClass, germFamily]]("«germsOfLeaves»")
		values := b.Have(
			"each section maps to its normalized family of germs",
			Statement{
				Binders: "∀s:D.",
				Hypotheses: []string{
					"s ∈ F(U).carrier",
				},
				Conclusion: "«unit»(s) ∈ «termZero».carrier ∧ «germsOfLeaves»(«unit»(s)) = «sectionGerms»(s)",
			},
			Derive(func(c *Argument) {
				s := c.FixAs[D]("s")
				c.Show(
					"read the unit values",
					By(given, c.Assume(), GodementUnitValues.At(R, C, J, X, P, a, F, res, U, s)))
			}))
		germMap := b.TermAs[Fun[D, germFamily]]("«sectionGerms»")
		inverse := b.TermAs[Fun[germFamily, treeClass]]("«readInverse»")
		linear := b.Have(
			"section germs are linear in the original section",
			"module_homomorphism(R,F(U),«zeroFamily»,«sectionGerms»)",
			By(given, godement_germ_families.GodementSectionGermsLinear.At(R, C, J, X, P, a, F, res, U)))
		back := b.Have(
			"the inverse degree-zero identification is linear",
			"module_homomorphism(R,«zeroFamily»,«termZero»,«readInverse»)",
			By(
				iso,
				module_homomorphism.IsomorphismInverse.At(R, term, germ, read),
				module_homomorphism.ModuleIsomorphismDef.At(R, germ, term, inverse)))
		injective := b.Have(
			"the degree-zero identification is injective on classes",
			"injective_on(«termZero».carrier,«germsOfLeaves»)",
			By(iso, module_homomorphism.ModuleIsomorphismDef.At(R, term, germ, read)))
		agree := b.Have(
			"the inverse applied to the germs is the unit class",
			"∀s:D. s∈F(U).carrier ⇒ («readInverse»∘«sectionGerms»)(s)=«unit»(s)",
			Derive(func(c *Argument) {
				s := c.FixAs[D]("s")
				c.Show(
					"the inverse of the germ identification recovers the unit",
					By(
						c.Assume(),
						values.At(s),
						injective,
						functions.ComposeApply.At(inverse, germMap).At(s),
						functions.InverseOnLeft.At(
							c.TermAs[Set[treeClass]]("«termZero».carrier"), read, c.TermAs[treeClass]("«unit»(s)"))))
			}))
		compose := b.Have(
			"the composite germ map and class identification is linear",
			"module_homomorphism(R,F(U),«termZero»,«readInverse»∘«sectionGerms»)",
			By(back, linear, module_homomorphism.HomCompose.At(R, F.Apply(U), germ, term, germMap, inverse)))
		b.Show(
			"the unit equals this linear composite on its carrier",
			By(
				compose,
				agree,
				module_homomorphism.HomCongruence.At(
					R,
					F.Apply(U),
					term,
					b.TermAs[Fun[D, treeClass]]("«readInverse»∘«sectionGerms»"),
					b.TermAs[Fun[D, treeClass]]("«unit»"))))
	}),
})}

// GodementUnitInjective — for a conservative family of points the unit of a
// sheaf is injective: a section with zero germs is zero.
var GodementUnitInjective = godementUnitInjectiveThm{family.Add(registry.ProofEntry{
	Name: "GodementUnitInjective",
	Key:  "prop_5845f0335bfd9404",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A,M). " +
			"∀J:(A→set(set(M))). " +
			"∀X:set(I). " +
			"∀P:(I→A→set(Z)). " +
			"∀a:(I→M→Z→Z). " +
			"∀F:(A→module_ops(B,D)). " +
			"∀res:(M→D→D). " +
			"∀U:A.",
		Hypotheses: []string{
			"coverage(C,J)",
			"conservative_points(C,J,X,P,a)",
			"module_site_sheaf(R,C,J,F,res)",
			"U∈C.objects",
		},
		Conclusion: "injective_on(F(U).carrier,«unit»)",
		Abbrev: Abbrev{
			{Name: "germFactors", Text: "λq:prod(I,Z). site_stalk(C,P(fst(q)),a(fst(q)),F,res)"},
			{Name: "leafGerm", Text: "λτ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). λq:prod(I,Z). " +
				"    site_germ(C,P(fst(q)),a(fst(q)),λW:A. F(W).carrier,res, " +
				"        fst(τ(«singlePath»(q))),fst(snd(τ(«singlePath»(q)))),snd(snd(τ(«singlePath»(q)))))"},
			{Name: "germsOfLeaves", Text: "λγ:set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D)))). " +
				"λq:prod(I,Z). " +
				"    COND( " +
				"        q∈godement_lifts(X,P,U),⋃{«leafGerm»(τ,q):set(prod(A,prod(Z,D))) | τ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))) | τ∈γ},«germFactors»( " +
				"            q).zero)"},
			{Name: "zeroFamily", Text: "godement_sheaf(C,X,P,a,F,res,U)"},
			{Name: "unit", Text: "godement_unit(R,C,X,P,a,F,res,U)"},
			{Name: "termZero", Text: "godement_module(R,C,X,P,a,F,res,0,U)"},
			{Name: "germAt", Text: "λq:prod(I,Z). " +
				"    site_germ(C,P(fst(q)),a(fst(q)),λW:A. F(W).carrier,res,U,snd(q))"},
			{Name: "sectionGerms", Text: "λs:D. λq:prod(I,Z). " +
				"    COND(q∈godement_lifts(X,P,U),«germAt»(q,s),«germFactors»(q).zero)"},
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
		given Fact,
	) {
		h := b.Conjuncts(
			given,
			"the coverage",
			"the conservative points",
			"the module sheaf",
			"the site object")
		eachPoint := site_points.ConservativePointsArePoints.Read(h[1]).AsFact()
		presheaf := b.Have(
			"the sheaf is a module presheaf",
			"module_site_presheaf(R,C,F,res)",
			By(h[2], site.ModuleSiteSheafDef.At(R, C, J, F, res)))
		term := b.TermAs[ModuleOps[B, treeClass]]("«termZero»")
		linear := b.Have(
			"the Godement unit is linear",
			"module_homomorphism(R,F(U),«termZero»,«unit»)",
			By(given, eachPoint, presheaf, GodementUnitLinear.At(R, C, J, X, P, a, F, res, U)))
		iso := b.Have(
			"the degree-zero class reads as the indexed family of germs",
			"module_isomorphism(R,«termZero»,«zeroFamily»,«germsOfLeaves»)",
			By(
				given,
				eachPoint,
				presheaf,
				site.CoverageCategory.At(C, J),
				GodementZeroIdentification.At(R, C, J, X, P, a, F, res, U)))
		read := b.Have(
			"the germ readout is a linear map",
			"module_homomorphism(R,«termZero»,«zeroFamily»,«germsOfLeaves»)",
			By(
				iso,
				module_homomorphism.ModuleIsomorphismDef.At(
					R,
					term,
					b.TermAs[ModuleOps[B, germFamily]]("«zeroFamily»"),
					b.TermAs[Fun[treeClass, germFamily]]("«germsOfLeaves»"))))
		zeroValues := b.Have(
			"the zero family has zero value at every coordinate",
			"∀q:prod(I,Z). «zeroFamily».zero(q)=«germFactors»(q).zero",
			Simp(
				Fwd(godement_germ_families.GodementSheafDef),
				Fwd(function_module.IndexedProductModuleDef),
				Fwd(module_record.ModZeroDef)),
			Basic())
		noKernel := b.Have(
			"a section with zero unit is zero",
			"∀s:D. s∈F(U).carrier ∧ «unit»(s)=«termZero».zero ⇒ s=F(U).zero",
			Derive(func(c *Argument) {
				s := c.FixAs[D]("s")
				in := c.Assume()
				unitRead := c.Have(
					"the value of the unit readout is the section's family",
					"«germsOfLeaves»(«unit»(s))=«sectionGerms»(s)",
					By(given, eachPoint, presheaf, in, GodementUnitValues.At(R, C, J, X, P, a, F, res, U, s)))
				zeroRead := c.Have(
					"the zero class reads as the zero family",
					"«germsOfLeaves»(«termZero».zero)=«zeroFamily».zero",
					By(module_homomorphism.HomZero.Read(read)))
				killed := c.Conjuncts(
					in,
					"the section belongs to the carrier",
					"the unit class vanishes")[1]
				readKilled := c.Have(
					"reading the unit gives the same value as reading the zero class",
					"«germsOfLeaves»(«unit»(s))=«germsOfLeaves»(«termZero».zero)",
					killed.CongrArg(c.Term("«germsOfLeaves»")),
					Basic())
				familyZero := c.Have(
					"the section's family of germs is zero",
					"«sectionGerms»(s)=«zeroFamily».zero",
					Simp(Rev(unitRead), Fwd(readKilled), Fwd(zeroRead)),
					Basic())
				germs := c.Have(
					"the germ at every lift of every point is zero",
					Statement{
						Binders: "∀i:I. ∀x:Z.",
						Hypotheses: []string{
							"i ∈ X",
							"x ∈ P(i, U)",
						},
						Conclusion: "site_germ(C, P(i), a(i), λW:A. F(W).carrier, res, U, x, s) = " +
							"site_stalk(C, P(i), a(i), F, res).zero",
					},
					Derive(func(d *Argument) {
						i, x := d.FixAs[I]("i"), d.FixAs[Z]("x")
						lift := d.TermAs[pointLift]("(i,x)")
						valid := d.Have(
							"the index and lift give an active coordinate",
							"(i,x)∈godement_lifts(X,P,U)",
							BySets(
								d.Assume(),
								godement_trees.GodementLiftsDef.At(X, P, U),
								pairs.Fst.At(i, x),
								pairs.Snd.At(i, x)))
						at := d.Have(
							"the zero family equality holds at this lift",
							"«sectionGerms»(s,(i,x))=«zeroFamily».zero((i,x))",
							familyZero.CongrArg(d.Term("λh:(prod(I,Z)→set(prod(A,prod(Z,D)))). h((i,x))")),
							Basic())
						d.Show(
							"evaluate the zero family at this active lift",
							By(valid, at, zeroValues.At(lift), pairs.Fst.At(i, x), pairs.Snd.At(i, x)))
					}))
				c.Show(
					"the conservative stalks detect the zero section",
					By(given, in, germs, At(site_points.StalksDetectZero, R, C, J, X, P, a, F, res, U, s)))
			}))
		unit := b.TermAs[Fun[D, treeClass]]("«unit»")
		b.Show(
			"a linear map whose kernel is zero is one-to-one",
			By(linear, noKernel, module_homomorphism.ZeroKernelInjective.At(R, F.Apply(U), term, unit)))
	}),
})}

// GodementUnitSheafMap — the units form a map of presheaves of modules from
// the sheaf to the term of degree 0.
var GodementUnitSheafMap = godementUnitSheafMapThm{family.Add(registry.ProofEntry{
	Name: "GodementUnitSheafMap",
	Key:  "prop_3a36bce1b6af6666",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A,M). " +
			"∀J:(A→set(set(M))). " +
			"∀X:set(I). " +
			"∀P:(I→A→set(Z)). " +
			"∀a:(I→M→Z→Z). " +
			"∀F:(A→module_ops(B,D)). " +
			"∀res:(M→D→D).",
		Hypotheses: []string{
			"coverage(C,J)",
			"«sitePoints»",
			"module_site_presheaf(R,C,F,res)",
		},
		Conclusion: "site_sheaf_map(R,C,F,res,«zeroTerms»,«zeroRestriction»,«units»)",
		Abbrev: Abbrev{
			{Name: "units", Text: "godement_unit(R,C,X,P,a,F,res)"},
			{Name: "zeroTerms", Text: "godement_module(R,C,X,P,a,F,res,0)"},
			{Name: "zeroRestriction", Text: "godement_restriction(R,C,X,P,a,F,res,0)"},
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
		given Fact,
	) {
		b.Show(
			"the sectionwise linear unit commutes with restrictions",
			Simp(Fwd(site.SiteSheafMapDef)),
			SplitConj(
				Case(
					"the unit is linear over each object",
					Derive(func(c *Argument) {
						W := c.FixAs[A]("W")
						c.Show(
							"use the degree-zero unit linearity",
							By(given, c.Assume(), GodementUnitLinear.At(R, C, J, X, P, a, F, res, W)))
					})),
				Case(
					"the unit commutes with every restriction",
					Derive(func(c *Argument) {
						f := c.FixAs[M]("f")
						s := c.FixAs[D]("s")
						c.Show(
							"use the restriction identity",
							By(given, c.Assume(), GodementUnitRestriction.At(R, C, J, X, P, a, F, res, f, s)))
					})),
			))
	}),
})}

// GodementUnitRestriction — restricting the unit of a section is the unit of
// the restricted section.
var GodementUnitRestriction = godementUnitRestrictionThm{family.Add(registry.ProofEntry{
	Name: "GodementUnitRestriction",
	Key:  "prop_119c1ba71c348dbc",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A,M). " +
			"∀J:(A→set(set(M))). " +
			"∀X:set(I). " +
			"∀P:(I→A→set(Z)). " +
			"∀a:(I→M→Z→Z). " +
			"∀F:(A→module_ops(B,D)). " +
			"∀res:(M→D→D). " +
			"∀f:M. " +
			"∀s:D.",
		Hypotheses: []string{
			"coverage(C,J)",
			"«sitePoints»",
			"module_site_presheaf(R,C,F,res)",
			"f∈C.morphisms",
			"s∈F(C.target(f)).carrier",
		},
		Conclusion: "«restrictedClass»=«unitAfterRestriction»",
		Abbrev: Abbrev{
			{Name: "germFactors", Text: "λq:prod(I,Z). site_stalk(C,P(fst(q)),a(fst(q)),F,res)"},
			{Name: "germFamilies", Text: "godement_sheaf(C,X,P,a,F,res)"},
			{Name: "germRestriction", Text: "godement_sheaf_restriction(C,X,P,a,F,res)"},
			{Name: "leafGerm", Text: "λτ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). λq:prod(I,Z). " +
				"    site_germ(C,P(fst(q)),a(fst(q)),λW:A. F(W).carrier,res, " +
				"        fst(τ(«singlePath»(q))),fst(snd(τ(«singlePath»(q)))),snd(snd(τ(«singlePath»(q)))))"},
			{Name: "readLeaves", Text: "λU:A. " +
				"λγ:set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D)))). " +
				"λq:prod(I,Z). " +
				"    COND( " +
				"        q∈godement_lifts(X,P,U),⋃{«leafGerm»(τ,q):set(prod(A,prod(Z,D))) | τ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))) | τ∈γ},«germFactors»( " +
				"            q).zero)"},
			{Name: "unitAt", Text: "godement_unit(R,C,X,P,a,F,res)"},
			{Name: "zeroTerm", Text: "godement_module(R,C,X,P,a,F,res,0)"},
			{Name: "zeroRestriction", Text: "godement_restriction(R,C,X,P,a,F,res,0)"},
			{Name: "unitGerm", Text: "λW:A. λt:D. λq:prod(I,Z). " +
				"    site_germ(C,P(fst(q)),a(fst(q)),λV:A. F(V).carrier,res,W,snd(q),t)"},
			{Name: "unitFamily", Text: "λW:A. λt:D. λq:prod(I,Z). " +
				"    COND(q∈godement_lifts(X,P,W),«unitGerm»(W,t,q),«germFactors»(q).zero)"},
			{Name: "restrictedClass", Text: "«zeroRestriction»(f,«unitAt»(C.target(f),s))"},
			{Name: "unitAfterRestriction", Text: "«unitAt»(C.source(f),res(f,s))"},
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
		f *Expr[M],
		s *Expr[D],
		h Fact,
	) {
		hs := b.Conjuncts(
			h,
			"the coverage",
			"each index is a point",
			"the coefficient presheaf",
			"the site arrow",
			"the original section")
		cat := b.Have(
			"the base is a category",
			"category(C)",
			By(hs[0], site.CoverageCategory.At(C, J)))
		ends := b.Have(
			"the endpoints of the arrow are objects",
			"C.source(f)∈C.objects ∧ C.target(f)∈C.objects",
			By(hs[3], category.MorphismEnds.Read(cat).AsFact().At(f)))
		carriers := site.ModulePresheafSets.Read(hs[2])
		carrierLaws := b.Conjuncts(
			b.Unfolded(carriers, site.SitePresheafDef),
			"the carrier category",
			"restriction preserves sections",
			"identity restriction",
			"composite restriction")
		restrictedSection := b.Have(
			"the restricted value is a source section",
			"res(f,s)∈F(C.source(f)).carrier",
			By(hs[3], hs[4], carrierLaws[1].At(f, s)))
		source, target := b.TermAs[A]("C.source(f)"), b.TermAs[A]("C.target(f)")
		targetUnit := b.TermAs[treeClass]("«unitAt»(C.target(f),s)")
		sourceSection := b.TermAs[D]("res(f,s)")
		targetValues := b.Have(
			"the unit over the target has the family of germs of the given section",
			"«unitAt»(C.target(f),s)∈«zeroTerm»(C.target(f)).carrier ∧ "+
				"«readLeaves»(C.target(f),«unitAt»(C.target(f),s))=«unitFamily»(C.target(f),s)",
			By(hs[0], hs[1], hs[2], ends, hs[4], GodementUnitValues.At(R, C, J, X, P, a, F, res, target, s)))
		sourceValues := b.Have(
			"the unit over the source has the family of germs of the restricted section",
			"«unitAfterRestriction»∈«zeroTerm»(C.source(f)).carrier ∧ "+
				"«readLeaves»(C.source(f),«unitAfterRestriction»)=«unitFamily»(C.source(f),res(f,s))",
			By(
				hs[0],
				hs[1],
				hs[2],
				ends,
				restrictedSection,
				GodementUnitValues.At(R, C, J, X, P, a, F, res, source, sourceSection)))
		pulledValues := b.Have(
			"restriction of the unit class gives the restricted leaf germ family",
			"«restrictedClass»∈«zeroTerm»(C.source(f)).carrier ∧ "+
				"«readLeaves»(C.source(f),«restrictedClass»)=«germRestriction»(f,«unitFamily»(C.target(f),s))",
			By(
				hs[0],
				hs[1],
				hs[2],
				hs[3],
				targetValues,
				godementZeroNaturality.At(R, C, J, X, P, a, F, res, f, targetUnit)))
		points := hs[1]
		lifts := b.Have(
			"the lifts form a covariant functor",
			"site_copresheaf(C,godement_lifts(X,P),«pushLift»)",
			By(cat, points, godement_trees.GodementLiftsCopresheaf.At(C, J, X, P, a)))
		carries := b.Have(
			"a lift over the source pushes to a lift over the target",
			"∀q:prod(I,Z). q∈godement_lifts(X,P,C.source(f)) ⇒ «pushLift»(f,q)∈godement_lifts(X,P,C.target(f))",
			By(
				lifts,
				hs[3],
				site_points.SiteCopresheafDef.At(C, b.TermAs[Fun[A, Set[pointLift]]]("godement_lifts(X,P)"),
					b.TermAs[Fun2[M, pointLift, pointLift]]("«pushLift»"))))
		values := b.Have(
			"restricting a family of section germs gives the germs of the restricted section",
			"«germRestriction»(f,«unitFamily»(C.target(f),s))=«unitFamily»(C.source(f),res(f,s))",
			Funext(),
			Derive(func(c *Argument) {
				q := c.FixAs[pointLift]("q")
				c.Cases(c.Term("q∈godement_lifts(X,P,C.source(f))"))
				c.When(
					"the source lift is active",
					func(d *Argument, active Fact) {
						point := d.Have(
							"the source lift comes from the indicated point and lies over the source",
							"site_point(C,J,P(fst(q)),a(fst(q))) ∧ snd(q)∈P(fst(q),C.source(f))",
							BySets(active, godement_trees.GodementLiftsDef.At(X, P, source), points.At(d.TermAs[I]("fst(q)"))))
						pointParts := d.Conjuncts(
							point,
							"the index is a point",
							"the lift lies over the source")
						pushed := d.Have(
							"the pushed lift is active over the target",
							"«pushLift»(f,q)∈godement_lifts(X,P,C.target(f))",
							By(active, carries.At(q)))
						sameGerm := d.Have(
							"the source restriction and pushed representative define the same germ",
							"«unitGerm»(C.target(f),s,«pushLift»(f,q))=«unitGerm»(C.source(f),res(f,s),q)",
							Simp(Fwd(pairs.Fst), Fwd(pairs.Snd)),
							By(
								site_points.SitePointFiltering.Read(pointParts[0]),
								pointParts[1],
								carriers,
								hs[3],
								hs[4],
								At(site_points.SiteGermRestrict, C, d.Term("P(fst(q))"), d.Term("a(fst(q))"),
									d.Term("λW:A. F(W).carrier"), res, f, d.TermAs[Z]("snd(q)"), s)))
						d.Show(
							"the two active families read that same germ",
							Simp(
								Fwd(godement_germ_families.GodementSheafRestrictionDef),
								Fwd(pointed_presheaf.CopresheafPullbackDef),
								Fwd(active),
								Fwd(pushed)),
							By(sameGerm))
					})
				c.Otherwise(
					"the source lift is inactive",
					func(d *Argument, inactive Fact) {
						d.Show(
							"both families use the zero germ off the source lifts",
							Simp(
								Fwd(godement_germ_families.GodementSheafRestrictionDef),
								Fwd(pointed_presheaf.CopresheafPullbackDef),
								Fwd(inactive)),
							Basic())
					})
			}))
		familyEq := b.Have(
			"the two candidate unit classes have the same leaf family",
			"«readLeaves»(C.source(f),«restrictedClass»)=«readLeaves»(C.source(f),«unitAfterRestriction»)",
			By(pulledValues, sourceValues, values))
		read := b.TermAs[Fun[treeClass, germFamily]]("«readLeaves»(C.source(f))")
		term := b.TermAs[ModuleOps[B, treeClass]]("«zeroTerm»(C.source(f))")
		germs := b.TermAs[ModuleOps[B, germFamily]]("«germFamilies»(C.source(f))")
		termCarrier := b.TermAs[Set[treeClass]]("«zeroTerm»(C.source(f)).carrier")
		inj := b.Have(
			"the map to families of germs is injective",
			"injective_on(«zeroTerm»(C.source(f)).carrier,«readLeaves»(C.source(f)))",
			By(
				hs[0],
				hs[1],
				hs[2],
				ends,
				site.CoverageCategory.At(C, J),
				GodementZeroIdentification.At(R, C, J, X, P, a, F, res, source),
				module_homomorphism.ModuleIsomorphismDef.At(R, term, germs, read)))
		b.Show(
			"the classes agree by injectivity of the leaf family identification",
			By(pulledValues, sourceValues, familyEq, inj, functions.InjectiveOnDef.At(termCarrier, read)))
	}),
})}

// GodementZeroNaturalMaps — reading the germs of classes of degree 0 and the
// units of sections are maps of presheaves of modules.
var GodementZeroNaturalMaps = godementZeroNaturalMapsThm{family.Add(registry.ProofEntry{
	Name: "GodementZeroNaturalMaps",
	Key:  "prop_2f3820f8e25f2e93",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A,M). " +
			"∀J:(A→set(set(M))). " +
			"∀X:set(I). " +
			"∀P:(I→A→set(Z)). " +
			"∀a:(I→M→Z→Z). " +
			"∀F:(A→module_ops(B,D)). " +
			"∀res:(M→D→D).",
		Hypotheses: []string{
			"coverage(C,J)",
			"«sitePoints»",
			"module_site_presheaf(R,C,F,res)",
		},
		Conclusion: "site_sheaf_map( " +
			"    R,C,«zeroModule»,«zeroRes»,«germFamilies»,«germRestriction»,«readLeaves») ∧ " +
			"site_sheaf_map(R,C,F,res,«zeroModule»,«zeroRes»,«unitSection»)",
		Abbrev: Abbrev{
			{Name: "germFactors", Text: "λq:prod(I,Z). site_stalk(C,P(fst(q)),a(fst(q)),F,res)"},
			{Name: "germFamilies", Text: "godement_sheaf(C,X,P,a,F,res)"},
			{Name: "germRestriction", Text: "godement_sheaf_restriction(C,X,P,a,F,res)"},
			{Name: "leafGerm", Text: "λτ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). λq:prod(I,Z). " +
				"    site_germ(C,P(fst(q)),a(fst(q)),λW:A. F(W).carrier,res, " +
				"        fst(τ(«singlePath»(q))),fst(snd(τ(«singlePath»(q)))),snd(snd(τ(«singlePath»(q)))))"},
			{Name: "readLeaves", Text: "λU:A. " +
				"λγ:set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D)))). " +
				"λq:prod(I,Z). " +
				"    COND( " +
				"        q∈godement_lifts(X,P,U),⋃{«leafGerm»(τ,q):set(prod(A,prod(Z,D))) | τ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))) | τ∈γ},«germFactors»( " +
				"            q).zero)"},
			{Name: "zeroModule", Text: "godement_module(R,C,X,P,a,F,res,0)"},
			{Name: "zeroRes", Text: "godement_restriction(R,C,X,P,a,F,res,0)"},
			{Name: "unitSection", Text: "godement_unit(R,C,X,P,a,F,res)"},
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
		given Fact,
	) {
		h := b.Conjuncts(
			given,
			"the coverage",
			"each index is a point",
			"the source module presheaf")
		compareLin := b.Have(
			"the comparison is linear at objects",
			"∀U:A. U∈C.objects ⇒ module_homomorphism(R,«zeroModule»(U),«germFamilies»(U),«readLeaves»(U))",
			Derive(func(c *Argument) {
				U := c.FixAs[A]("U")
				c.Show(
					"linearity is part of the comparison isomorphism",
					By(
						h[0],
						h[1],
						h[2],
						c.Assume(),
						site.CoverageCategory.At(C, J),
						GodementZeroIdentification.At(R, C, J, X, P, a, F, res, U),
						module_homomorphism.ModuleIsomorphismDef.At(
							R,
							c.TermAs[ModuleOps[B, treeClass]]("«zeroModule»(U)"),
							c.TermAs[ModuleOps[B, germFamily]]("«germFamilies»(U)"),
							c.TermAs[Fun[treeClass, germFamily]]("«readLeaves»(U)"))))
			}))
		compareNat := b.Have(
			"comparison commutes with restriction",
			Statement{
				Binders: "∀f:M. ∀γ:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))).",
				Hypotheses: []string{
					"f ∈ C.morphisms",
					"γ ∈ «zeroModule»(C.target(f)).carrier",
				},
				Conclusion: "«readLeaves»(C.source(f), «zeroRes»(f, γ)) = " +
					"«germRestriction»(f, «readLeaves»(C.target(f), γ))",
			},
			Derive(func(c *Argument) {
				f, gamma := c.FixAs[M]("f"), c.FixAs[treeClass]("γ")
				c.Show(
					"read the degree-zero restriction by its germ family",
					By(h[0], h[1], h[2], c.Assume(), godementZeroNaturality.At(R, C, J, X, P, a, F, res, f, gamma)))
			}))
		unitLin := b.Have(
			"the unit is linear over objects",
			"∀U:A. U∈C.objects ⇒ module_homomorphism(R,F(U),«zeroModule»(U),«unitSection»(U))",
			Derive(func(c *Argument) {
				U := c.FixAs[A]("U")
				c.Show(
					"the augmentation into the degree-zero term is linear",
					By(h[0], h[1], h[2], c.Assume(), GodementUnitLinear.At(R, C, J, X, P, a, F, res, U)))
			}))
		unitNat := b.Have(
			"the unit commutes with restriction",
			Statement{
				Binders: "∀f:M. ∀u:D.",
				Hypotheses: []string{
					"f ∈ C.morphisms",
					"u ∈ F(C.target(f)).carrier",
				},
				Conclusion: "«unitSection»(C.source(f), res(f, u)) = «zeroRes»(f, «unitSection»(C.target(f), u))",
			},
			Derive(func(c *Argument) {
				f, u := c.FixAs[M]("f"), c.FixAs[D]("u")
				c.Show(
					"restricting the unit equals the unit of the restricted section",
					By(h[0], h[1], h[2], c.Assume(), GodementUnitRestriction.At(R, C, J, X, P, a, F, res, f, u)))
			}))
		b.Show(
			"the unit and the degree-zero comparison are natural maps",
			Simp(Fwd(site.SiteSheafMapDef)),
			By(compareLin, compareNat, unitLin, unitNat))
	}),
})}
