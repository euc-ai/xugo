// The maps of the resolutions a map of presheaves induces: on trees, on
// classes, natural in the restrictions, and a cochain map of the complexes
// of sections. In degree 0 the map of classes is read
// through the leaf germs (godementCoefficientBase), in degree n + 1 through
// the subtree germs (godementCoefficientSuccessor); it commutes with every
// coface (godementCoefficientCofaceSquare), so it is a cochain map of the
// supported complexes (GodementCoefficientMap). The coefficient map commutes
// with the differentials of classes, and on the degree-one cycles it is a map
// of sheaves.

package godement_coefficients

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/chain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/function_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/cartesian/carrier"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/category/category"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_complex"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_germ_families"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_terms"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_trees"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/category/site/site_points"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/registry"
)

type targetGermTree = Fun[liftPath, Prod[A, Prod[Z, E]]]

// GodementCoefficientTree states that applying a coefficient morphism to the leaf sections keeps a valid tree.
var GodementCoefficientTree = godementCoefficientTreeThm{family.Add(registry.ProofEntry{
	Name: "GodementCoefficientTree",
	Key:  "prop_6d50b1bcf08dabb",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A,M). " +
			"∀X:set(I). " +
			"∀P:(I→A→set(Z)). " +
			"∀F:(A→module_ops(B,D)). " +
			"∀res:(M→D→D). " +
			"∀G:(A→module_ops(B,E)). " +
			"∀res':(M→E→E). " +
			"∀φ:(A→D→E). " +
			"∀n:num. " +
			"∀U:A. " +
			"∀τ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))).",
		Hypotheses: []string{"site_sheaf_map(R,C,F,res,G,res',φ)", "τ∈godement_trees(C,X,P,F,n,U)"},
		Conclusion: "«mappedTree»∈godement_trees(C,X,P,G,n,U)",
		Abbrev: Abbrev{
			{Name: "mappedTree", Text: "λc:prod(num,num→prod(I,Z)). " +
				"    (fst(τ(c)),fst(snd(τ(c))),φ(fst(τ(c)),snd(snd(τ(c)))))"},
			{Name: "originalObjects", Text: "λc:prod(num,num→prod(I,Z)). fst(τ(c))"},
			{Name: "mappedObjects", Text: "λc:prod(num,num→prod(I,Z)). fst(«mappedTree»(c))"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		X *Expr[Set[I]],
		P *Expr[Fun3[I, A, Z, Bool]],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		G *Arrow[A, ModuleOps[B, E]],
		resPrime *Arrow2[M, E, E],
		φ *Arrow2[A, D, E],
		n *Expr[Nat],
		U *Expr[A],
		τ *Expr[germTree],
		coefficients, tree Fact,
	) {
		fields := b.Have(
			"the new tree keeps its objects and lifts and maps its sections",
			"∀c:prod(num,num→prod(I,Z)). "+
				"    fst(«mappedTree»(c))=fst(τ(c)) ∧ "+
				"    fst(snd(«mappedTree»(c)))=fst(snd(τ(c))) ∧ "+
				"    snd(snd(«mappedTree»(c)))=φ(fst(τ(c)),snd(snd(τ(c))))",
			Simp(Fwd(pairs.Fst), Fwd(pairs.Snd)),
			Basic())
		objects := b.Have(
			"the path object assignments are identical",
			"«mappedObjects»=«originalObjects»",
			Funext(),
			Simp(Fwd(pairs.Fst)),
			Basic())
		linear := b.Have(
			"the coefficient map is linear over each object",
			"∀W:A. W∈C.objects ⇒ module_homomorphism(R,F(W),G(W),φ(W))",
			By(coefficients, site.SiteSheafMapDef.At(R, C, F, res, G, resPrime, φ)))
		validity := b.Have(
			"the mapped tree obeys the validity condition on each path",
			Statement{
				Binders: "∀c:prod(num, num → prod(I, Z)). ∀L:num.",
				Hypotheses: []string{
					"0 < L",
					"L ≤ n + 1",
					"c ∈ godement_paths(X, P, U, «mappedObjects», L)",
				},
				Conclusion: "fst(«mappedTree»(c)) ∈ C.objects ∧ " +
					"fst(snd(«mappedTree»(c))) ∈ P(fst(snd(c, L - 1)), fst(«mappedTree»(c))) ∧ " +
					"(L = n + 1 ⇒ snd(snd(«mappedTree»(c))) ∈ G(fst(«mappedTree»(c))).carrier)",
			},
			Derive(func(c *Argument) {
				path := c.FixAs[liftPath]("c")
				c.FixAs[Nat]("L")
				givenPath := c.Assume()
				source := c.Have(
					"the original tree supplies the same neighbourhood and a section at full length",
					"fst(τ(c))∈C.objects ∧ "+
						"fst(snd(τ(c)))∈P(fst(snd(c,L-1)),fst(τ(c))) ∧ "+
						"(L=n+1 ⇒ snd(snd(τ(c)))∈F(fst(τ(c))).carrier)",
					By(givenPath, objects, tree, At(godement_trees.GodementTreeMembership, C, X, P, F, n, U, τ)))
				c.Show(
					"the new section lies in the target carrier by linearity",
					By(
						source,
						fields.At(path),
						linear.At(c.TermAs[A]("fst(τ(c))")),
						module_homomorphism.HomIn.At(R, c.TermAs[ModuleOps[B, D]]("F(fst(τ(c)))"),
							c.TermAs[ModuleOps[B, E]]("G(fst(τ(c)))"), c.TermAs[Fun[D, E]]("φ(fst(τ(c)))"),
							c.TermAs[D]("snd(snd(τ(c)))"))))
			}))
		targetTree := b.TermAs[targetGermTree]("«mappedTree»")
		b.Show(
			"the path conditions establish tree validity",
			By(validity, At(godement_trees.GodementTreeMembership, C, X, P, G, n, U, targetTree)))
	}),
})}

type targetTreeClass = Set[targetGermTree]

type targetCochainTreeFamily = Fun[Nat, targetTreeClass]

// godementCoefficientDegree takes a cochain map down to the active class in degree n.
var godementCoefficientDegree = godementCoefficientDegreeThm{family.Add(registry.ProofEntry{
	Name: "godementCoefficientDegree",
	Key:  "prop_6c488d255d21095e",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A,M). " +
			"∀X:set(I). " +
			"∀P:(I→A→set(Z)). " +
			"∀a:(I→M→Z→Z). " +
			"∀F:(A→module_ops(B,D)). " +
			"∀res:(M→D→D). " +
			"∀G:(A→module_ops(B,E)). " +
			"∀res':(M→E→E). " +
			"∀φ:(A→D→E). " +
			"∀n:num. " +
			"∀U:A.",
		Hypotheses: []string{
			"cochain_complex(R,«sourceComplex»)",
			"cochain_complex(R,«targetComplex»)",
			"cochain_map(R,«sourceComplex»,«targetComplex»,«coefficientCochainMap»)",
			"module_on(R,«sourceLevel»(n))",
			"module_on(R,«targetLevel»(n))",
		},
		Conclusion: "module_homomorphism(R,«sourceLevel»(n),«targetLevel»(n),«mapLevel») ∧ " +
			"(∀γ:(num→set(prod(num,num→prod(I,Z))→prod(A,prod(Z,D)))). " +
			"    «readTargetLevel»(«coefficientCochainMap»(n,γ))=«mapLevel»(γ(n)))",
		Abbrev: Abbrev{
			{Name: "mappedTree", Text: "λc:prod(num,num→prod(I,Z)). " +
				"    (fst(τ(c)),fst(snd(τ(c))),φ(fst(τ(c)),snd(snd(τ(c)))))"},
			{Name: "originalObjects", Text: "λc:prod(num,num→prod(I,Z)). fst(τ(c))"},
			{Name: "mappedObjects", Text: "λc:prod(num,num→prod(I,Z)). fst(«mappedTree»(c))"},
			{Name: "sourceLevel", Text: "λm:num. godement_module(R,C,X,P,a,F,res,m,U)"},
			{Name: "targetLevel", Text: "λm:num. godement_module(R,C,X,P,a,G,res',m,U)"},
			{Name: "fromLevel", Text: "λσ:set(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). λm:num. " +
				"    COND(m=n,σ,«sourceLevel»(m).zero)"},
			{Name: "mapLevel", Text: "λσ:set(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"    godement_complex_map(R,C,X,P,a,G,res',U,φ,«fromLevel»(σ),n)"},
			{Name: "mappedClass", Text: "godement_class(R,C,X,P,a,G,res',n,U,«mappedTree»)"},
			{Name: "sourceComplex", Text: "godement_complex(R,C,X,P,a,F,res,U)"},
			{Name: "targetComplex", Text: "godement_complex(R,C,X,P,a,G,res',U)"},
			{Name: "coefficientCochainMap", Text: "λk:num. godement_complex_map(R,C,X,P,a,G,res',U,φ)"},
			{Name: "readTargetLevel", Text: "λt:(num→set(prod(num,num→prod(I,Z))→prod(A,prod(Z,E)))). t(n)"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		X *Expr[Set[I]],
		P *Expr[Fun3[I, A, Z, Bool]],
		a *Expr[Fun3[I, M, Z, Z]],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		G *Arrow[A, ModuleOps[B, E]],
		resPrime *Arrow2[M, E, E],
		_ *Arrow2[A, D, E],
		n *Expr[Nat],
		U *Expr[A],
		h Fact,
	) {
		hs := b.Conjuncts(
			h,
			"source complex",
			"target complex",
			"coefficient cochain map",
			"source class module",
			"target class module")
		V := b.TermAs[ModuleOps[B, treeClass]]("«sourceLevel»(n)")
		W := b.TermAs[ModuleOps[B, targetTreeClass]]("«targetLevel»(n)")
		Q := b.TermAs[chain_complex.ComplexOps[B, cochainTreeFamily]]("«sourceComplex»")
		T := b.TermAs[chain_complex.ComplexOps[B, targetCochainTreeFamily]]("«targetComplex»")
		Qn := b.TermAs[ModuleOps[B, cochainTreeFamily]]("complex_module(«sourceComplex»,n)")
		Tn := b.TermAs[ModuleOps[B, targetCochainTreeFamily]]("complex_module(«targetComplex»,n)")
		i := b.TermAs[Fun[treeClass, cochainTreeFamily]]("«fromLevel»")
		e := b.TermAs[Fun[targetCochainTreeFamily, targetTreeClass]]("«readTargetLevel»")
		f := b.TermAs[Fun2[Nat, cochainTreeFamily, targetCochainTreeFamily]]("«coefficientCochainMap»")
		gn := b.TermAs[Fun[cochainTreeFamily, targetCochainTreeFamily]]("«coefficientCochainMap»(n)")
		sourceInclude := b.Have(
			"degree insertion is linear",
			"module_homomorphism(R,«sourceLevel»(n),complex_module(«sourceComplex»,n),«fromLevel»)",
			By(hs[0], hs[3], At(godement_complex.GodementDegreeEvaluation, R, C, X, P, a, F, res, n, U)))
		targetEvaluate := b.Have(
			"degree evaluation is linear",
			"module_homomorphism(R,complex_module(«targetComplex»,n),«targetLevel»(n),«readTargetLevel»)",
			By(
				hs[1],
				hs[4],
				At(godement_complex.GodementDegreeEvaluation, R, C, X, P, a, G, resPrime, n, U),
				module_homomorphism.ModuleIsomorphismDef.At(R, Tn, W, e)))
		degreewise := b.Have(
			"the cochain map is linear in every degree",
			"∀k:num. "+
				"    module_homomorphism( "+
				"        R,complex_module(«sourceComplex»,k),complex_module(«targetComplex»,k),«coefficientCochainMap»( "+
				"            k))",
			By(hs[2], cochain_complex.CochainMapDef.At(R, Q, T, f)))
		composite := b.Have(
			"insertion followed by the cochain map is linear",
			"module_homomorphism( "+
				"    R,«sourceLevel»(n),complex_module(«targetComplex»,n),«coefficientCochainMap»(n) ∘ «fromLevel»)",
			By(sourceInclude, degreewise.At(n), module_homomorphism.HomCompose.At(R, V, Qn, Tn, i, gn)))
		coe := b.TermAs[Fun[treeClass, targetCochainTreeFamily]]("«coefficientCochainMap»(n) ∘ «fromLevel»")
		composed := b.Have(
			"evaluating the linear cochain map is linear",
			"module_homomorphism( "+
				"    R,«sourceLevel»(n),«targetLevel»(n),«readTargetLevel» ∘ («coefficientCochainMap»(n) ∘ «fromLevel»))",
			By(composite, targetEvaluate, module_homomorphism.HomCompose.At(R, V, Tn, W, coe, e)))
		compositeLaw := b.Have(
			"degree evaluation of the cochain map is the class map",
			"«readTargetLevel» ∘ («coefficientCochainMap»(n) ∘ «fromLevel»)=«mapLevel»",
			Simp(Fwd(functions.ComposeApply)),
			Basic())
		linear := b.Have(
			"the induced map on classes is a composite of three linear maps",
			"module_homomorphism(R,«sourceLevel»(n),«targetLevel»(n),«mapLevel»)",
			By(composed, compositeLaw))
		evaluates := b.Have(
			"evaluating the cochain map reads only the class at its degree",
			"∀γ:(num→set(prod(num,num→prod(I,Z))→prod(A,prod(Z,D)))). "+
				"    «readTargetLevel»(«coefficientCochainMap»(n,γ))=«mapLevel»(γ(n))",
			Simp(Fwd(GodementComplexMapDef)),
			Basic())
		b.Show(
			"assemble the class map and comparison with cochains",
			By(linear, evaluates))
	}),
})}

// godementCoefficientNaturality makes the degreewise coefficient homomorphisms a map of presheaves.
var godementCoefficientNaturality = godementCoefficientNaturalityThm{family.Add(registry.ProofEntry{
	Name: "godementCoefficientNaturality",
	Key:  "prop_7e0c5700b36ea627",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A,M). " +
			"∀X:set(I). " +
			"∀P:(I→A→set(Z)). " +
			"∀a:(I→M→Z→Z). " +
			"∀F:(A→module_ops(B,D)). " +
			"∀res:(M→D→D). " +
			"∀G:(A→module_ops(B,E)). " +
			"∀res':(M→E→E). " +
			"∀φ:(A→D→E). " +
			"∀J:(A→set(set(M))). " +
			"∀n:num.",
		Hypotheses: []string{
			"category(C)", "«sitePoints»",
			"module_site_presheaf(R,C,F,res)", "module_site_presheaf(R,C,G,res')",
			"site_sheaf_map(R,C,F,res,G,res',φ)",
			"module_site_presheaf(R,C,«sourceTerms»,«godementRestriction»(n))",
			"module_site_presheaf(R,C,«targetTerms»,«targetRestrictions»)",
			"∀W:A. " +
				"    W∈C.objects ⇒ module_homomorphism(R,«sourceTerms»(W),«targetTerms»(W),«coefficientOnTerm»(W))",
		},
		Conclusion: "site_sheaf_map( " +
			"    R,C,«sourceTerms»,«godementRestriction»(n),«targetTerms»,«targetRestrictions»,«coefficientOnTerm»)",
		Abbrev: Abbrev{
			{Name: "sourceTerms", Text: "λW:A. godement_module(R,C,X,P,a,F,res,n,W)"},
			{Name: "targetTerms", Text: "λW:A. godement_module(R,C,X,P,a,G,res',n,W)"},
			{Name: "targetRestrictions", Text: "godement_restriction(R,C,X,P,a,G,res',n)"},
			{Name: "packSourceTerm", Text: "λW:A. λs:set(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). λk:num. " +
				"    COND(k=n,s,godement_module(R,C,X,P,a,F,res,k,W).zero)"},
			{Name: "coefficientOnTerm", Text: "λW:A. λs:set(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"    godement_complex_map(R,C,X,P,a,G,res',W,φ,«packSourceTerm»(W,s),n)"},
			{Name: "targetClass", Text: "godement_class(R,C,X,P,a,G,res',n)"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		X *Expr[Set[I]],
		P *Expr[Fun3[I, A, Z, Bool]],
		a *Expr[Fun3[I, M, Z, Z]],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		G *Arrow[A, ModuleOps[B, E]],
		resPrime *Arrow2[M, E, E],
		φ *Arrow2[A, D, E],
		J *Arrow2[A, Set[M], Bool],
		n *Expr[Nat],
		h Fact,
	) {
		hs := b.Conjuncts(
			h,
			"the category",
			"each member of the family is a point",
			"the source coefficient presheaf",
			"the target coefficient presheaf",
			"the original coefficient map",
			"the source term presheaf",
			"the target term presheaf",
			"the linear maps of terms")
		source := b.TermAs[Fun[A, ModuleOps[B, treeClass]]]("«sourceTerms»")
		target := b.TermAs[Fun[A, ModuleOps[B, targetTreeClass]]]("«targetTerms»")
		sourceRes := b.TermAs[Fun2[M, treeClass, treeClass]]("«godementRestriction»(n)")
		targetRes := b.TermAs[Fun2[M, targetTreeClass, targetTreeClass]]("«targetRestrictions»")
		coefficient := b.TermAs[Fun2[A, treeClass, targetTreeClass]]("«coefficientOnTerm»")
		cat := hs[0]
		sourceDef := site.ModuleSitePresheafDef.At(R, C, source, sourceRes)
		targetDef := site.ModuleSitePresheafDef.At(R, C, target, targetRes)
		squares := b.Have(
			"the coefficient maps commute with restriction",
			Statement{
				Binders: "∀f:M. ∀σ:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))).",
				Hypotheses: []string{
					"f ∈ C.morphisms",
					"σ ∈ «sourceTerms»(C.target(f)).carrier",
				},
				Conclusion: "«targetRestrictions»(f, «coefficientOnTerm»(C.target(f), σ)) = " +
					"«coefficientOnTerm»(C.source(f), «godementRestriction»(n, f, σ))",
			},
			Derive(func(c *Argument) {
				f := c.FixAs[M]("f")
				σ := c.FixAs[treeClass]("σ")
				given := c.Conjuncts(
					c.Assume(),
					"the site morphism",
					"the original term section")
				V := c.TermAs[A]("C.target(f)")
				U := c.TermAs[A]("C.source(f)")
				ends := c.Have(
					"the source and target are objects",
					"C.source(f)∈C.objects ∧ C.target(f)∈C.objects",
					By(given[0], category.MorphismEnds.Read(cat).AsFact().At(f)))
				sourceOn := c.Have(
					"the source term over the source object is a module",
					"module_on(R,«sourceTerms»(C.source(f)))",
					By(ends, hs[5], sourceDef))
				targetOn := c.Have(
					"both target terms are modules",
					"module_on(R,«targetTerms»(C.source(f))) ∧ module_on(R,«targetTerms»(C.target(f)))",
					By(ends, hs[6], targetDef))
				τ, rep := c.ObtainAs[germTree](
					"choose a tree representing the original section",
					"∃τ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). "+
						"    τ∈godement_trees(C,X,P,F,n,C.target(f)) ∧ σ=«godementClass»(n, C.target(f),τ)",
					By(given[1], At(godement_trees.GodementClassRepresentatives, R, C, X, P, a, F, res, n, V)))
				member := c.Have(
					"the chosen tree lies in the original class",
					"τ∈σ",
					By(
						Normalized,
						rep,
						hs[1],
						hs[2],
						At(godement_trees.GodementTreeOwnClass, R, C, J, X, P, a, F, res, n, V, τ)))
				restricted := c.TermAs[treeClass]("«godementRestriction»(n, f,σ)")
				mapValue := c.TermAs[targetTreeClass]("«coefficientOnTerm»(C.target(f),σ)")
				pulled := c.TermAs[germTree]("godement_tree_pull(a,f,τ)")
				mapped := c.TermAs[targetGermTree]("«treeImage»(τ)")
				pullTree := c.Have(
					"the pulled tree is valid over the source",
					"godement_tree_pull(a,f,τ)∈godement_trees(C,X,P,F,n,C.source(f))",
					By(
						rep,
						hs[0],
						hs[1],
						given[0],
						site.CoverageCategory.At(C, J),
						At(godement_trees.GodementPullTrees, C, J, X, P, a, F, n, f, τ)))
				mapTree := c.Have(
					"applying the coefficient map gives a valid tree over the target",
					"«treeImage»(τ)∈godement_trees(C,X,P,G,n,C.target(f))",
					By(rep, hs[4], At(GodementCoefficientTree, R, C, X, P, F, res, G, resPrime, φ, n, V, τ)))
				srcRestrictionLinear := c.Have(
					"restriction in the source term is linear",
					"module_homomorphism( "+
						"    R,«sourceTerms»(C.target(f)),«sourceTerms»(C.source(f)),«godementRestriction»(n, f))",
					By(given[0], hs[5], sourceDef))
				dstRestrictionLinear := c.Have(
					"restriction in the target term is linear",
					"module_homomorphism( "+
						"    R,«targetTerms»(C.target(f)),«targetTerms»(C.source(f)),«targetRestrictions»(f))",
					By(given[0], hs[6], targetDef))
				mapAtSource := c.Have(
					"the coefficient map at the source object is linear",
					"module_homomorphism( "+
						"    R,«sourceTerms»(C.source(f)),«targetTerms»(C.source(f)),«coefficientOnTerm»(C.source(f)))",
					By(ends, hs[7].At(U)))
				mapAtTarget := c.Have(
					"the coefficient map at the target object is linear",
					"module_homomorphism( "+
						"    R,«sourceTerms»(C.target(f)),«targetTerms»(C.target(f)),«coefficientOnTerm»(C.target(f)))",
					By(ends, hs[7].At(V)))
				pullIn := c.Have(
					"the restriction is in its carrier",
					"«godementRestriction»(n, f,σ)∈«sourceTerms»(C.source(f)).carrier",
					By(given[1], module_homomorphism.HomIn.Read(srcRestrictionLinear).AsFact().At(σ)))
				mapIn := c.Have(
					"the mapped class is in its carrier",
					"«coefficientOnTerm»(C.target(f),σ)∈«targetTerms»(C.target(f)).carrier",
					By(given[1], module_homomorphism.HomIn.Read(mapAtTarget).AsFact().At(σ)))
				pullMapIn := c.Have(
					"restricting the mapped class stays in the carrier",
					"«targetRestrictions»(f,«coefficientOnTerm»(C.target(f),σ))∈«targetTerms»(C.source(f)).carrier",
					By(mapIn, module_homomorphism.HomIn.Read(dstRestrictionLinear).AsFact().At(mapValue)))
				mapPullIn := c.Have(
					"mapping the restricted class stays in the carrier",
					"«coefficientOnTerm»(C.source(f),«godementRestriction»(n, f,σ))∈«targetTerms»(C.source(f)).carrier",
					By(pullIn, module_homomorphism.HomIn.Read(mapAtSource).AsFact().At(restricted)))
				first := c.Have(
					"restrict by pulling the original tree",
					"«godementRestriction»(n, f,σ)=«godementClass»(n, C.source(f),godement_tree_pull(a,f,τ))",
					By(
						hs[0],
						hs[1],
						given[0],
						member,
						rep,
						sourceOn,
						pullIn,
						site.CoverageCategory.At(C, J),
						At(godement_trees.GodementRestrictionClass, R, C, J, X, P, a, F, res, n, f, σ, τ)))
				second := c.Have(
					"map by applying the coefficient morphism to the original tree",
					"«coefficientOnTerm»(C.target(f),σ)=«targetClass»(C.target(f),«treeImage»(τ))",
					By(
						hs[4],
						given[1],
						member,
						targetOn,
						mapIn,
						At(GodementCoefficientClass, R, C, X, P, a, F, res, G, resPrime, φ, n, V, σ, τ)))
				pullMember := c.Have(
					"the pulled tree represents the restriction",
					"godement_tree_pull(a,f,τ)∈«godementRestriction»(n, f,σ)",
					By(
						first,
						hs[1],
						hs[2],
						pullTree,
						At(godement_trees.GodementTreeOwnClass, R, C, J, X, P, a, F, res, n, U, pulled)))
				mapMember := c.Have(
					"the mapped tree represents the image",
					"«treeImage»(τ)∈«coefficientOnTerm»(C.target(f),σ)",
					By(
						second,
						hs[1],
						hs[3],
						mapTree,
						At(godement_trees.GodementTreeOwnClass, R, C, J, X, P, a, G, resPrime, n, V, mapped)))
				left := c.Have(
					"map first and then read the pushed lift",
					"«targetRestrictions»(f,«coefficientOnTerm»(C.target(f),σ))=«targetClass»( "+
						"    C.source(f),godement_tree_pull(a,f,«treeImage»(τ)))",
					By(
						hs[0],
						hs[1],
						given[0],
						mapMember,
						mapTree,
						targetOn,
						pullMapIn,
						site.CoverageCategory.At(C, J),
						At(godement_trees.GodementRestrictionClass, R, C, J, X, P, a, G, resPrime, n, f, mapValue, mapped)))
				right := c.Have(
					"read the pushed lift first and then map its sections",
					"«coefficientOnTerm»(C.source(f),«godementRestriction»(n, f,σ))=«targetClass»( "+
						"    C.source(f),«treeImage»(godement_tree_pull(a,f,τ)))",
					By(
						hs[4],
						pullIn,
						pullMember,
						targetOn,
						mapPullIn,
						At(GodementCoefficientClass, R, C, X, P, a, F, res, G, resPrime, φ, n, U, restricted, pulled)))
				commute := c.Have(
					"pulling a tree and mapping its sections commute",
					"godement_tree_pull(a,f,«treeImage»(τ))=«treeImage»(godement_tree_pull(a,f,τ))",
					Simp(Fwd(godement_trees.GodementTreePullDef)),
					Basic())
				c.Show(
					"the two orders represent the same class",
					By(left, right, commute))
			}))
		b.Show(
			"pointwise linearity and the restriction squares give a presheaf map",
			By(
				hs[7],
				squares,
				site.SiteSheafMapDef.At(R, C, source, sourceRes, target, targetRes, coefficient)))
	}),
})}

// GodementCoefficientResolution extracts the cochain-map and presheaf-map forms of the coefficient morphism.
var GodementCoefficientResolution = godementCoefficientResolutionThm{family.Add(registry.ProofEntry{
	Name: "GodementCoefficientResolution",
	Key:  "prop_e2a367d1f25dc21f",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A,M). " +
			"∀X:set(I). " +
			"∀P:(I→A→set(Z)). " +
			"∀a:(I→M→Z→Z). " +
			"∀F:(A→module_ops(B,D)). " +
			"∀res:(M→D→D). " +
			"∀G:(A→module_ops(B,E)). " +
			"∀res':(M→E→E). " +
			"∀φ:(A→D→E). " +
			"∀J:(A→set(set(M))). " +
			"∀n:num.",
		Hypotheses: []string{
			"coverage(C,J)", "«sitePoints»",
			"module_site_presheaf(R,C,F,res)", "module_site_presheaf(R,C,G,res')",
			"site_sheaf_map(R,C,F,res,G,res',φ)",
		},
		Conclusion: "module_site_sheaf(R,C,J,«sourceTerms»,«godementRestriction»(n)) ∧ " +
			"module_site_sheaf(R,C,J,«targetTerms»,«targetRestrictions») ∧ " +
			"(∀W:A. " +
			"    W∈C.objects ⇒ " +
			"    cochain_complex(R,«sourceComplexAt»(W)) ∧ " +
			"    cochain_complex(R,«targetComplexAt»(W)) ∧ " +
			"    cochain_map(R,«sourceComplexAt»(W),«targetComplexAt»(W),«coefficientCochainAt»(W))) ∧ " +
			"(∀W:A. " +
			"    W∈C.objects ⇒ " +
			"    module_homomorphism(R,«sourceTerms»(W),«targetTerms»(W),«coefficientOnTerm»(W)) ∧ " +
			"    (∀γ:(num→set(prod(num,num→prod(I,Z))→prod(A,prod(Z,D)))). " +
			"        «coefficientCochainAt»(W,n,γ,n)=«coefficientOnTerm»(W,γ(n)))) ∧ " +
			"site_sheaf_map( " +
			"    R,C,«sourceTerms»,«godementRestriction»(n),«targetTerms»,«targetRestrictions»,«coefficientOnTerm»)",
		Abbrev: Abbrev{
			{Name: "sourceTerms", Text: "λW:A. godement_module(R,C,X,P,a,F,res,n,W)"},
			{Name: "targetTerms", Text: "λW:A. godement_module(R,C,X,P,a,G,res',n,W)"},
			{Name: "targetRestrictions", Text: "godement_restriction(R,C,X,P,a,G,res',n)"},
			{Name: "packSourceTerm", Text: "λW:A. λs:set(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). λk:num. " +
				"    COND(k=n,s,godement_module(R,C,X,P,a,F,res,k,W).zero)"},
			{Name: "coefficientOnTerm", Text: "λW:A. λs:set(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"    godement_complex_map(R,C,X,P,a,G,res',W,φ,«packSourceTerm»(W,s),n)"},
			{Name: "targetClass", Text: "godement_class(R,C,X,P,a,G,res',n)"},
			{Name: "sourceComplexAt", Text: "godement_complex(R,C,X,P,a,F,res)"},
			{Name: "targetComplexAt", Text: "godement_complex(R,C,X,P,a,G,res')"},
			{Name: "coefficientCochainAt", Text: "λW:A. λk:num. godement_complex_map(R,C,X,P,a,G,res',W,φ)"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		X *Expr[Set[I]],
		P *Expr[Fun3[I, A, Z, Bool]],
		a *Expr[Fun3[I, M, Z, Z]],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		G *Arrow[A, ModuleOps[B, E]],
		resPrime *Arrow2[M, E, E],
		φ *Arrow2[A, D, E],
		J *Arrow2[A, Set[M], Bool],
		n *Expr[Nat],
		h Fact,
	) {
		hs := b.Conjuncts(
			h,
			"the coverage",
			"each index is a point",
			"the source presheaf",
			"the target presheaf",
			"the coefficient morphism")
		sourceTerms := b.TermAs[Fun[A, ModuleOps[B, treeClass]]]("«sourceTerms»")
		targetTerms := b.TermAs[Fun[A, ModuleOps[B, targetTreeClass]]]("«targetTerms»")
		sourceRestrictions := b.TermAs[Fun2[M, treeClass, treeClass]]("«godementRestriction»(n)")
		targetRestrictions := b.TermAs[Fun2[M, targetTreeClass, targetTreeClass]]("«targetRestrictions»")
		sourceSheaf := b.Have(
			"the source degree is a sheaf",
			"module_site_sheaf(R,C,J,«sourceTerms»,«godementRestriction»(n))",
			By(hs[0], hs[1], hs[2], At(godement_terms.GodementLevelsSheaves, R, C, J, X, P, a, F, res, n)))
		targetSheaf := b.Have(
			"the target degree is a sheaf",
			"module_site_sheaf(R,C,J,«targetTerms»,«targetRestrictions»)",
			By(hs[0], hs[1], hs[3], At(godement_terms.GodementLevelsSheaves, R, C, J, X, P, a, G, resPrime, n)))
		sourcePresheaf := b.Have(
			"the source degree is a presheaf",
			"module_site_presheaf(R,C,«sourceTerms»,«godementRestriction»(n))",
			By(sourceSheaf, site.ModuleSiteSheafDef.At(R, C, J, sourceTerms, sourceRestrictions)))
		targetPresheaf := b.Have(
			"the target degree is a presheaf",
			"module_site_presheaf(R,C,«targetTerms»,«targetRestrictions»)",
			By(targetSheaf, site.ModuleSiteSheafDef.At(R, C, J, targetTerms, targetRestrictions)))
		cochains := b.Have(
			"over each object the resolutions are complexes and the map is a cochain map",
			Statement{
				Binders: "∀W:A.",
				Hypotheses: []string{
					"W ∈ C.objects",
				},
				Conclusion: "cochain_complex(R, «sourceComplexAt»(W)) ∧ " +
					"cochain_complex(R, «targetComplexAt»(W)) ∧ " +
					"cochain_map(R, «sourceComplexAt»(W), «targetComplexAt»(W), «coefficientCochainAt»(W))",
			},
			Derive(func(c *Argument) {
				W := c.FixAs[A]("W")
				in := c.Assume()
				c.Show(
					"the resolutions are complexes and the coefficient map is a cochain map over W",
					By(
						hs[0],
						hs[1],
						hs[2],
						hs[3],
						hs[4],
						in,
						At(godement_complex.GodementComplexes, R, C, J, X, P, a, F, res, W),
						At(godement_complex.GodementComplexes, R, C, J, X, P, a, G, resPrime, W),
						At(GodementCoefficientMap, R, C, J, X, P, a, F, res, G, resPrime, φ, W)))
			}))
		degree := b.Have(
			"the term map is linear and is evaluation of the cochain map",
			Statement{
				Binders: "∀W:A.",
				Hypotheses: []string{
					"W ∈ C.objects",
				},
				Conclusion: "module_homomorphism(R, " +
					"    «sourceTerms»(W), " +
					"    «targetTerms»(W), " +
					"    «coefficientOnTerm»(W)) ∧ " +
					"(∀γ:(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). " +
					"    «coefficientCochainAt»(W, n, γ, n) = «coefficientOnTerm»(W, γ(n)))",
			},
			Derive(func(c *Argument) {
				W := c.FixAs[A]("W")
				in := c.Assume()
				c.Show(
					"use the active degree evaluation of the cochain map",
					By(
						in,
						cochains.At(W),
						sourcePresheaf,
						targetPresheaf,
						site.ModuleSitePresheafDef.At(R, C, sourceTerms, sourceRestrictions),
						site.ModuleSitePresheafDef.At(R, C, targetTerms, targetRestrictions),
						At(godementCoefficientDegree, R, C, X, P, a, F, res, G, resPrime, φ, n, W)))
			}))
		linear := b.Have(
			"the maps of terms are linear over all objects",
			Statement{
				Binders: "∀W:A.",
				Hypotheses: []string{
					"W ∈ C.objects",
				},
				Conclusion: "module_homomorphism(R, «sourceTerms»(W), «targetTerms»(W), «coefficientOnTerm»(W))",
			},
			By(degree))
		siteCategory := b.Have(
			"the coverage has its category",
			"category(C)",
			By(hs[0], site.CoverageCategory.At(C, J)))
		points := hs[1]
		maps := b.Have(
			"the term maps commute with restriction",
			"site_sheaf_map( "+
				"    R,C,«sourceTerms»,«godementRestriction»(n),«targetTerms»,«targetRestrictions»,«coefficientOnTerm»)",
			By(
				siteCategory,
				points,
				hs[2],
				hs[3],
				hs[4],
				sourcePresheaf,
				targetPresheaf,
				linear,
				At(godementCoefficientNaturality, R, C, X, P, a, F, res, G, resPrime, φ, J, n)))
		b.Show(
			"assemble the cochain and degreewise presheaf maps",
			By(sourceSheaf, targetSheaf, cochains, degree, maps))
	}),
})}

type cochainTreeFamily = Fun[Nat, treeClass]

// godementCoefficientFromValues constructs the class map from a linear map of representative values.
var godementCoefficientFromValues = godementCoefficientFromValuesThm{family.Add(registry.ProofEntry{
	Name: "godementCoefficientFromValues",
	Key:  "prop_8a94504cf5f9fea6",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A,M). " +
			"∀X:set(I). " +
			"∀P:(I→A→set(Z)). " +
			"∀a:(I→M→Z→Z). " +
			"∀F:(A→module_ops(B,D)). " +
			"∀res:(M→D→D). " +
			"∀G:(A→module_ops(B,E)). " +
			"∀res':(M→E→E). " +
			"∀φ:(A→D→E). " +
			"∀J:(A→set(set(M))). " +
			"∀n:num. " +
			"∀U:A. " +
			"∀P':module_ops(B,H). " +
			"∀Q':module_ops(B,C). " +
			"∀e:(set(prod(num,num→prod(I,Z))→prod(A,prod(Z,D)))→H). " +
			"∀f:(set(prod(num,num→prod(I,Z))→prod(A,prod(Z,E)))→C). " +
			"∀g:(H→C).",
		Hypotheses: []string{
			"«sitePoints»",
			"module_site_presheaf(R,C,F,res)",
			"site_sheaf_map(R,C,F,res,G,res',φ)",
			"module_isomorphism(R,«godementTerm»(n,U),P',e)",
			"module_isomorphism(R,«targetTerm»(n,U),Q',f)",
			"module_homomorphism(R,P',Q',g)",
			"∀σ:set(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"∀t:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"    σ∈«godementTerm»(n,U).carrier ∧ t∈σ ⇒ f(«imageClass»(n,U,t))=g(e(σ))",
		},
		Conclusion: "module_homomorphism(R,«godementTerm»(n,U),«targetTerm»(n,U),«classMap»(n,U)) ∧ " +
			"(∀σ:set(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
			"∀t:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
			"    σ∈«godementTerm»(n,U).carrier ∧ t∈σ ⇒ «classMap»(n,U,σ)=«imageClass»(n,U,t))",
		Abbrev: Abbrev{
			// A class σ sent to the union of the classes of its mapped representatives.
			{Name: "mappedUnion", Text: "λσ:set(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"    ⋃{«imageClass»(n,U,t):set(prod(num,num→prod(I,Z))→prod(A,prod(Z,E))) | " +
				"        t:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))) | " +
				"        t∈σ}"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		X *Expr[Set[I]],
		P *Expr[Fun3[I, A, Z, Bool]],
		a *Expr[Fun3[I, M, Z, Z]],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		G *Arrow[A, ModuleOps[B, E]],
		rp *Arrow2[M, E, E],
		φ *Arrow2[A, D, E],
		J *Arrow2[A, Set[M], Bool],
		n *Expr[Nat],
		U *Expr[A],
		P0 *Expr[ModuleOps[B, H]],
		Q *Expr[ModuleOps[B, C]],
		e *Arrow[treeClass, H],
		f *Arrow[targetTreeClass, C],
		g *Arrow[H, C],
		points, presheaf, coefficients, sourceIso, targetIso, valueLinear, valuesCommute Fact,
	) {
		represented := At(godement_trees.GodementClassRepresentatives, R, C, X, P, a, F, res, n, U)
		nonempty := b.Have(
			"each source class has a member",
			Statement{
				Binders: "∀σ:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))).",
				Hypotheses: []string{
					"σ ∈ «godementTerm»(n, U).carrier",
				},
				Conclusion: "∃t:(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). t ∈ σ",
			},
			Derive(func(c *Argument) {
				c.FixAs[treeClass]("σ")
				tau, rep := c.ObtainAs[germTree](
					"choose a tree generating the source class",
					"∃t:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). "+
						"    t∈godement_trees(C,X,P,F,n,U) ∧ σ=godement_class(R,C,X,P,a,F,res,n,U,t)",
					By(c.Assume(), represented))
				c.Take(tau)
				c.Show(
					"the chosen tree belongs to its own class",
					By(
						Normalized,
						points,
						presheaf,
						rep,
						At(godement_trees.GodementTreeOwnClass, R, C, J, X, P, a, F, res, n, U, tau)))
			}))
		commutes := b.Have(
			"mapping any representative gives a target class with the prescribed value",
			Statement{
				Binders: "∀σ:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). " +
					"∀t:(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))).",
				Hypotheses: []string{
					"σ ∈ «godementTerm»(n, U).carrier",
					"t ∈ σ",
				},
				Conclusion: "«imageClass»(n, U, t) ∈ «targetTerm»(n, U).carrier ∧ " +
					"f(«imageClass»(n, U, t)) = g(e(σ))",
			},
			Derive(func(c *Argument) {
				sigma, t := c.FixAs[treeClass]("σ"), c.FixAs[germTree]("t")
				in := c.Assume()
				valid := c.Have(
					"the source representative is a valid tree",
					"t∈godement_trees(C,X,P,F,n,U)",
					By(in, represented))
				mapped := c.Have(
					"its image is a valid tree over the target coefficients",
					"«treeImage»(t)∈godement_trees(C,X,P,G,n,U)",
					By(valid, coefficients, At(GodementCoefficientTree, R, C, X, P, F, res, G, rp, φ, n, U, t)))
				c.Show(
					"the mapped tree gives a carrier class and the value equation",
					By(
						in,
						mapped,
						valuesCommute.At(sigma, t),
						At(godement_trees.GodementClassRepresentatives, R, C, X, P, a, G, rp, n, U)))
			}))
		source := b.TermAs[ModuleOps[B, treeClass]]("«godementTerm»(n,U)")
		target := b.TermAs[ModuleOps[B, targetTreeClass]]("«targetTerm»(n,U)")
		mapClass := b.TermAs[Fun[germTree, targetTreeClass]]("«imageClass»(n,U)")
		sourceLinear := b.Have(
			"the source identification is linear",
			"module_homomorphism(R,«godementTerm»(n,U),P',e)",
			By(sourceIso, module_homomorphism.ModuleIsomorphismDef.At(R, source, P0, e)))
		composite := b.Have(
			"reading classes and applying the value map is linear",
			"module_homomorphism( "+
				"    R,«godementTerm»(n,U),Q',λσ:set(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). g(e(σ)))",
			By(
				sourceLinear,
				valueLinear,
				module_homomorphism.HomCompose.At(R, source, P0, Q, e, g),
				functions.ComposeApply))
		transport := b.Have(
			"the union of mapped classes is linear and reads any chosen representative",
			"module_homomorphism(R,«godementTerm»(n,U),«targetTerm»(n,U),«mappedUnion») ∧ "+
				"(∀σ:set(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). "+
				"∀t:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). "+
				"    σ∈«godementTerm»(n,U).carrier ∧ t∈σ ⇒ «mappedUnion»(σ)=«imageClass»(n,U,t))",
			By(
				targetIso,
				composite,
				nonempty,
				commutes,
				At(
					module_homomorphism.RepresentativeMapDescends,
					R,
					source,
					target,
					Q,
					mapClass,
					f,
					b.Term("λσ:set(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). g(e(σ))"))))
		formula := b.Have(
			"the union is the named map of degree terms",
			"«classMap»(n,U)=«mappedUnion»",
			Simp(Fwd(GodementComplexMapDef)),
			Basic())
		b.Show(
			"the named map inherits linearity and the representative formula",
			By(transport, formula))
	}),
})}

// GodementCoefficientLeafValues — in degree 0 the class map of φ, read in leaf coordinates, is the
// product of the stalk maps of φ: the leaf germs of the image of σ are those of σ, mapped.
var GodementCoefficientLeafValues = godementCoefficientLeafValuesThm{family.Add(registry.ProofEntry{
	Name: "GodementCoefficientLeafValues",
	Key:  "prop_c7bb519f8018800d",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A,M). " +
			"∀X:set(I). " +
			"∀P:(I→A→set(Z)). " +
			"∀a:(I→M→Z→Z). " +
			"∀F:(A→module_ops(B,D)). " +
			"∀res:(M→D→D). " +
			"∀G:(A→module_ops(B,E)). " +
			"∀res':(M→E→E). " +
			"∀φ:(A→D→E). " +
			"∀J:(A→set(set(M))). " +
			"∀U:A. " +
			"∀σ:set(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
			"∀τ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))).",
		Hypotheses: []string{
			"category(C)", "«sitePoints»",
			"module_site_presheaf(R,C,F,res)", "module_site_presheaf(R,C,G,res')",
			"site_sheaf_map(R,C,F,res,G,res',φ)",
			"U∈C.objects", "σ∈«godementTerm»(0, U).carrier", "τ∈σ",
		},
		Conclusion: "«targetLeafCoordinates»(U,«mappedLeafClass»)=«leafProductMap»( " +
			"    «sourceLeafCoordinates»(U,σ))",
		Abbrev: Abbrev{
			{Name: "sourceGermFactors", Text: "λq:prod(I,Z). site_stalk(C,P(fst(q)),a(fst(q)),F,res)"},
			{Name: "sourceFamilies", Text: "godement_sheaf(C,X,P,a,F,res)"},
			{Name: "sourceLeafGerm", Text: "λτ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). λq:prod(I,Z). " +
				"    site_germ( " +
				"        C,P(fst(q)),a(fst(q)),λW:A. F(W).carrier,res,fst(τ(«singlePath»(q))),fst(snd(τ(«singlePath»(q)))),snd(snd(τ(«singlePath»(q)))))"},
			{Name: "sourceLeafCoordinates", Text: "λW:A. " +
				"λσ:set(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"λq:prod(I,Z). " +
				"    COND( " +
				"        q∈godement_lifts(X,P,W),⋃{«sourceLeafGerm»(τ,q):set(prod(A,prod(Z,D))) | τ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))) | τ∈σ},«sourceGermFactors»( " +
				"            q).zero)"},
			{Name: "targetGermFactors", Text: "λq:prod(I,Z). site_stalk(C,P(fst(q)),a(fst(q)),G,res')"},
			{Name: "targetFamilies", Text: "godement_sheaf(C,X,P,a,G,res')"},
			{Name: "targetLeafGerm", Text: "λτ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,E))). λq:prod(I,Z). " +
				"    site_germ( " +
				"        C,P(fst(q)),a(fst(q)),λW:A. G(W).carrier,res',fst(τ(«singlePath»(q))),fst(snd(τ(«singlePath»(q)))),snd(snd(τ(«singlePath»(q)))))"},
			{Name: "targetLeafCoordinates", Text: "λW:A. " +
				"λσ:set(prod(num,num→prod(I,Z))→prod(A,prod(Z,E))). " +
				"λq:prod(I,Z). " +
				"    COND( " +
				"        q∈godement_lifts(X,P,W),⋃{«targetLeafGerm»(τ,q):set(prod(A,prod(Z,E))) | τ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,E))) | τ∈σ},«targetGermFactors»( " +
				"            q).zero)"},
			{Name: "coordinateStalkMap", Text: "λq:prod(I,Z). " +
				"    site_stalk_map(C,P(fst(q)),a(fst(q)),λW:A. G(W).carrier,res',φ)"},
			{Name: "leafProductMap", Text: "indexed_module_map( " +
				"    godement_lifts(X,P,U),«targetGermFactors»,«coordinateStalkMap»)"},
			{Name: "targetZeroTerm", Text: "godement_module(R,C,X,P,a,G,res',0,U)"},
			{Name: "mappedLeafClass", Text: "godement_class(R,C,X,P,a,G,res',0,U,«treeImage»(τ))"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		X *Expr[Set[I]],
		P *Expr[Fun3[I, A, Z, Bool]],
		a *Expr[Fun3[I, M, Z, Z]],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		G *Arrow[A, ModuleOps[B, E]],
		resPrime *Arrow2[M, E, E],
		φ *Arrow2[A, D, E],
		J *Arrow2[A, Set[M], Bool],
		U *Expr[A],
		σ *Expr[treeClass],
		τ *Expr[germTree],
		h Fact,
	) {
		hs := b.Conjuncts(
			h,
			"the category",
			"each index is a point",
			"the source presheaf",
			"the target presheaf",
			"the coefficient map",
			"the object",
			"the source class",
			"the chosen representative")
		zero := b.TermAs[Nat]("0")
		sourceTerm := b.TermAs[ModuleOps[B, treeClass]]("«godementTerm»(0, U)")
		targetTerm := b.TermAs[ModuleOps[B, targetTreeClass]]("«targetZeroTerm»")
		sourceProduct := b.TermAs[ModuleOps[B, germFamily]]("«sourceFamilies»(U)")
		targetProduct := b.TermAs[ModuleOps[B, targetGermFamily]]("«targetFamilies»(U)")
		sourceRead := b.TermAs[Fun[treeClass, germFamily]]("«sourceLeafCoordinates»(U)")
		targetRead := b.TermAs[Fun[targetTreeClass, targetGermFamily]]("«targetLeafCoordinates»(U)")
		mappedSection := b.TermAs[targetTreeClass]("«mappedLeafClass»")
		valid := b.Have(
			"the chosen representative is a valid tree",
			"τ∈godement_trees(C,X,P,F,0,U)",
			By(hs[6], hs[7], At(godement_trees.GodementClassRepresentatives, R, C, X, P, a, F, res, zero, U)))
		mappedTree := b.TermAs[targetGermTree]("«treeImage»(τ)")
		mapped := b.Have(
			"the mapped representative is a valid target tree",
			"«treeImage»(τ)∈godement_trees(C,X,P,G,0,U)",
			By(valid, hs[4], At(GodementCoefficientTree, R, C, X, P, F, res, G, resPrime, φ, zero, U, τ)))
		imageIn := b.Have(
			"the class of the mapped tree lies in the target carrier",
			"«mappedLeafClass»∈«targetZeroTerm».carrier",
			By(mapped, At(godement_trees.GodementClassRepresentatives, R, C, X, P, a, G, resPrime, zero, U)))
		member := b.Have(
			"the mapped tree belongs to its class",
			"«treeImage»(τ)∈«mappedLeafClass»",
			By(
				hs[1],
				hs[3],
				mapped,
				At(godement_trees.GodementTreeOwnClass, R, C, J, X, P, a, G, resPrime, zero, U, mappedTree)))
		sourceIn := b.Have(
			"the source class gives a family of germs",
			"«sourceLeafCoordinates»(U,σ)∈«sourceFamilies»(U).carrier",
			By(
				hs[0],
				hs[1],
				hs[2],
				hs[5],
				hs[6],
				At(godement_terms.GodementZeroIdentification, R, C, J, X, P, a, F, res, U),
				module_homomorphism.ModuleIsomorphismDef.At(R, sourceTerm, sourceProduct, sourceRead),
				module_homomorphism.HomIn.At(R, sourceTerm, sourceProduct, sourceRead, σ)))
		targetIn := b.Have(
			"the target class gives a family of germs",
			"«targetLeafCoordinates»(U,«mappedLeafClass»)∈«targetFamilies»(U).carrier",
			By(
				hs[0],
				hs[1],
				hs[3],
				hs[5],
				imageIn,
				At(godement_terms.GodementZeroIdentification, R, C, J, X, P, a, G, resPrime, U),
				module_homomorphism.ModuleIsomorphismDef.At(R, targetTerm, targetProduct, targetRead),
				module_homomorphism.HomIn.At(R, targetTerm, targetProduct, targetRead, mappedSection)))
		b.Do(Simp(Fwd(function_module.IndexedModuleMapDef)), Funext())
		q := b.FixAs[pointLift]("q")
		b.Cases(b.Term("q∈godement_lifts(X,P,U)"))
		b.When(
			"at an active lift use the germ of the mapped leaf",
			func(c *Argument, active Fact) {
				point := c.Have(
					"the index gives a site point",
					"site_point(C,J,P(fst(q)),a(fst(q)))",
					By(hs[1], active, At(godement_trees.GodementActiveLiftPoint, C, J, X, P, a, U, q)))
				sourceGermIn := c.Have(
					"the source coordinate is a stalk element",
					"«sourceLeafCoordinates»(U,σ,q)∈«sourceGermFactors»(q).carrier",
					By(
						sourceIn,
						active,
						At(
							godement_germ_families.GodementFamilyMembership,
							C,
							X,
							P,
							a,
							F,
							res,
							U,
							c.Term("«sourceLeafCoordinates»(U,σ)"))))
				targetGermIn := c.Have(
					"the target coordinate is a stalk element",
					"«targetLeafCoordinates»(U,«mappedLeafClass»,q)∈«targetGermFactors»(q).carrier",
					By(
						targetIn,
						active,
						At(
							godement_germ_families.GodementFamilyMembership,
							C,
							X,
							P,
							a,
							G,
							resPrime,
							U,
							c.Term("«targetLeafCoordinates»(U,«mappedLeafClass»)"))))
				src := c.Have(
					"read the source coordinate from its chosen leaf",
					"«sourceLeafCoordinates»(U,σ,q)=«sourceLeafGerm»(τ,q)",
					By(
						hs[1],
						hs[2],
						hs[6],
						hs[7],
						active,
						sourceGermIn,
						At(godement_germ_families.GodementReadLeaf, R, C, J, X, P, a, F, res, U, σ, τ, q)))
				dst := c.Have(
					"read the target coordinate from the mapped leaf",
					"«targetLeafCoordinates»(U,«mappedLeafClass»,q)=«targetLeafGerm»(«treeImage»(τ),q)",
					By(
						hs[1],
						hs[3],
						imageIn,
						member,
						active,
						targetGermIn,
						At(
							godement_germ_families.GodementReadLeaf,
							R,
							C,
							J,
							X,
							P,
							a,
							G,
							resPrime,
							U,
							mappedSection,
							mappedTree,
							q)))
				lawful := c.Have(
					"the chosen leaf is a lawful germ representative",
					"fst(τ(«singlePath»(q)))∈C.objects ∧ "+
						"fst(snd(τ(«singlePath»(q))))∈P(fst(q),fst(τ(«singlePath»(q)))) ∧ "+
						"snd(snd(τ(«singlePath»(q))))∈F(fst(τ(«singlePath»(q)))).carrier",
					By(valid, active, At(godement_trees.GodementDegreeZeroTrees, C, X, P, F, U, τ)))
				onGerm := c.Have(
					"the stalk map applies the coefficient map to the chosen leaf",
					"«coordinateStalkMap»(q,«sourceLeafGerm»(τ,q))=site_germ( "+
						"    C,P(fst(q)),a(fst(q)),λV:A. G(V).carrier,res',fst(τ(«singlePath»(q))), "+
						"    fst(snd(τ(«singlePath»(q)))),φ(fst(τ(«singlePath»(q))),snd(snd(τ(«singlePath»(q))))))",
					By(
						site_points.SitePointFiltering.Read(point),
						hs[2],
						hs[3],
						hs[4],
						lawful,
						At(
							site_points.StalkMapLinear,
							R,
							C,
							c.Term("P(fst(q))"),
							c.Term("a(fst(q))"),
							F,
							res,
							G,
							resPrime,
							φ)))
				mappedLeaf := c.Have(
					"the mapped tree has the same neighbourhood and lift with the mapped section",
					"«targetLeafGerm»(«treeImage»(τ),q)=site_germ( "+
						"    C,P(fst(q)),a(fst(q)),λV:A. G(V).carrier,res',fst(τ(«singlePath»(q))),fst(snd(τ(«singlePath»(q)))),φ(fst(τ(«singlePath»(q))),snd(snd(τ(«singlePath»(q))))))",
					Simp(Fwd(pairs.Fst), Fwd(pairs.Snd)),
					Basic())
				c.Show(
					"both coordinates equal the germ of the mapped section",
					By(active, src, dst, onGerm, mappedLeaf))
			})
		b.Otherwise(
			"outside the active lifts both sides are the prescribed zero",
			func(c *Argument, inactive Fact) {
				c.Show(
					"evaluate the inactive branches",
					By(inactive))
			})
	}),
})}

// godementCoefficientBase constructs the coefficient map in degree zero from the stalk maps on leaves.
var godementCoefficientBase = godementCoefficientBaseThm{family.Add(registry.ProofEntry{
	Name: "godementCoefficientBase",
	Key:  "prop_70724a5728b93721",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A,M). " +
			"∀X:set(I). " +
			"∀P:(I→A→set(Z)). " +
			"∀a:(I→M→Z→Z). " +
			"∀F:(A→module_ops(B,D)). " +
			"∀res:(M→D→D). " +
			"∀G:(A→module_ops(B,E)). " +
			"∀res':(M→E→E). " +
			"∀φ:(A→D→E). " +
			"∀J:(A→set(set(M))). " +
			"∀U:A.",
		Hypotheses: []string{
			"coverage(C,J)",
			"«sitePoints»",
			"module_site_presheaf(R,C,F,res)",
			"module_site_presheaf(R,C,G,res')",
			"site_sheaf_map(R,C,F,res,G,res',φ)",
			"U∈C.objects",
		},
		Conclusion: "module_homomorphism(R,«godementTerm»(0,U),«targetTerm»(0,U),«classMap»(0,U)) ∧ " +
			"(∀σ:set(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
			"∀t:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
			"    σ∈«godementTerm»(0,U).carrier ∧ t∈σ ⇒ «classMap»(0,U,σ)=«imageClass»(0,U,t))",
		Abbrev: Abbrev{
			{Name: "sourceGermFactors", Text: "λq:prod(I,Z). site_stalk(C,P(fst(q)),a(fst(q)),F,res)"},
			{Name: "sourceFamilies", Text: "godement_sheaf(C,X,P,a,F,res)"},
			{Name: "sourceLeafGerm", Text: "λτ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). λq:prod(I,Z). " +
				"    site_germ( " +
				"        C,P(fst(q)),a(fst(q)),λW:A. F(W).carrier,res,fst(τ(«singlePath»(q))),fst(snd(τ(«singlePath»(q)))),snd(snd(τ(«singlePath»(q)))))"},
			{Name: "sourceLeafCoordinates", Text: "λW:A. " +
				"λσ:set(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"λq:prod(I,Z). " +
				"    COND( " +
				"        q∈godement_lifts(X,P,W),⋃{«sourceLeafGerm»(τ,q):set(prod(A,prod(Z,D))) | τ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))) | τ∈σ},«sourceGermFactors»( " +
				"            q).zero)"},
			{Name: "targetGermFactors", Text: "λq:prod(I,Z). site_stalk(C,P(fst(q)),a(fst(q)),G,res')"},
			{Name: "targetFamilies", Text: "godement_sheaf(C,X,P,a,G,res')"},
			{Name: "targetLeafGerm", Text: "λτ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,E))). λq:prod(I,Z). " +
				"    site_germ( " +
				"        C,P(fst(q)),a(fst(q)),λW:A. G(W).carrier,res',fst(τ(«singlePath»(q))),fst(snd(τ(«singlePath»(q)))),snd(snd(τ(«singlePath»(q)))))"},
			{Name: "targetLeafCoordinates", Text: "λW:A. " +
				"λσ:set(prod(num,num→prod(I,Z))→prod(A,prod(Z,E))). " +
				"λq:prod(I,Z). " +
				"    COND( " +
				"        q∈godement_lifts(X,P,W),⋃{«targetLeafGerm»(τ,q):set(prod(A,prod(Z,E))) | τ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,E))) | τ∈σ},«targetGermFactors»( " +
				"            q).zero)"},
			{Name: "coordinateStalkMap", Text: "λq:prod(I,Z). " +
				"    site_stalk_map(C,P(fst(q)),a(fst(q)),λW:A. G(W).carrier,res',φ)"},
			{Name: "leafProductMap", Text: "indexed_module_map( " +
				"    godement_lifts(X,P,U),«targetGermFactors»,«coordinateStalkMap»)"},
			{Name: "sourceGermRestrictions", Text: "godement_sheaf_restriction(C,X,P,a,F,res)"},
			{Name: "targetGermRestrictions", Text: "godement_sheaf_restriction(C,X,P,a,G,res')"},
			{Name: "leafProductOn", Text: "λW:A. " +
				"    indexed_module_map(godement_lifts(X,P,W),«targetGermFactors»,«coordinateStalkMap»)"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		X *Expr[Set[I]],
		P *Expr[Fun3[I, A, Z, Bool]],
		a *Expr[Fun3[I, M, Z, Z]],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		G *Arrow[A, ModuleOps[B, E]],
		rp *Arrow2[M, E, E],
		φ *Arrow2[A, D, E],
		J *Arrow2[A, Set[M], Bool],
		U *Expr[A],
		coverage, points, sourcePresheaf, targetPresheaf, coefficients, object Fact,
	) {
		category := b.Have(
			"the site has its category",
			"category(C)",
			By(coverage, site.CoverageCategory.At(C, J)))
		source := b.Have(
			"the source leaf identification is a module isomorphism",
			"module_isomorphism(R,«godementTerm»(0,U),«sourceFamilies»(U),«sourceLeafCoordinates»(U))",
			By(
				category,
				points,
				sourcePresheaf,
				object,
				At(godement_terms.GodementZeroIdentification, R, C, J, X, P, a, F, res, U)))
		target := b.Have(
			"the target leaf identification is a module isomorphism",
			"module_isomorphism(R,«targetTerm»(0,U),«targetFamilies»(U),«targetLeafCoordinates»(U))",
			By(
				category,
				points,
				targetPresheaf,
				object,
				At(godement_terms.GodementZeroIdentification, R, C, J, X, P, a, G, rp, U)))
		product := b.Have(
			"the stalk maps give a map of the sheaves of families",
			"site_sheaf_map( "+
				"    R,C,«sourceFamilies»,«sourceGermRestrictions»,«targetFamilies»,«targetGermRestrictions»,«leafProductOn»)",
			By(
				coverage,
				points,
				sourcePresheaf,
				targetPresheaf,
				coefficients,
				At(godement_germ_families.GodementFamiliesMap, R, C, J, X, P, a, F, res, G, rp, φ)))
		laws := b.Conjuncts(
			b.Unfolded(product, site.SiteSheafMapDef),
			"the product stalk map is linear over each object",
			"the product stalk map is natural")
		linear := b.Have(
			"the product stalk map is linear at the object",
			"module_homomorphism(R,«sourceFamilies»(U),«targetFamilies»(U),«leafProductMap»)",
			By(object, laws[0].At(U)))
		values := b.Have(
			"mapping a leaf class agrees with mapping its family of germs",
			Statement{
				Binders: "∀σ:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). " +
					"∀t:(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))).",
				Hypotheses: []string{
					"σ ∈ «godementTerm»(0, U).carrier",
					"t ∈ σ",
				},
				Conclusion: "«targetLeafCoordinates»(U, «imageClass»(0, U, t)) = " +
					"«leafProductMap»(«sourceLeafCoordinates»(U, σ))",
			},
			Derive(func(c *Argument) {
				sigma, t := c.FixAs[treeClass]("σ"), c.FixAs[germTree]("t")
				c.Show(
					"read the germs of the source and the mapped representatives",
					By(
						category,
						points,
						sourcePresheaf,
						targetPresheaf,
						coefficients,
						object,
						c.Assume(),
						At(GodementCoefficientLeafValues, R, C, X, P, a, F, res, G, rp, φ, J, U, sigma, t)))
			}))
		b.Show(
			"transport the linear stalk map back to degree-zero classes",
			By(
				points,
				sourcePresheaf,
				coefficients,
				source,
				target,
				linear,
				values,
				At(
					godementCoefficientFromValues,
					R,
					C,
					X,
					P,
					a,
					F,
					res,
					G,
					rp,
					φ,
					J,
					b.Ctx().Nat(0),
					U,
					b.TermAs[ModuleOps[B, germFamily]]("«sourceFamilies»(U)"),
					b.TermAs[ModuleOps[B, targetGermFamily]]("«targetFamilies»(U)"),
					b.TermAs[Fun[treeClass, germFamily]]("«sourceLeafCoordinates»(U)"),
					b.TermAs[Fun[targetTreeClass, targetGermFamily]]("«targetLeafCoordinates»(U)"),
					b.TermAs[Fun[germFamily, targetGermFamily]]("«leafProductMap»"))))
	}),
})}

// godementCoefficientSubtreeValues — in degree n + 1 the class map of φ, read in subtree
// coordinates, is the product of the stalk maps of the class map of degree n.
var godementCoefficientSubtreeValues = godementCoefficientSubtreeValuesThm{family.Add(registry.ProofEntry{
	Name: "godementCoefficientSubtreeValues",
	Key:  "prop_730e43a19b4f66fb",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A,M). " +
			"∀X:set(I). " +
			"∀P:(I→A→set(Z)). " +
			"∀a:(I→M→Z→Z). " +
			"∀F:(A→module_ops(B,D)). " +
			"∀res:(M→D→D). " +
			"∀G:(A→module_ops(B,E)). " +
			"∀res':(M→E→E). " +
			"∀φ:(A→D→E). " +
			"∀J:(A→set(set(M))). " +
			"∀n:num. " +
			"∀U:A. " +
			"∀σ:set(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
			"∀τ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))).",
		Hypotheses: []string{
			"«sitePoints»",
			"module_site_presheaf(R,C,F,res)", "module_site_presheaf(R,C,G,res')",
			"site_sheaf_map(R,C,F,res,G,res',φ)",
			"module_site_presheaf(R,C,«godementTerm»(n),«godementRestriction»(n))",
			"module_site_presheaf(R,C,«targetTerms»,«targetRestrictions»)",
			"site_sheaf_map( " +
				"    R,C,«godementTerm»(n),«godementRestriction»(n),«targetTerms»,«targetRestrictions»,«coefficientOnTerm»)",
			"∀W:A. ∀t:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"    W∈C.objects ∧ t∈godement_trees(C,X,P,F,n,W) ⇒ " +
				"    «coefficientOnTerm»(W,godement_class(R,C,X,P,a,F,res,n,W,t))=godement_class( " +
				"        R,C,X,P,a,G,res',n,W,«treeImage»(t))",
			"module_isomorphism( " +
				"    R,«sourceNextTerm»(U),«sourcePreviousFamilies»(U),«sourceSubtreeCoordinates»(U))",
			"module_isomorphism( " +
				"    R,«targetNextTerm»(U),«targetPreviousFamilies»(U),«targetSubtreeCoordinates»(U))",
			"σ∈«sourceNextTerm»(U).carrier", "τ∈σ",
		},
		Conclusion: "«targetSubtreeCoordinates»(U,«mappedSuccessorClass»)=«subtreeProductMap»( " +
			"    «sourceSubtreeCoordinates»(U,σ))",
		Abbrev: Abbrev{
			{Name: "targetTerms", Text: "godement_module(R,C,X,P,a,G,res',n)"},
			{Name: "targetRestrictions", Text: "godement_restriction(R,C,X,P,a,G,res',n)"},
			{Name: "coefficientOnTerm", Text: "λW:A. λs:set(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"    godement_complex_map( " +
				"        R,C,X,P,a,G,res',W,φ,λk:num. COND(k=n,s,godement_module(R,C,X,P,a,F,res,k,W).zero),n)"},
			{Name: "sourceRootObject", Text: "λτ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). λq:prod(I,Z). " +
				"    fst(τ(«singlePath»(q)))"},
			{Name: "sourceRootLift", Text: "λτ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). λq:prod(I,Z). " +
				"    fst(snd(τ(«singlePath»(q))))"},
			{Name: "sourceTreeBelow", Text: "λτ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"λq:prod(I,Z). " +
				"λc:prod(num,num→prod(I,Z)). " +
				"    τ(«prependLift»(q,c))"},
			{Name: "sourceSubtreeClass", Text: "λτ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"λq:prod(I,Z). " +
				"    godement_class(R,C,X,P,a,F,res,n,«sourceRootObject»(τ,q),«sourceTreeBelow»(τ,q))"},
			{Name: "sourceRootStalks", Text: "λq:prod(I,Z). " +
				"    site_stalk(C,P(fst(q)),a(fst(q)),«godementTerm»(n),«godementRestriction»(n))"},
			{Name: "sourceSubtreeGerm", Text: "λτ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). λq:prod(I,Z). " +
				"    site_germ( " +
				"        C,P(fst(q)),a(fst(q)),λW:A. «godementTerm»(n, W).carrier,«godementRestriction»(n),«sourceRootObject»(τ,q),«sourceRootLift»(τ,q),«sourceSubtreeClass»(τ,q))"},
			{Name: "sourceSubtreeCoordinates", Text: "λW:A. " +
				"λσ:set(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"λq:prod(I,Z). " +
				"    COND( " +
				"        q∈godement_lifts(X,P,W),⋃{«sourceSubtreeGerm»(τ,q):set(prod(A,prod(Z,set(prod(num,num→prod(I,Z))→prod(A,prod(Z,D)))))) | τ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))) | τ∈σ},«sourceRootStalks»( " +
				"            q).zero)"},
			{Name: "sourcePreviousFamilies", Text: "godement_sheaf( " +
				"    C,X,P,a,«godementTerm»(n),«godementRestriction»(n))"},
			{Name: "sourceNextTerm", Text: "λW:A. godement_module(R,C,X,P,a,F,res,n+1,W)"},
			{Name: "targetRootObject", Text: "λτ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,E))). λq:prod(I,Z). " +
				"    fst(τ(«singlePath»(q)))"},
			{Name: "targetRootLift", Text: "λτ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,E))). λq:prod(I,Z). " +
				"    fst(snd(τ(«singlePath»(q))))"},
			{Name: "targetTreeBelow", Text: "λτ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,E))). " +
				"λq:prod(I,Z). " +
				"λc:prod(num,num→prod(I,Z)). " +
				"    τ(«prependLift»(q,c))"},
			{Name: "targetSubtreeClass", Text: "λτ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,E))). " +
				"λq:prod(I,Z). " +
				"    godement_class(R,C,X,P,a,G,res',n,«targetRootObject»(τ,q),«targetTreeBelow»(τ,q))"},
			{Name: "targetRootStalks", Text: "λq:prod(I,Z). " +
				"    site_stalk(C,P(fst(q)),a(fst(q)),«targetTerms»,«targetRestrictions»)"},
			{Name: "targetSubtreeGerm", Text: "λτ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,E))). λq:prod(I,Z). " +
				"    site_germ( " +
				"        C,P(fst(q)),a(fst(q)),λW:A. «targetTerms»(W).carrier,«targetRestrictions»,«targetRootObject»(τ,q),«targetRootLift»(τ,q),«targetSubtreeClass»(τ,q))"},
			{Name: "targetSubtreeCoordinates", Text: "λW:A. " +
				"λσ:set(prod(num,num→prod(I,Z))→prod(A,prod(Z,E))). " +
				"λq:prod(I,Z). " +
				"    COND( " +
				"        q∈godement_lifts(X,P,W),⋃{«targetSubtreeGerm»(τ,q):set(prod(A,prod(Z,set(prod(num,num→prod(I,Z))→prod(A,prod(Z,E)))))) | τ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,E))) | τ∈σ},«targetRootStalks»( " +
				"            q).zero)"},
			{Name: "targetPreviousFamilies", Text: "godement_sheaf( " +
				"    C,X,P,a,«targetTerms»,«targetRestrictions»)"},
			{Name: "targetNextTerm", Text: "λW:A. godement_module(R,C,X,P,a,G,res',n+1,W)"},
			{Name: "previousStalkMap", Text: "λq:prod(I,Z). " +
				"    site_stalk_map( " +
				"        C,P(fst(q)),a(fst(q)),λW:A. «targetTerms»(W).carrier,«targetRestrictions»,«coefficientOnTerm»)"},
			{Name: "subtreeProductMap", Text: "indexed_module_map( " +
				"    godement_lifts(X,P,U),«targetRootStalks»,«previousStalkMap»)"},
			{Name: "mappedSuccessorClass", Text: "godement_class(R,C,X,P,a,G,res',n+1,U,«treeImage»(τ))"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		X *Expr[Set[I]],
		P *Expr[Fun3[I, A, Z, Bool]],
		a *Expr[Fun3[I, M, Z, Z]],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		G *Arrow[A, ModuleOps[B, E]],
		resPrime *Arrow2[M, E, E],
		φ *Arrow2[A, D, E],
		J *Arrow2[A, Set[M], Bool],
		n *Expr[Nat],
		U *Expr[A],
		σ *Expr[treeClass],
		τ *Expr[germTree],
		h Fact,
	) {
		hs := b.Conjuncts(
			h,
			"each index is a point",
			"original source presheaf",
			"original target presheaf",
			"original coefficient map",
			"previous source presheaf",
			"previous target presheaf",
			"previous presheaf map",
			"the previous representative formula",
			"source coordinate isomorphism",
			"target coordinate isomorphism",
			"source class",
			"the chosen representative")
		next := b.TermAs[Nat]("n+1")
		sourceTerm := b.TermAs[ModuleOps[B, treeClass]]("«sourceNextTerm»(U)")
		targetTerm := b.TermAs[ModuleOps[B, targetTreeClass]]("«targetNextTerm»(U)")
		sourceProduct := b.TermAs[ModuleOps[B, sourceSubtreeFamily]]("«sourcePreviousFamilies»(U)")
		targetProduct := b.TermAs[ModuleOps[B, targetSubtreeFamily]]("«targetPreviousFamilies»(U)")
		sourceRead := b.TermAs[Fun[treeClass, sourceSubtreeFamily]]("«sourceSubtreeCoordinates»(U)")
		targetRead := b.TermAs[Fun[targetTreeClass, targetSubtreeFamily]]("«targetSubtreeCoordinates»(U)")
		continueSource := b.TermAs[Fun[A, ModuleOps[B, treeClass]]]("«godementTerm»(n)")
		continueTarget := b.TermAs[Fun[A, ModuleOps[B, targetTreeClass]]]("«targetTerms»")
		previousF := b.TermAs[Fun2[M, treeClass, treeClass]]("«godementRestriction»(n)")
		previousG := b.TermAs[Fun2[M, targetTreeClass, targetTreeClass]]("«targetRestrictions»")
		previousMap := b.TermAs[Fun2[A, treeClass, targetTreeClass]]("«coefficientOnTerm»")
		mappedSection := b.TermAs[targetTreeClass]("«mappedSuccessorClass»")
		original := b.Have(
			"the chosen representative is a valid successor tree",
			"τ∈godement_trees(C,X,P,F,n+1,U)",
			By(hs[10], hs[11], At(godement_trees.GodementClassRepresentatives, R, C, X, P, a, F, res, next, U)))
		mappedTree := b.TermAs[targetGermTree]("«treeImage»(τ)")
		mapped := b.Have(
			"the mapped representative is a valid successor tree",
			"«treeImage»(τ)∈godement_trees(C,X,P,G,n+1,U)",
			By(original, hs[3], At(GodementCoefficientTree, R, C, X, P, F, res, G, resPrime, φ, next, U, τ)))
		imageIn := b.Have(
			"the class of the mapped tree lies in the target carrier",
			"«mappedSuccessorClass»∈«targetNextTerm»(U).carrier",
			By(mapped, At(godement_trees.GodementClassRepresentatives, R, C, X, P, a, G, resPrime, next, U)))
		member := b.Have(
			"the mapped tree belongs to its class",
			"«treeImage»(τ)∈«mappedSuccessorClass»",
			By(
				hs[0],
				hs[2],
				mapped,
				At(godement_trees.GodementTreeOwnClass, R, C, J, X, P, a, G, resPrime, next, U, mappedTree)))
		sourceIn := b.Have(
			"the source class gives a family of subtree germs",
			"«sourceSubtreeCoordinates»(U,σ)∈«sourcePreviousFamilies»(U).carrier",
			By(
				hs[8],
				hs[10],
				module_homomorphism.ModuleIsomorphismDef.At(R, sourceTerm, sourceProduct, sourceRead),
				module_homomorphism.HomIn.At(R, sourceTerm, sourceProduct, sourceRead, σ)))
		targetIn := b.Have(
			"the target class gives a family of subtree germs",
			"«targetSubtreeCoordinates»(U,«mappedSuccessorClass»)∈«targetPreviousFamilies»(U).carrier",
			By(
				hs[9],
				imageIn,
				module_homomorphism.ModuleIsomorphismDef.At(R, targetTerm, targetProduct, targetRead),
				module_homomorphism.HomIn.At(R, targetTerm, targetProduct, targetRead, mappedSection)))
		b.Do(Simp(Fwd(function_module.IndexedModuleMapDef)), Funext())
		q := b.FixAs[pointLift]("q")
		b.Cases(b.Term("q∈godement_lifts(X,P,U)"))
		b.When(
			"at an active lift the germ is the germ of the mapped subtree",
			func(c *Argument, active Fact) {
				point := c.Have(
					"the active lift comes from a point",
					"site_point(C,J,P(fst(q)),a(fst(q)))",
					By(hs[0], active, At(godement_trees.GodementActiveLiftPoint, C, J, X, P, a, U, q)))
				sourceGermIn := c.Have(
					"the source coordinate lies in the stalk carrier",
					"«sourceSubtreeCoordinates»(U,σ,q)∈«sourceRootStalks»(q).carrier",
					By(
						sourceIn,
						active,
						At(
							godement_germ_families.GodementFamilyMembership,
							C,
							X,
							P,
							a,
							continueSource,
							previousF,
							U,
							c.Term("«sourceSubtreeCoordinates»(U,σ)"))))
				targetGermIn := c.Have(
					"the target coordinate lies in the stalk carrier",
					"«targetSubtreeCoordinates»(U,«mappedSuccessorClass»,q)∈«targetRootStalks»(q).carrier",
					By(
						targetIn,
						active,
						At(
							godement_germ_families.GodementFamilyMembership,
							C,
							X,
							P,
							a,
							continueTarget,
							previousG,
							U,
							c.Term("«targetSubtreeCoordinates»(U,«mappedSuccessorClass»)"))))
				src := c.Have(
					"read the source coordinate from the original representative",
					"«sourceSubtreeCoordinates»(U,σ,q)=«sourceSubtreeGerm»(τ,q)",
					By(
						hs[0],
						hs[4],
						hs[10],
						hs[11],
						active,
						sourceGermIn,
						At(godement_trees.GodementReadSubtree, R, C, J, X, P, a, F, res, n, U, σ, τ, q)))
				dst := c.Have(
					"read the target coordinate from the mapped representative",
					"«targetSubtreeCoordinates»(U,«mappedSuccessorClass»,q)=«targetSubtreeGerm»(«treeImage»(τ),q)",
					By(
						hs[0],
						hs[5],
						imageIn,
						member,
						active,
						targetGermIn,
						At(
							godement_trees.GodementReadSubtree,
							R,
							C,
							J,
							X,
							P,
							a,
							G,
							resPrime,
							n,
							U,
							mappedSection,
							mappedTree,
							q)))
				W := c.TermAs[A]("«sourceRootObject»(τ,q)")
				tree := c.TermAs[germTree]("«sourceTreeBelow»(τ,q)")
				valid := c.Have(
					"the original tree chooses a valid object, lift and subtree",
					"«sourceRootObject»(τ,q)∈C.objects ∧ "+
						"«sourceRootLift»(τ,q)∈P(fst(q),«sourceRootObject»(τ,q)) ∧ "+
						"«sourceTreeBelow»(τ,q)∈godement_trees(C,X,P,F,n,«sourceRootObject»(τ,q))",
					By(original, active, At(godement_trees.GodementSuccessorTrees, C, X, P, F, n, U, τ)))
				subtreeIn := c.Have(
					"the subtree class is a section of the previous term",
					"«sourceSubtreeClass»(τ,q)∈«godementTerm»(n, «sourceRootObject»(τ,q)).carrier",
					By(valid, At(godement_trees.GodementClassRepresentatives, R, C, X, P, a, F, res, n, W)))
				subtreeMap := c.Have(
					"the previous degree map applies the coefficient map to the subtree",
					"«coefficientOnTerm»(«sourceRootObject»(τ,q),«sourceSubtreeClass»(τ,q))=godement_class( "+
						"    R,C,X,P,a,G,res',n,«sourceRootObject»(τ,q),«treeImage»(«sourceTreeBelow»(τ,q)))",
					By(valid, hs[7].At(W, tree)))
				subtreeCommutes := c.Have(
					"mapping a tree keeps its root data and maps its subtree",
					"«targetRootObject»(«treeImage»(τ),q)=«sourceRootObject»(τ,q) ∧ "+
						"«targetRootLift»(«treeImage»(τ),q)=«sourceRootLift»(τ,q) ∧ "+
						"«targetTreeBelow»(«treeImage»(τ),q)=«treeImage»(«sourceTreeBelow»(τ,q))",
					Simp(Fwd(pairs.Fst), Fwd(pairs.Snd)),
					Basic())
				mapStalk := c.Have(
					"the induced stalk map maps the representative section of the previous term",
					"«previousStalkMap»(q,«sourceSubtreeGerm»(τ,q))=site_germ( "+
						"    C,P(fst(q)),a(fst(q)),λV:A. «targetTerms»(V).carrier,«targetRestrictions», "+
						"    «sourceRootObject»(τ,q),«sourceRootLift»(τ,q),«coefficientOnTerm»( "+
						"        «sourceRootObject»(τ,q),«sourceSubtreeClass»(τ,q)))",
					By(
						site_points.SitePointFiltering.Read(point),
						hs[4],
						hs[5],
						hs[6],
						valid,
						subtreeIn,
						At(site_points.StalkMapLinear, R, C, c.Term("P(fst(q))"),
							c.Term("a(fst(q))"), continueSource, previousF, continueTarget, previousG, previousMap)))
				c.Show(
					"the coordinate germ of the mapped subtree is the image stalk germ",
					By(active, src, dst, mapStalk, subtreeCommutes, subtreeMap))
			})
		b.Otherwise(
			"at an inactive lift the zeros agree",
			func(c *Argument, inactive Fact) {
				c.Show(
					"the two normalized branches give the target zero",
					By(inactive))
			})
	}),
})}

// godementCoefficientSuccessor — when the class map of degree n is a map of presheaves sending
// the class of a tree to the class of its mapped tree, the class map of degree n + 1 is linear
// and does the same.
var godementCoefficientSuccessor = godementCoefficientSuccessorThm{family.Add(registry.ProofEntry{
	Name: "godementCoefficientSuccessor",
	Key:  "prop_fe28751c19d74b57",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A,M). " +
			"∀X:set(I). " +
			"∀P:(I→A→set(Z)). " +
			"∀a:(I→M→Z→Z). " +
			"∀F:(A→module_ops(B,D)). " +
			"∀res:(M→D→D). " +
			"∀G:(A→module_ops(B,E)). " +
			"∀res':(M→E→E). " +
			"∀φ:(A→D→E). " +
			"∀J:(A→set(set(M))). " +
			"∀n:num. " +
			"∀U:A.",
		Hypotheses: []string{
			"coverage(C,J)",
			"«sitePoints»",
			"module_site_presheaf(R,C,F,res)",
			"module_site_presheaf(R,C,G,res')",
			"site_sheaf_map(R,C,F,res,G,res',φ)",
			"U∈C.objects",
			"module_site_presheaf(R,C,«godementTerm»(n),«godementRestriction»(n))",
			"module_site_presheaf(R,C,«targetTerm»(n),«targetRestrictionAt»(n))",
			"site_sheaf_map( " +
				"    R,C,«godementTerm»(n),«godementRestriction»(n),«targetTerm»(n),«targetRestrictionAt»(n),«classMap»( " +
				"        n))",
			"∀W:A. ∀t:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"    W∈C.objects ∧ t∈godement_trees(C,X,P,F,n,W) ⇒ " +
				"    «classMap»(n,W,godement_class(R,C,X,P,a,F,res,n,W,t))=«imageClass»(n,W,t)",
		},
		Conclusion: "module_homomorphism(R,«godementTerm»(n+1,U),«targetTerm»(n+1,U),«classMap»(n+1,U)) ∧ " +
			"(∀σ:set(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
			"∀t:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
			"    σ∈«godementTerm»(n+1,U).carrier ∧ t∈σ ⇒ «classMap»(n+1,U,σ)=«imageClass»(n+1,U,t))",
		Abbrev: Abbrev{
			{Name: "targetRestrictionAt", Text: "godement_restriction(R,C,X,P,a,G,res')"},
			{Name: "targetTerms", Text: "godement_module(R,C,X,P,a,G,res',n)"},
			{Name: "targetRestrictions", Text: "godement_restriction(R,C,X,P,a,G,res',n)"},
			{Name: "coefficientOnTerm", Text: "λW:A. λs:set(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"    godement_complex_map( " +
				"        R,C,X,P,a,G,res',W,φ,λk:num. COND(k=n,s,godement_module(R,C,X,P,a,F,res,k,W).zero),n)"},
			{Name: "sourceRootObject", Text: "λτ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). λq:prod(I,Z). " +
				"    fst(τ(«singlePath»(q)))"},
			{Name: "sourceRootLift", Text: "λτ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). λq:prod(I,Z). " +
				"    fst(snd(τ(«singlePath»(q))))"},
			{Name: "sourceTreeBelow", Text: "λτ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"λq:prod(I,Z). " +
				"λc:prod(num,num→prod(I,Z)). " +
				"    τ(«prependLift»(q,c))"},
			{Name: "sourceSubtreeClass", Text: "λτ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"λq:prod(I,Z). " +
				"    godement_class(R,C,X,P,a,F,res,n,«sourceRootObject»(τ,q),«sourceTreeBelow»(τ,q))"},
			{Name: "sourceRootStalks", Text: "λq:prod(I,Z). " +
				"    site_stalk(C,P(fst(q)),a(fst(q)),«godementTerm»(n),«godementRestriction»(n))"},
			{Name: "sourceSubtreeGerm", Text: "λτ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). λq:prod(I,Z). " +
				"    site_germ( " +
				"        C,P(fst(q)),a(fst(q)),λW:A. «godementTerm»(n, W).carrier,«godementRestriction»(n),«sourceRootObject»(τ,q),«sourceRootLift»(τ,q),«sourceSubtreeClass»(τ,q))"},
			{Name: "sourceSubtreeCoordinates", Text: "λW:A. " +
				"λσ:set(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"λq:prod(I,Z). " +
				"    COND( " +
				"        q∈godement_lifts(X,P,W),⋃{«sourceSubtreeGerm»(τ,q):set(prod(A,prod(Z,set(prod(num,num→prod(I,Z))→prod(A,prod(Z,D)))))) | τ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))) | τ∈σ},«sourceRootStalks»( " +
				"            q).zero)"},
			{Name: "sourcePreviousFamilies", Text: "godement_sheaf( " +
				"    C,X,P,a,«godementTerm»(n),«godementRestriction»(n))"},
			{Name: "targetRootObject", Text: "λτ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,E))). λq:prod(I,Z). " +
				"    fst(τ(«singlePath»(q)))"},
			{Name: "targetRootLift", Text: "λτ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,E))). λq:prod(I,Z). " +
				"    fst(snd(τ(«singlePath»(q))))"},
			{Name: "targetTreeBelow", Text: "λτ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,E))). " +
				"λq:prod(I,Z). " +
				"λc:prod(num,num→prod(I,Z)). " +
				"    τ(«prependLift»(q,c))"},
			{Name: "targetSubtreeClass", Text: "λτ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,E))). " +
				"λq:prod(I,Z). " +
				"    godement_class(R,C,X,P,a,G,res',n,«targetRootObject»(τ,q),«targetTreeBelow»(τ,q))"},
			{Name: "targetRootStalks", Text: "λq:prod(I,Z). " +
				"    site_stalk(C,P(fst(q)),a(fst(q)),«targetTerms»,«targetRestrictions»)"},
			{Name: "targetSubtreeGerm", Text: "λτ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,E))). λq:prod(I,Z). " +
				"    site_germ( " +
				"        C,P(fst(q)),a(fst(q)),λW:A. «targetTerms»(W).carrier,«targetRestrictions»,«targetRootObject»(τ,q),«targetRootLift»(τ,q),«targetSubtreeClass»(τ,q))"},
			{Name: "targetSubtreeCoordinates", Text: "λW:A. " +
				"λσ:set(prod(num,num→prod(I,Z))→prod(A,prod(Z,E))). " +
				"λq:prod(I,Z). " +
				"    COND( " +
				"        q∈godement_lifts(X,P,W),⋃{«targetSubtreeGerm»(τ,q):set(prod(A,prod(Z,set(prod(num,num→prod(I,Z))→prod(A,prod(Z,E)))))) | τ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,E))) | τ∈σ},«targetRootStalks»( " +
				"            q).zero)"},
			{Name: "targetPreviousFamilies", Text: "godement_sheaf( " +
				"    C,X,P,a,«targetTerms»,«targetRestrictions»)"},
			{Name: "previousStalkMap", Text: "λq:prod(I,Z). " +
				"    site_stalk_map( " +
				"        C,P(fst(q)),a(fst(q)),λW:A. «targetTerms»(W).carrier,«targetRestrictions»,«coefficientOnTerm»)"},
			{Name: "subtreeProductMap", Text: "indexed_module_map( " +
				"    godement_lifts(X,P,U),«targetRootStalks»,«previousStalkMap»)"},
			{Name: "sourceFlatten", Text: "λt:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"λc:prod(num,num→prod(I,Z)). " +
				"    (fst(t(c)),fst(snd(t(c))),godement_class(R,C,X,P,a,F,res,n,fst(t(c)),«sourceTreeBelow»( " +
				"                t,snd(c,0))))"},
			{Name: "targetFlatten", Text: "λt:(prod(num,num→prod(I,Z))→prod(A,prod(Z,E))). " +
				"λc:prod(num,num→prod(I,Z)). " +
				"    (fst(t(c)),fst(snd(t(c))),godement_class(R,C,X,P,a,G,res',n,fst(t(c)),«targetTreeBelow»( " +
				"                t,snd(c,0))))"},
			{Name: "sourceFlattenGerm", Text: "λt:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). λq:prod(I,Z). " +
				"    site_germ( " +
				"        C,P(fst(q)),a(fst(q)),λW:A. «godementTerm»(n, W).carrier,«godementRestriction»(n),fst(«sourceFlatten»(t,«singlePath»(q))),fst(snd(«sourceFlatten»(t,«singlePath»(q)))),snd(snd(«sourceFlatten»(t,«singlePath»(q)))))"},
			{Name: "targetFlattenGerm", Text: "λt:(prod(num,num→prod(I,Z))→prod(A,prod(Z,E))). λq:prod(I,Z). " +
				"    site_germ( " +
				"        C,P(fst(q)),a(fst(q)),λW:A. «targetTerms»(W).carrier,«targetRestrictions»,fst(«targetFlatten»(t,«singlePath»(q))),fst(snd(«targetFlatten»(t,«singlePath»(q)))),snd(snd(«targetFlatten»(t,«singlePath»(q)))))"},
			{Name: "sourceRawRead", Text: "λW:A. " +
				"λσ:set(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"λq:prod(I,Z). " +
				"    COND( " +
				"        q∈godement_lifts(X,P,W),⋃{«sourceFlattenGerm»(t,q):set(prod(A,prod(Z,set(prod(num,num→prod(I,Z))→prod(A,prod(Z,D)))))) | t:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))) | t∈σ},«sourceRootStalks»( " +
				"            q).zero)"},
			{Name: "targetRawRead", Text: "λW:A. " +
				"λσ:set(prod(num,num→prod(I,Z))→prod(A,prod(Z,E))). " +
				"λq:prod(I,Z). " +
				"    COND( " +
				"        q∈godement_lifts(X,P,W),⋃{«targetFlattenGerm»(t,q):set(prod(A,prod(Z,set(prod(num,num→prod(I,Z))→prod(A,prod(Z,E)))))) | t:(prod(num,num→prod(I,Z))→prod(A,prod(Z,E))) | t∈σ},«targetRootStalks»( " +
				"            q).zero)"},
			{Name: "sourceSubtreeRestrictions", Text: "godement_sheaf_restriction( " +
				"    C,X,P,a,«godementTerm»(n),«godementRestriction»(n))"},
			{Name: "targetSubtreeRestrictions", Text: "godement_sheaf_restriction( " +
				"    C,X,P,a,«targetTerms»,«targetRestrictions»)"},
			{Name: "subtreeProductOn", Text: "λW:A. " +
				"    indexed_module_map(godement_lifts(X,P,W),«targetRootStalks»,«previousStalkMap»)"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		X *Expr[Set[I]],
		P *Expr[Fun3[I, A, Z, Bool]],
		a *Expr[Fun3[I, M, Z, Z]],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		G *Arrow[A, ModuleOps[B, E]],
		rp *Arrow2[M, E, E],
		φ *Arrow2[A, D, E],
		J *Arrow2[A, Set[M], Bool],
		n *Expr[Nat],
		U *Expr[A],
		given Fact,
	) {
		h := b.Conjuncts(
			given,
			"the coverage",
			"each index is a point",
			"the source presheaf",
			"the target presheaf",
			"the coefficient morphism",
			"the object",
			"the preceding source presheaf",
			"the preceding target presheaf",
			"the preceding term morphism",
			"the preceding representative formula")
		sourceRaw := b.Have(
			"the source flattening identifies all successor terms",
			Statement{
				Binders: "∀W:A.",
				Hypotheses: []string{
					"W ∈ C.objects",
				},
				Conclusion: "module_isomorphism(R, " +
					"    «godementTerm»(n + 1, W), " +
					"    «sourcePreviousFamilies»(W), " +
					"    «sourceRawRead»(W))",
			},
			By(
				h[0],
				h[1],
				h[2],
				At(godement_terms.GodementSuccessorSheafIdentification, R, C, J, X, P, a, F, res, n)))
		targetRaw := b.Have(
			"the target flattening identifies all successor terms",
			Statement{
				Binders: "∀W:A.",
				Hypotheses: []string{
					"W ∈ C.objects",
				},
				Conclusion: "module_isomorphism(R, " +
					"    «targetTerm»(n + 1, W), " +
					"    «targetPreviousFamilies»(W), " +
					"    «targetRawRead»(W))",
			},
			By(
				h[0],
				h[1],
				h[3],
				At(godement_terms.GodementSuccessorSheafIdentification, R, C, J, X, P, a, G, rp, n)))
		sourceForm := b.Have(
			"the source flattening reads each subtree root and its class",
			"«sourceRawRead»(U)=«sourceSubtreeCoordinates»(U)",
			Simp(Fwd(pairs.Fst), Fwd(pairs.Snd), Fwd(carrier.SingleEntry)),
			Basic())
		targetForm := b.Have(
			"the target flattening reads each subtree root and its class",
			"«targetRawRead»(U)=«targetSubtreeCoordinates»(U)",
			Simp(Fwd(pairs.Fst), Fwd(pairs.Snd), Fwd(carrier.SingleEntry)),
			Basic())
		source := b.Have(
			"the source subtree identification is a module isomorphism",
			"module_isomorphism( "+
				"    R,«godementTerm»(n+1,U),«sourcePreviousFamilies»(U),«sourceSubtreeCoordinates»(U))",
			By(h[5], sourceRaw.At(U), sourceForm))
		target := b.Have(
			"the target subtree identification is a module isomorphism",
			"module_isomorphism( "+
				"    R,«targetTerm»(n+1,U),«targetPreviousFamilies»(U),«targetSubtreeCoordinates»(U))",
			By(h[5], targetRaw.At(U), targetForm))
		Ls := b.TermAs[Fun[A, ModuleOps[B, treeClass]]]("«godementTerm»(n)")
		Lt := b.TermAs[Fun[A, ModuleOps[B, targetTreeClass]]]("«targetTerms»")
		rs := b.TermAs[Fun2[M, treeClass, treeClass]]("«godementRestriction»(n)")
		rt := b.TermAs[Fun2[M, targetTreeClass, targetTreeClass]]("«targetRestrictions»")
		prev := b.TermAs[Fun2[A, treeClass, targetTreeClass]]("«classMap»(n)")
		product := b.Have(
			"the preceding stalk maps give a map of subtree germ families",
			"site_sheaf_map( "+
				"    R,C,«sourcePreviousFamilies»,«sourceSubtreeRestrictions»,«targetPreviousFamilies»,«targetSubtreeRestrictions»,«subtreeProductOn»)",
			By(
				h[0],
				h[1],
				h[6],
				h[7],
				h[8],
				At(godement_germ_families.GodementFamiliesMap, R, C, J, X, P, a, Ls, rs, Lt, rt, prev)))
		laws := b.Conjuncts(
			b.Unfolded(product, site.SiteSheafMapDef),
			"product stalk maps are linear",
			"product stalk maps commute with restriction")
		linear := b.Have(
			"the product stalk map is linear over the object",
			"module_homomorphism( "+
				"    R,«sourcePreviousFamilies»(U),«targetPreviousFamilies»(U),«subtreeProductMap»)",
			By(h[5], laws[0].At(U)))
		values := b.Have(
			"the value of a mapped successor representative is the product of the preceding stalk maps",
			Statement{
				Binders: "∀σ:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). " +
					"∀t:(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))).",
				Hypotheses: []string{
					"σ ∈ «godementTerm»(n + 1, U).carrier",
					"t ∈ σ",
				},
				Conclusion: "«targetSubtreeCoordinates»(U, «imageClass»(n + 1, U, t)) = " +
					"«subtreeProductMap»(«sourceSubtreeCoordinates»(U, σ))",
			},
			Derive(func(c *Argument) {
				sigma, t := c.FixAs[treeClass]("σ"), c.FixAs[germTree]("t")
				c.Show(
					"read corresponding subtree families at their lifts",
					By(
						h[1],
						h[2],
						h[3],
						h[4],
						h[6],
						h[7],
						h[8],
						h[9],
						source,
						target,
						c.Assume(),
						At(godementCoefficientSubtreeValues, R, C, X, P, a, F, res, G, rp, φ, J, n, U, sigma, t)))
			}))
		b.Show(
			"transport the product map back to the successor classes",
			By(
				h[1],
				h[2],
				h[4],
				source,
				target,
				linear,
				values,
				At(
					godementCoefficientFromValues,
					R,
					C,
					X,
					P,
					a,
					F,
					res,
					G,
					rp,
					φ,
					J,
					b.TermAs[Nat]("n+1"),
					U,
					b.TermAs[ModuleOps[B, sourceSubtreeFamily]]("«sourcePreviousFamilies»(U)"),
					b.TermAs[ModuleOps[B, targetSubtreeFamily]]("«targetPreviousFamilies»(U)"),
					b.TermAs[Fun[treeClass, sourceSubtreeFamily]]("«sourceSubtreeCoordinates»(U)"),
					b.TermAs[Fun[targetTreeClass, targetSubtreeFamily]]("«targetSubtreeCoordinates»(U)"),
					b.TermAs[Fun[sourceSubtreeFamily, targetSubtreeFamily]]("«subtreeProductMap»"))))
	}),
})}

// godementCoefficientTerms — in every degree n the class map a map of presheaves φ induces is
// linear over each object, sends the class of a tree to the class of the tree with its sections
// mapped by φ, and is a map of presheaves.
var godementCoefficientTerms = godementCoefficientTermsThm{family.Add(registry.ProofEntry{
	Name: "godementCoefficientTerms",
	Key:  "prop_e496ba3b305649fd",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A,M). " +
			"∀X:set(I). " +
			"∀P:(I→A→set(Z)). " +
			"∀a:(I→M→Z→Z). " +
			"∀F:(A→module_ops(B,D)). " +
			"∀res:(M→D→D). " +
			"∀G:(A→module_ops(B,E)). " +
			"∀res':(M→E→E). " +
			"∀φ:(A→D→E). " +
			"∀J:(A→set(set(M))). " +
			"∀n:num.",
		Hypotheses: []string{
			"coverage(C,J)",
			"«sitePoints»",
			"module_site_presheaf(R,C,F,res)",
			"module_site_presheaf(R,C,G,res')",
			"site_sheaf_map(R,C,F,res,G,res',φ)",
		},
		Conclusion: "«termLaws»(n) ∧ «termMap»(n)",
		Abbrev: Abbrev{
			{Name: "targetRestrictionAt", Text: "godement_restriction(R,C,X,P,a,G,res')"},
			{Name: "termLaws", Text: "λk:num. ∀W:A. " +
				"    W∈C.objects ⇒ " +
				"    module_homomorphism(R,«godementTerm»(k,W),«targetTerm»(k,W),«classMap»(k,W)) ∧ " +
				"    (∀σ:set(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"    ∀t:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"        σ∈«godementTerm»(k,W).carrier ∧ t∈σ ⇒ «classMap»(k,W,σ)=«imageClass»(k,W,t))"},
			{Name: "termMap", Text: "λk:num. " +
				"    site_sheaf_map( " +
				"        R,C,«godementTerm»(k),«godementRestriction»(k),«targetTerm»(k),«targetRestrictionAt»(k),«classMap»( " +
				"            k))"},
			{Name: "termPresheaves", Text: "λk:num. " +
				"    module_site_presheaf(R,C,«godementTerm»(k),«godementRestriction»(k)) ∧ " +
				"    module_site_presheaf(R,C,«targetTerm»(k),«targetRestrictionAt»(k))"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		X *Expr[Set[I]],
		P *Expr[Fun3[I, A, Z, Bool]],
		a *Expr[Fun3[I, M, Z, Z]],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		G *Arrow[A, ModuleOps[B, E]],
		rp *Arrow2[M, E, E],
		φ *Arrow2[A, D, E],
		J *Arrow2[A, Set[M], Bool],
		given Fact,
	) {
		h := b.Conjuncts(
			given,
			"the coverage",
			"each index is a point",
			"the source presheaf",
			"the target presheaf",
			"the original coefficient morphism")
		presheaves := b.Have(
			"every term on each side is a module presheaf",
			"∀k:num. «termPresheaves»(k)",
			Derive(func(c *Argument) {
				k := c.FixAs[Nat]("k")
				left := c.Have(
					"the source term is a sheaf",
					"module_site_sheaf(R,C,J,«godementTerm»(k),«godementRestriction»(k))",
					By(h[0], h[1], h[2], At(godement_terms.GodementLevels, R, C, J, X, P, a, F, res, k)))
				right := c.Have(
					"the target term is a sheaf",
					"module_site_sheaf(R,C,J,«targetTerm»(k),«targetRestrictionAt»(k))",
					By(h[0], h[1], h[3], At(godement_terms.GodementLevels, R, C, J, X, P, a, G, rp, k)))
				c.Show(
					"each sheaf is a presheaf",
					By(
						left,
						right,
						site.ModuleSiteSheafDef.At(
							R,
							C,
							J,
							c.TermAs[Fun[A, ModuleOps[B, treeClass]]]("«godementTerm»(k)"),
							c.TermAs[Fun2[M, treeClass, treeClass]]("«godementRestriction»(k)")),
						site.ModuleSiteSheafDef.At(
							R,
							C,
							J,
							c.TermAs[Fun[A, ModuleOps[B, targetTreeClass]]]("«targetTerm»(k)"),
							c.TermAs[Fun2[M, targetTreeClass, targetTreeClass]]("«targetRestrictionAt»(k)"))))
			}))
		natural := b.Have(
			"in each degree, term maps that satisfy the term laws commute with restriction",
			"∀k:num. «termLaws»(k) ⇒ «termMap»(k)",
			Derive(func(c *Argument) {
				k := c.FixAs[Nat]("k")
				laws := c.Assume()
				hom := c.Have(
					"the term maps are linear over the objects",
					"∀W:A. W∈C.objects ⇒ module_homomorphism(R,«godementTerm»(k,W),«targetTerm»(k,W),«classMap»(k,W))",
					Derive(func(d *Argument) {
						W := d.FixAs[A]("W")
						d.Show(
							"use the linear part of the representative comparison",
							By(d.Assume(), laws.At(W)))
					}))
				c.Show(
					"the linear term maps commute with restriction",
					By(
						h[0],
						h[1],
						h[2],
						h[3],
						h[4],
						site.CoverageCategory.At(C, J),
						presheaves.At(k),
						hom,
						At(godementCoefficientNaturality, R, C, X, P, a, F, res, G, rp, φ, J, k)))
			}))
		zeroLaws := b.Have(
			"degree zero uses the stalk maps on leaf germs",
			"«termLaws»(0)",
			Derive(func(c *Argument) {
				W := c.FixAs[A]("W")
				c.Show(
					"construct the map of leaf families over the given object",
					By(
						h[0],
						h[1],
						h[2],
						h[3],
						h[4],
						c.Assume(),
						At(godementCoefficientBase, R, C, X, P, a, F, res, G, rp, φ, J, W)))
			}))
		n := b.FixAs[Nat]("n")
		b.Induct(n)
		b.Base(
			"the degree-zero maps are linear, natural and computed by representatives",
			func(c *Argument) {
				c.Do(SplitConj(
					Case(
						"degree zero reads the mapped representatives",
						By(zeroLaws)),
					Case(
						"the degree-zero maps commute with restriction",
						By(zeroLaws, natural.At(c.TermAs[Nat]("0"))))))
			})
		b.Step(
			"the next degree uses the preceding maps on subtree germs",
			func(c *Argument, ih Fact) {
				n := c.TermAs[Nat]("n")
				low := c.Conjuncts(
					ih,
					"the preceding term laws",
					"the preceding map of presheaves")
				representatives := c.Have(
					"the preceding coefficient map computes the class of every mapped tree",
					Statement{
						Binders: "∀W:A. ∀t:(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))).",
						Hypotheses: []string{
							"W ∈ C.objects",
							"t ∈ godement_trees(C, X, P, F, n, W)",
						},
						Conclusion: "«classMap»(n, W, godement_class(R, C, X, P, a, F, res, n, W, t)) = " +
							"«imageClass»(n, W, t)",
					},
					Derive(func(d *Argument) {
						W, t := d.FixAs[A]("W"), d.FixAs[germTree]("t")
						given := d.Conjuncts(
							d.Assume(),
							"the object",
							"the valid representative")
						carrier := d.Have(
							"the tree's class is in the source carrier and contains the tree",
							"godement_class(R,C,X,P,a,F,res,n,W,t)∈«godementTerm»(n,W).carrier ∧ "+
								"t∈godement_class(R,C,X,P,a,F,res,n,W,t)",
							By(
								given[1],
								h[1],
								h[2],
								At(godement_trees.GodementClassRepresentatives, R, C, X, P, a, F, res, n, W),
								At(godement_trees.GodementTreeOwnClass, R, C, J, X, P, a, F, res, n, W, t)))
						comparison := d.Simplified(GroupPremises(given[0], low[0].At(W)))
						formula := d.Conjuncts(
							comparison,
							"the preceding map is linear",
							"its representative formula")[1]
						d.Show(
							"read the map on the class of this tree",
							By(carrier, formula.At(d.TermAs[treeClass]("godement_class(R,C,X,P,a,F,res,n,W,t)"), t)))
					}))
				nextLaws := c.Have(
					"the successor term maps are linear and computed by representatives",
					"«termLaws»(n+1)",
					Derive(func(d *Argument) {
						W := d.FixAs[A]("W")
						d.Show(
							"construct the map of subtree germ families over the given object",
							By(
								h[0],
								h[1],
								h[2],
								h[3],
								h[4],
								d.Assume(),
								presheaves.At(n),
								low[1],
								representatives,
								At(godementCoefficientSuccessor, R, C, X, P, a, F, res, G, rp, φ, J, n, W)))
					}))
				nextNatural := c.Have(
					"the successor term maps commute with restriction",
					"«termMap»(n+1)",
					By(nextLaws, natural.At(c.TermAs[Nat]("n+1"))))
				c.Do(Simp(Fwd(nat_arith.Add1)))
				c.Do(SplitConj(
					Case(
						"the successor maps read the mapped representatives",
						By(nextLaws)),
					Case(
						"the successor maps commute with restriction",
						By(nextNatural))))
			})
	}),
})}

// GodementCoefficientTermAt evaluates the all-degree coefficient theorem at one object.
var GodementCoefficientTermAt = godementCoefficientTermAtThm{family.Add(registry.ProofEntry{
	Name: "GodementCoefficientTermAt",
	Key:  "prop_2f3d859dc57c797",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A,M). " +
			"∀X:set(I). " +
			"∀P:(I→A→set(Z)). " +
			"∀a:(I→M→Z→Z). " +
			"∀F:(A→module_ops(B,D)). " +
			"∀res:(M→D→D). " +
			"∀G:(A→module_ops(B,E)). " +
			"∀res':(M→E→E). " +
			"∀φ:(A→D→E). " +
			"∀J:(A→set(set(M))). " +
			"∀n:num. " +
			"∀U:A.",
		Hypotheses: []string{
			"coverage(C,J)",
			"«sitePoints»",
			"module_site_presheaf(R,C,F,res)",
			"module_site_presheaf(R,C,G,res')",
			"site_sheaf_map(R,C,F,res,G,res',φ)",
			"U∈C.objects",
		},
		Conclusion: "module_homomorphism(R,«godementTerm»(n,U),«targetTerm»(n,U),«classMap»(n,U)) ∧ " +
			"(∀σ:set(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
			"∀t:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
			"    σ∈«godementTerm»(n,U).carrier ∧ t∈σ ⇒ «classMap»(n,U,σ)=«imageClass»(n,U,t))",
		Abbrev: Abbrev{
			{Name: "targetRestrictionAt", Text: "godement_restriction(R,C,X,P,a,G,res')"},
			{Name: "termLaws", Text: "λk:num. ∀W:A. " +
				"    W∈C.objects ⇒ " +
				"    module_homomorphism(R,«godementTerm»(k,W),«targetTerm»(k,W),«classMap»(k,W)) ∧ " +
				"    (∀σ:set(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"    ∀t:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"        σ∈«godementTerm»(k,W).carrier ∧ t∈σ ⇒ «classMap»(k,W,σ)=«imageClass»(k,W,t))"},
			{Name: "termMap", Text: "λk:num. " +
				"    site_sheaf_map( " +
				"        R,C,«godementTerm»(k),«godementRestriction»(k),«targetTerm»(k),«targetRestrictionAt»(k),«classMap»( " +
				"            k))"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		X *Expr[Set[I]],
		P *Expr[Fun3[I, A, Z, Bool]],
		a *Expr[Fun3[I, M, Z, Z]],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		G *Arrow[A, ModuleOps[B, E]],
		rp *Arrow2[M, E, E],
		φ *Arrow2[A, D, E],
		J *Arrow2[A, Set[M], Bool],
		n *Expr[Nat],
		U *Expr[A],
		coverage, points, sourcePresheaf, targetPresheaf, coefficients, object Fact,
	) {
		laws := b.Have(
			"the degree has its term laws and its restriction naturality",
			"«termLaws»(n) ∧ «termMap»(n)",
			By(
				coverage,
				points,
				sourcePresheaf,
				targetPresheaf,
				coefficients,
				At(godementCoefficientTerms, R, C, X, P, a, F, res, G, rp, φ, J, n)))
		local := b.Conjuncts(
			laws,
			"the term law over the objects",
			"the map of term presheaves")[0]
		term := b.Simplified(GroupPremises(object, local.At(U)))
		b.Show(
			"the coefficient term laws hold over this object",
			By(term))
	}),
})}

// GodementCoefficientRead expresses the map on cochains using its individual term maps.
var GodementCoefficientRead = godementCoefficientReadThm{family.Add(registry.ProofEntry{
	Name: "GodementCoefficientRead",
	Key:  "prop_9d2d7136165a4c38",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A,M). " +
			"∀X:set(I). " +
			"∀P:(I→A→set(Z)). " +
			"∀a:(I→M→Z→Z). " +
			"∀F:(A→module_ops(B,D)). " +
			"∀res:(M→D→D). " +
			"∀G:(A→module_ops(B,E)). " +
			"∀res':(M→E→E). " +
			"∀φ:(A→D→E). " +
			"∀U:A.",
		Conclusion: "∀γ:(num→set(prod(num,num→prod(I,Z))→prod(A,prod(Z,D)))). ∀m:num. " +
			"    «coefficientCochain»(γ,m)=«classMap»(m,U,γ(m))",
		Abbrev: Abbrev{
			{Name: "coefficientCochain", Text: "godement_complex_map(R,C,X,P,a,G,res',U,φ)"},
		},
	}, func(b *Argument) {
		b.Show(
			"the coefficient map reads the input class in the same degree",
			Simp(Fwd(GodementComplexMapDef)),
			Basic())
	}),
})}

// godementCoefficientCofaceTree — mapping the sections of a tree commutes with each coface, up
// to the class: the class of the mapped coface is the class of the coface of the mapped tree.
var godementCoefficientCofaceTree = godementCoefficientCofaceTreeThm{family.Add(registry.ProofEntry{
	Name: "godementCoefficientCofaceTree",
	Key:  "prop_fe64b2b9da537a40",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A,M). " +
			"∀X:set(I). " +
			"∀P:(I→A→set(Z)). " +
			"∀a:(I→M→Z→Z). " +
			"∀F:(A→module_ops(B,D)). " +
			"∀res:(M→D→D). " +
			"∀G:(A→module_ops(B,E)). " +
			"∀res':(M→E→E). " +
			"∀φ:(A→D→E). " +
			"∀n j:num. " +
			"∀U:A. " +
			"∀t:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))).",
		Conclusion: "godement_class(R,C,X,P,a,G,res',n+1,U,«mappedCoface»)=godement_class( " +
			"    R,C,X,P,a,G,res',n+1,U,«cofaceMapped»)",
		Abbrev: Abbrev{
			{Name: "mappedCoface", Text: "«treeImage»(godement_coface(U,j,t))"},
			{Name: "cofaceMapped", Text: "godement_coface(U,j,«treeImage»(t))"},
			{Name: "branchAgreement", Text: "λc:prod(num,num→prod(I,Z)). " +
				"    fst(«mappedCoface»(c))=fst(«cofaceMapped»(c)) ∧ " +
				"    fst(snd(«mappedCoface»(c)))=fst(snd(«cofaceMapped»(c))) ∧ " +
				"    (fst(c)=n+1+1 ⇒ snd(snd(«mappedCoface»(c)))=snd(snd(«cofaceMapped»(c))))"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		X *Expr[Set[I]],
		P *Expr[Fun3[I, A, Z, Bool]],
		a *Expr[Fun3[I, M, Z, Z]],
		_ *Arrow[A, ModuleOps[B, D]],
		_ *Arrow2[M, D, D],
		G *Arrow[A, ModuleOps[B, E]],
		rp *Arrow2[M, E, E],
		_ *Arrow2[A, D, E],
		_ *Expr[Nat],
		_ *Expr[Nat],
		U *Expr[A],
		_ *Expr[germTree],
	) {
		agrees := b.Have(
			"the two trees choose the same neighbourhoods, lifts and leaf sections",
			"∀c:prod(num,num→prod(I,Z)). «branchAgreement»(c)",
			Derive(func(c *Argument) {
				c.FixAs[liftPath]("c")
				c.Cases(c.Term("fst(c)≤j"))
				c.When(
					"the path ends before the inserted level",
					func(d *Argument, before Fact) {
						d.Show(
							"both trees read the original entry and map its section",
							Simp(Fwd(godement_trees.GodementCofaceDef), Fwd(before), Fwd(pairs.Fst), Fwd(pairs.Snd)),
							Basic())
					})
				c.Otherwise(
					"the path reaches or passes the inserted level",
					func(d *Argument, past Fact) {
						d.Cases(d.Term("fst(c)=j+1"))
						d.When(
							"the path ends at the inserted level",
							func(e *Argument, ends Fact) {
								e.Cases(e.Term("j=0"))
								e.When(
									"the initial inserted level has no leaf section",
									func(f *Argument, first Fact) {
										nonleaf := f.Have(
											"this root is shorter than every full coface path",
											"0+1≠n+1+1",
											ByArith())
										pastZero := f.Have(
											"the root lies after the empty path",
											"¬(0+1≤0)",
											ByArith())
										f.Show(
											"the root has the same object and lift on both sides",
											Simp(
												Fwd(godement_trees.GodementCofaceDef),
												Fwd(past),
												Fwd(ends),
												Fwd(first),
												Fwd(pastZero),
												Fwd(nonleaf),
												Fwd(pairs.Fst),
												Fwd(pairs.Snd)),
											Basic())
									})
								e.Otherwise(
									"an inserted level after the root uses the preceding section",
									func(f *Argument, positive Fact) {
										pastInsert := f.Have(
											"the inserted level lies after the preceding bound",
											"¬(j+1≤j)",
											ByArith())
										f.Show(
											"both trees use the image of the section on the same preceding neighbourhood",
											Simp(
												Fwd(godement_trees.GodementCofaceDef),
												Fwd(past),
												Fwd(ends),
												Fwd(positive),
												Fwd(pastInsert),
												Fwd(pairs.Fst),
												Fwd(pairs.Snd)),
											Basic())
									})
							})
						d.Otherwise(
							"the path passes the insertion",
							func(e *Argument, after Fact) {
								e.Show(
									"both trees delete the same step and map the resulting section",
									Simp(Fwd(godement_trees.GodementCofaceDef), Fwd(past), Fwd(after), Fwd(pairs.Fst), Fwd(pairs.Snd)),
									Basic())
							})
					})
			}))
		b.Show(
			"the data that determine the two target classes agree",
			By(
				agrees,
				At(godement_trees.GodementClassLeafData, R, C, X, P, a, G, rp, b.TermAs[Nat]("n+1"), U,
					b.TermAs[targetGermTree]("«mappedCoface»"), b.TermAs[targetGermTree]("«cofaceMapped»"))))
	}),
})}

// godementCoefficientCofaceSquare — the class map of φ commutes with the coface j: on a class
// of degree n, the coface after the map is the map after the coface.
var godementCoefficientCofaceSquare = godementCoefficientCofaceSquareThm{family.Add(registry.ProofEntry{
	Name: "godementCoefficientCofaceSquare",
	Key:  "prop_7b16cf27dcef280f",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A,M). " +
			"∀X:set(I). " +
			"∀P:(I→A→set(Z)). " +
			"∀a:(I→M→Z→Z). " +
			"∀F:(A→module_ops(B,D)). " +
			"∀res:(M→D→D). " +
			"∀G:(A→module_ops(B,E)). " +
			"∀res':(M→E→E). " +
			"∀φ:(A→D→E). " +
			"∀J:(A→set(set(M))). " +
			"∀U:A. " +
			"∀n j:num. " +
			"∀γ:set(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))).",
		Hypotheses: []string{
			"coverage(C,J)",
			"«sitePoints»",
			"module_site_presheaf(R,C,F,res)",
			"module_site_presheaf(R,C,G,res')",
			"site_sheaf_map(R,C,F,res,G,res',φ)",
			"U∈C.objects",
			"j≤n+1",
			"γ∈«godementTerm»(n,U).carrier",
			"«srcCofaceRep»(n,j,U)",
			"«dstCofaceRep»(n,j,U)",
		},
		Conclusion: "«classMap»(n+1,U,«classCoface»(n,j,U,γ))=«dstCoface»(n,j,U,«classMap»(n,U,γ))",
		Abbrev: Abbrev{
			{Name: "dstClass", Text: "godement_class(R,C,X,P,a,G,res')"},
			{Name: "dstCoface", Text: "λk:num. " +
				"λj:num. " +
				"λU:A. " +
				"λγ:set(prod(num,num→prod(I,Z))→prod(A,prod(Z,E))). " +
				"    ⋃{«dstClass»(k+1,U,godement_coface(U,j,t)):set(prod(num,num→prod(I,Z))→prod(A,prod(Z,E))) | " +
				"        t:(prod(num,num→prod(I,Z))→prod(A,prod(Z,E))) | " +
				"        t∈γ}"},
			{Name: "srcCofaceRep", Text: "λk:num. " +
				"λj:num. " +
				"λU:A. " +
				"∀t:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"    t∈godement_trees(C,X,P,F,k,U) ⇒ " +
				"    «classCoface»(k,j,U,«godementClass»(k,U,t))=«godementClass»(k+1,U,godement_coface(U,j,t))"},
			{Name: "dstCofaceRep", Text: "λk:num. " +
				"λj:num. " +
				"λU:A. " +
				"∀t:(prod(num,num→prod(I,Z))→prod(A,prod(Z,E))). " +
				"    t∈godement_trees(C,X,P,G,k,U) ⇒ " +
				"    «dstCoface»(k,j,U,«dstClass»(k,U,t))=«dstClass»(k+1,U,godement_coface(U,j,t))"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		X *Expr[Set[I]],
		P *Expr[Fun3[I, A, Z, Bool]],
		a *Expr[Fun3[I, M, Z, Z]],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		G *Arrow[A, ModuleOps[B, E]],
		rp *Arrow2[M, E, E],
		φ *Arrow2[A, D, E],
		J *Arrow2[A, Set[M], Bool],
		U *Expr[A],
		n, j *Expr[Nat],
		γ *Expr[treeClass],
		coverage, points, sourcePresheaf, targetPresheaf, coefficients, object, bound, sourceClass, sourceCofaceRep, targetCofaceRep Fact,
	) {
		t, rep := b.ObtainAs[germTree](
			"choose a representative of the input class",
			"∃t:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). "+
				"    t∈godement_trees(C,X,P,F,n,U) ∧ γ=«godementClass»(n,U,t)",
			By(sourceClass, At(godement_trees.GodementClassRepresentatives, R, C, X, P, a, F, res, n, U)))
		member := b.Have(
			"the representative belongs to its class",
			"t∈γ",
			By(
				Normalized,
				rep,
				points,
				sourcePresheaf,
				At(godement_trees.GodementTreeOwnClass, R, C, J, X, P, a, F, res, n, U, t)))
		nxt := b.TermAs[Nat]("n+1")
		current := b.Have(
			"the coefficient term map reads the class of each transformed tree",
			"module_homomorphism(R,«godementTerm»(n,U),«targetTerm»(n,U),«classMap»(n,U)) ∧ "+
				"(∀σ:set(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). "+
				"∀t:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). "+
				"    σ∈«godementTerm»(n,U).carrier ∧ t∈σ ⇒ «classMap»(n,U,σ)=«imageClass»(n,U,t))",
			By(
				coverage,
				points,
				sourcePresheaf,
				targetPresheaf,
				coefficients,
				object,
				At(GodementCoefficientTermAt, R, C, X, P, a, F, res, G, rp, φ, J, n, U)))
		next := b.Have(
			"the successor coefficient term map reads the class of each transformed tree",
			"module_homomorphism(R,«godementTerm»(n+1,U),«targetTerm»(n+1,U),«classMap»(n+1,U)) ∧ "+
				"(∀σ:set(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). "+
				"∀t:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). "+
				"    σ∈«godementTerm»(n+1,U).carrier ∧ t∈σ ⇒ «classMap»(n+1,U,σ)=«imageClass»(n+1,U,t))",
			By(
				coverage,
				points,
				sourcePresheaf,
				targetPresheaf,
				coefficients,
				object,
				At(GodementCoefficientTermAt, R, C, X, P, a, F, res, G, rp, φ, J, nxt, U)))
		currentRead := b.Conjuncts(
			current,
			"the present map is linear",
			"its representative formula")[1]
		nextRead := b.Conjuncts(
			next,
			"the successor map is linear",
			"its representative formula")[1]
		srcValue := b.Have(
			"the source coface is represented by applying the coface to this tree",
			"«classCoface»(n,j,U,γ)=«godementClass»(n+1,U,godement_coface(U,j,t))",
			By(rep, sourceCofaceRep.At(t)))
		imageValue := b.Have(
			"the coefficient map on the source class is represented by the mapped tree",
			"«classMap»(n,U,γ)=«imageClass»(n,U,t)",
			By(sourceClass, member, currentRead.At(γ, t)))
		sFace := b.TermAs[germTree]("godement_coface(U,j,t)")
		sFaceClass := b.TermAs[treeClass]("«classCoface»(n,j,U,γ)")
		validCoface := b.Have(
			"the coface representative is valid in the next term",
			"godement_coface(U,j,t)∈godement_trees(C,X,P,F,n+1,U)",
			By(rep, object, bound, At(godement_trees.GodementCofaceTrees, C, X, P, F, U, n, j, t)))
		cofaceRep := b.Have(
			"the source coface class is in the next carrier and contains the representative",
			"«classCoface»(n,j,U,γ)∈«godementTerm»(n+1,U).carrier ∧ "+
				"godement_coface(U,j,t)∈«classCoface»(n,j,U,γ)",
			By(
				srcValue,
				validCoface,
				points,
				sourcePresheaf,
				At(godement_trees.GodementClassRepresentatives, R, C, X, P, a, F, res, nxt, U),
				At(godement_trees.GodementTreeOwnClass, R, C, J, X, P, a, F, res, nxt, U, sFace)))
		leftValue := b.Have(
			"the left side is the class of the coefficient image of the coface tree",
			"«classMap»(n+1,U,«classCoface»(n,j,U,γ))=«imageClass»(n+1,U,godement_coface(U,j,t))",
			By(cofaceRep, nextRead.At(sFaceClass, sFace)))
		validImage := b.Have(
			"the mapped tree is valid in the target module",
			"«treeImage»(t)∈godement_trees(C,X,P,G,n,U)",
			By(rep, coefficients, At(GodementCoefficientTree, R, C, X, P, F, res, G, rp, φ, n, U, t)))
		rightValue := b.Have(
			"the right side is the class of the coface of the coefficient image",
			"«dstCoface»(n,j,U,«classMap»(n,U,γ))=«dstClass»(n+1,U,godement_coface(U,j,«treeImage»(t)))",
			By(imageValue, validImage, targetCofaceRep.At(b.TermAs[targetGermTree]("«treeImage»(t)"))))
		b.Show(
			"mapping a coface or taking the coface of the mapped representative gives the same class",
			By(
				leftValue,
				rightValue,
				godementCoefficientCofaceTree.At(R, C, X, P, a, F, res, G, rp, φ, n, j, U, t)))
	}),
})}

// GodementClassCoefficientSquare reads the cochain map square on the active Godement classes.
var GodementClassCoefficientSquare = godementClassCoefficientSquareThm{family.Add(registry.ProofEntry{
	Name: "GodementClassCoefficientSquare",
	Key:  "prop_4674f13bf523c7b2",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A,M). " +
			"∀X:set(I). " +
			"∀P:(I→A→set(Z)). " +
			"∀a:(I→M→Z→Z). " +
			"∀F:(A→module_ops(B,D)). " +
			"∀res:(M→D→D). " +
			"∀G:(A→module_ops(B,E)). " +
			"∀res':(M→E→E). " +
			"∀φ:(A→D→E). " +
			"∀J:(A→set(set(M))). " +
			"∀n:num. " +
			"∀U:A. " +
			"∀σ:set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D)))).",
		Hypotheses: []string{
			"coverage(C,J)",
			"«sitePoints»",
			"module_site_presheaf(R,C,F,res)",
			"module_site_presheaf(R,C,G,res')",
			"site_sheaf_map(R,C,F,res,G,res',φ)",
			"U∈C.objects",
			"σ∈«godementTerm»(n, U).carrier",
		},
		Conclusion: "«termMap»(n+1,U,«godementDifferential»(n,U,σ))=«targetDiff»(n,U,«termMap»(n,U,σ))",
		Abbrev: Abbrev{
			{Name: "sourceComplexAt", Text: "godement_complex(R, C, X, P, a, F, res)"},
			{Name: "targetComplexAt", Text: "godement_complex(R, C, X, P, a, G, res')"},
			{Name: "coefficientCochainAt", Text: "λW:A. λk:num. " +
				"    godement_complex_map(R, C, X, P, a, G, res', W, φ)"},
			{Name: "packAt", Text: "λk:num. " +
				"λs:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). " +
				"λm:num. " +
				"    COND(m = k, s, «godementTerm»(m, U).zero)"},
			{Name: "termMap", Text: "λk:num. " +
				"λW:A. " +
				"λs:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). " +
				"    godement_complex_map(R, " +
				"        C, " +
				"        X, " +
				"        P, " +
				"        a, " +
				"        G, " +
				"        res', " +
				"        W, " +
				"        φ, " +
				"        λm:num. COND(m = k, s, «godementTerm»(m, W).zero), " +
				"        k)"},
			{Name: "targetDiff", Text: "godement_differential(R, C, X, P, a, G, res')"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		X *Expr[Set[I]],
		P *Expr[Fun3[I, A, Z, Bool]],
		a *Expr[Fun3[I, M, Z, Z]],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		G *Arrow[A, ModuleOps[B, E]],
		r *Arrow2[M, E, E],
		φ *Arrow2[A, D, E],
		J *Arrow2[A, Set[M], Bool],
		n *Expr[Nat],
		U *Expr[A],
		σ *Expr[treeClass],
		coverage, points, sourcePresheaf, targetPresheaf, coefficients, object, class Fact,
	) {
		next := b.TermAs[Nat]("n+1")
		packed := b.TermAs[cochainTreeFamily]("«packAt»(n,σ)")
		laws := func(k *Expr[Nat]) []Fact {
			return b.Conjuncts(
				GroupPremises(
					coverage,
					points,
					sourcePresheaf,
					targetPresheaf,
					coefficients,
					At(GodementCoefficientResolution, R, C, X, P, a, F, res, G, r, φ, J, k)),
				"the source term sheaf",
				"the target term sheaf",
				"the objectwise cochain maps",
				"readback on the active degree",
				"the term morphism")
		}
		source, target := laws(n), laws(next)
		cc := b.Conjuncts(
			GroupPremises(object, source[2].At(U)),
			"the source cochain complex",
			"the target cochain complex",
			"the induced cochain map")
		hom := b.Have(
			"the source degree is a module",
			"module_on(R,«godementTerm»(n, U))",
			By(module_homomorphism.HomSource.Read(b.Conjuncts(
				GroupPremises(object, source[3].At(U)),
				"linearity of the active map",
				"active evaluation")[0]).AsFact()))
		pack := b.Have(
			"insertion into the supported cochains is linear",
			"module_homomorphism(R,«godementTerm»(n, U),complex_module(«sourceComplexAt»(U),n),«packAt»(n))",
			By(cc[0], hom, At(godement_complex.GodementDegreeEvaluation, R, C, X, P, a, F, res, n, U)))
		term := b.Have(
			"the inserted class belongs to the degree n cochains",
			"«packAt»(n,σ)∈«sourceComplexAt»(U).terms(n)",
			By(
				class,
				module_homomorphism.HomIn.Read(pack).AsFact().At(σ),
				chain_complex.ComplexModuleDef,
				module_record.ModCarrierDef))
		commutes := b.Conjuncts(
			b.Unfolded(cc[2], cochain_complex.CochainMapDef),
			"linearity of the cochain map",
			"commutation with the differential")[1]
		original := b.TermAs[cochainTreeFamily]("«sourceComplexAt»(U).d(n,«packAt»(n,σ))")
		mapped := b.TermAs[targetCochainTreeFamily]("«coefficientCochainAt»(U,n,«packAt»(n,σ))")
		square := b.Have(
			"the square commutes on the packed class",
			"«coefficientCochainAt»(U,n+1,«sourceComplexAt»(U).d(n,«packAt»(n,σ)))=«targetComplexAt»(U).d( "+
				"    n,«coefficientCochainAt»(U,n,«packAt»(n,σ)))",
			By(term, commutes.At(n, packed)))
		sourceValue := b.Have(
			"the source differential packs the active class differential",
			"«sourceComplexAt»(U).d(n,«packAt»(n,σ))=«packAt»(n+1,«godementDifferential»(n,U,σ))",
			By(At(godement_complex.GodementCochainCoordinates, R, C, X, P, a, F, res, U, n, packed)))
		targetValue := b.Have(
			"the target differential packs its active differential",
			"«targetComplexAt»(U).d(n,«coefficientCochainAt»(U,n,«packAt»(n,σ)))=(λm:num. "+
				"        COND( "+
				"            m=n+1,«targetDiff»(n,U,«termMap»(n,U,σ)),godement_module(R,C,X,P,a,G,res',m,U).zero))",
			By(At(godement_complex.GodementCochainCoordinates, R, C, X, P, a, G, r, U, n, mapped)))
		targetRead := b.Conjuncts(
			GroupPremises(object, target[3].At(U)),
			"linearity at the next degree",
			"active evaluation at the next degree")[1]
		read := b.Have(
			"the mapped source differential reads the image of the active class differential",
			"«coefficientCochainAt»(U,n+1,«sourceComplexAt»(U).d(n,«packAt»(n,σ)),n+1)=«termMap»( "+
				"    n+1,U,«godementDifferential»(n,U,σ))",
			By(sourceValue, targetRead.At(original)))
		active := b.Have(
			"the target differential has its prescribed active value",
			"«targetComplexAt»(U).d(n,«coefficientCochainAt»(U,n,«packAt»(n,σ)))(n+1)=«targetDiff»( "+
				"    n,U,«termMap»(n,U,σ))",
			Simp(Fwd(targetValue)),
			Basic())
		b.Show(
			"read the square in the successor degree",
			By(square, read, active))
	}),
})}

// GodementCycleCoefficientSheafMap restricts the degree-one coefficient map to cycles.
var GodementCycleCoefficientSheafMap = godementCycleCoefficientSheafMapThm{family.Add(registry.ProofEntry{
	Name: "GodementCycleCoefficientSheafMap",
	Key:  "prop_d834b2d338c1a756",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A,M). " +
			"∀X:set(I). " +
			"∀P:(I→A→set(Z)). " +
			"∀a:(I→M→Z→Z). " +
			"∀F:(A→module_ops(B,D)). " +
			"∀res:(M→D→D). " +
			"∀G:(A→module_ops(B,E)). " +
			"∀res':(M→E→E). " +
			"∀φ:(A→D→E). " +
			"∀J:(A→set(set(M))).",
		Hypotheses: []string{
			"coverage(C,J)",
			"«sitePoints»",
			"module_site_presheaf(R,C,F,res)",
			"module_site_presheaf(R,C,G,res')",
			"site_sheaf_map(R,C,F,res,G,res',φ)",
		},
		Conclusion: "site_sheaf_map(R,C,«ZF»,«godementRestriction»(1),«ZG»,«rG»(1),«termMap»(1))",
		Abbrev: Abbrev{
			{Name: "termMap", Text: "λk:num. " +
				"λW:A. " +
				"λs:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). " +
				"    godement_complex_map(R, " +
				"        C, " +
				"        X, " +
				"        P, " +
				"        a, " +
				"        G, " +
				"        res', " +
				"        W, " +
				"        φ, " +
				"        λm:num. COND(m = k, s, «godementTerm»(m, W).zero), " +
				"        k)"},
			{Name: "targetDiff", Text: "godement_differential(R, C, X, P, a, G, res')"},
			{Name: "rG", Text: "godement_restriction(R, C, X, P, a, G, res')"},
			{Name: "cyclesF", Text: "λW:A. " +
				"    group_kernel(«godementTerm»(2, W).zero, " +
				"        «godementTerm»(1, W).carrier, " +
				"        «godementDifferential»(1, W))"},
			{Name: "cyclesG", Text: "λW:A. " +
				"    group_kernel(«targetTerm»(2, W).zero, «targetTerm»(1, W).carrier, «targetDiff»(1, W))"},
			{Name: "ZF", Text: "λW:A. restrict_module(«godementTerm»(1, W), «cyclesF»(W))"},
			{Name: "ZG", Text: "λW:A. restrict_module(«targetTerm»(1, W), «cyclesG»(W))"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		X *Expr[Set[I]],
		P *Expr[Fun3[I, A, Z, Bool]],
		a *Expr[Fun3[I, M, Z, Z]],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		G *Arrow[A, ModuleOps[B, E]],
		r *Arrow2[M, E, E],
		φ *Arrow2[A, D, E],
		J *Arrow2[A, Set[M], Bool],
		coverage, points, sourcePresheaf, targetPresheaf, coefficients Fact,
	) {
		one, two := b.Ctx().Nat(1), b.Ctx().Nat(2)
		laws := func(k *Expr[Nat]) []Fact {
			return b.Conjuncts(
				GroupPremises(
					coverage,
					points,
					sourcePresheaf,
					targetPresheaf,
					coefficients,
					At(GodementCoefficientResolution, R, C, X, P, a, F, res, G, r, φ, J, k)),
				"the source term sheaf",
				"the target term sheaf",
				"the objectwise cochain maps",
				"linearity and evaluation",
				"the term morphism")
		}
		degreeOne, degreeTwo := laws(one), laws(two)
		term := b.Conjuncts(
			b.Unfolded(degreeOne[4], site.SiteSheafMapDef),
			"linearity over each object",
			"naturality on each restriction arrow")
		term2 := b.Conjuncts(
			b.Unfolded(degreeTwo[4], site.SiteSheafMapDef),
			"linearity over each object",
			"naturality on each restriction arrow")
		suc := b.Have(
			"the successor of one is two",
			"1+1=2",
			ByArith())
		carrierF := b.Have(
			"a source cycle belongs to the degree-one class carrier",
			Statement{
				Binders: "∀W:A. ∀s:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))).",
				Hypotheses: []string{
					"s ∈ «ZF»(W).carrier",
				},
				Conclusion: "s ∈ «godementTerm»(1, W).carrier",
			},
			Simp(
				Fwd(module_record.RestrictModuleDef),
				Fwd(module_record.ModCarrierDef),
				Fwd(group_homomorphism.InKernel)),
			Derive(func(c *Argument) {
				c.FixAs[A]("W")
				c.FixAs[treeClass]("s")
				c.Show(
					"read membership in the source carrier",
					By(c.Assume()))
			}))
		b.Show(
			"the coefficient map restricts to a morphism of cycle sheaves",
			Simp(Fwd(site.SiteSheafMapDef)),
			SplitConjAll(
				Case(
					"each restricted coefficient map is linear",
					Derive(func(c *Argument) {
						W := c.FixAs[A]("W")
						obj := c.Assume()
						sF1, sF2 :=
							c.TermAs[ModuleOps[B, treeClass]]("«godementTerm»(1,W)"),
							c.TermAs[ModuleOps[B, treeClass]]("«godementTerm»(2,W)")
						sG1, sG2 :=
							c.TermAs[ModuleOps[B, targetTreeClass]]("«targetTerm»(1,W)"),
							c.TermAs[ModuleOps[B, targetTreeClass]]("«targetTerm»(2,W)")
						dF, dG :=
							c.TermAs[Fun[treeClass, treeClass]]("«godementDifferential»(1,W)"),
							c.TermAs[Fun[targetTreeClass, targetTreeClass]]("«targetDiff»(1,W)")
						map1 := c.TermAs[Fun[treeClass, targetTreeClass]]("«termMap»(1,W)")
						CF, CG := c.TermAs[Set[treeClass]]("«cyclesF»(W)"), c.TermAs[Set[targetTreeClass]]("«cyclesG»(W)")
						linearF := c.Have(
							"the source differential is linear",
							"module_homomorphism(R,«godementTerm»(1,W),«godementTerm»(2,W),«godementDifferential»(1,W))",
							By(
								coverage,
								points,
								sourcePresheaf,
								obj,
								suc,
								At(godement_complex.GodementDifferentialLinear, R, C, J, X, P, a, F, res, one, W)))
						linearG := c.Have(
							"the target differential is linear",
							"module_homomorphism(R,«targetTerm»(1,W),«targetTerm»(2,W),«targetDiff»(1,W))",
							By(
								coverage,
								points,
								targetPresheaf,
								obj,
								suc,
								At(godement_complex.GodementDifferentialLinear, R, C, J, X, P, a, G, r, one, W)))
						hF := c.Have(
							"the source cycles form a submodule",
							"submodule(R,«godementTerm»(1,W),«cyclesF»(W))",
							By(linearF, module_homomorphism.KernelSubmodule.At(R, sF1, sF2, dF)))
						hG := c.Have(
							"the target cycles form a submodule",
							"submodule(R,«targetTerm»(1,W),«cyclesG»(W))",
							By(linearG, module_homomorphism.KernelSubmodule.At(R, sG1, sG2, dG)))
						lin1 := c.Have(
							"the degree-one term map is linear",
							"module_homomorphism(R,«godementTerm»(1,W),«targetTerm»(1,W),«termMap»(1,W))",
							By(obj, term[0].At(W)))
						lin2 := c.Have(
							"the degree-two term map is linear",
							"module_homomorphism(R,«godementTerm»(2,W),«targetTerm»(2,W),«termMap»(2,W))",
							By(obj, term2[0].At(W)))
						into := c.Have(
							"the degree-one term map sends cycles to cycles",
							Statement{
								Binders: "∀s:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))).",
								Hypotheses: []string{
									"s ∈ «cyclesF»(W)",
								},
								Conclusion: "«termMap»(1, W, s) ∈ «cyclesG»(W)",
							},
							Derive(func(d *Argument) {
								s := d.FixAs[treeClass]("s")
								in := d.Assume()
								data := d.Have(
									"the source term contains the cycle and its differential is zero",
									"s∈«godementTerm»(1,W).carrier ∧ «godementDifferential»(1,W,s)=«godementTerm»(2,W).zero",
									By(
										in,
										group_homomorphism.InKernel.At(
											d.TermAs[treeClass]("«godementTerm»(2,W).zero"),
											d.TermAs[Set[treeClass]]("«godementTerm»(1,W).carrier"),
											dF,
											s)))
								parts := d.Conjuncts(
									data,
									"the source carrier",
									"the vanishing differential")
								square := d.Have(
									"the class differential commutes with the coefficient map",
									"«termMap»(2,W,«godementDifferential»(1,W,s))=«targetDiff»(1,W,«termMap»(1,W,s))",
									By(
										coverage,
										points,
										sourcePresheaf,
										targetPresheaf,
										coefficients,
										obj,
										parts[0],
										suc,
										At(GodementClassCoefficientSquare, R, C, X, P, a, F, res, G, r, φ, J, one, W, s)))
								member := d.Have(
									"the mapped cycle lies in the target degree-one classes",
									"«termMap»(1,W,s)∈«targetTerm»(1,W).carrier",
									By(parts[0], module_homomorphism.HomIn.Read(lin1).AsFact().At(s)))
								killed := d.Have(
									"the target differential of the mapped cycle vanishes",
									"«targetDiff»(1,W,«termMap»(1,W,s))=«targetTerm»(2,W).zero",
									By(square, parts[1], module_homomorphism.HomZero.Read(lin2).AsFact()))
								d.Show(
									"the mapped cycle belongs to the target kernel",
									By(
										member,
										killed,
										group_homomorphism.InKernel.At(
											d.TermAs[targetTreeClass]("«targetTerm»(2,W).zero"),
											d.TermAs[Set[targetTreeClass]]("«targetTerm»(1,W).carrier"),
											dG,
											d.TermAs[targetTreeClass]("«termMap»(1,W,s)"))))
							}))
						c.Show(
							"restrict the linear map to the two cycle submodules",
							By(lin1, hF, hG, into, module_homomorphism.HomRestrict.At(R, sF1, sG1, map1, CF, CG)))
					})),
				Case(
					"naturality is the degree-one restriction law on cycles",
					Derive(func(c *Argument) {
						f, s := c.FixAs[M]("f"), c.FixAs[treeClass]("s")
						in := c.Conjuncts(
							c.Assume(),
							"the restriction arrow",
							"the source cycle")
						c.Show(
							"the source cycle lies in the source term",
							By(in[0], in[1], carrierF.At(c.TermAs[A]("C.target(f)"), s), term[1].At(f, s)))
					}))))
	}),
})}
