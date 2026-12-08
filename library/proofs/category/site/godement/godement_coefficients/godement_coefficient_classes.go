// godement_coefficient_classes.go — a map of presheaves on classes of
// trees: the map of a class is read from any of its representatives, and a
// section and its image have compatible trees.

package godement_coefficients

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_trees"
	"github.com/euc-ai/xugo/library/registry"
)

// GodementCoefficientClass reads the map on a carrier element from any one of its representatives.
var GodementCoefficientClass = godementCoefficientClassThm{family.Add(registry.ProofEntry{
	Name: "GodementCoefficientClass",
	Key:  "prop_f6a0398665855f64",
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
			"∀U:A. " +
			"∀σ:set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D)))). " +
			"∀τ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))).",
		Hypotheses: []string{
			"site_sheaf_map(R,C,F,res,G,res',φ)",
			"σ∈«sourceLevel»(n).carrier",
			"τ∈σ",
			"module_on(R,«targetLevel»(n))",
			"«mapLevel»(σ)∈«targetLevel»(n).carrier",
		},
		Conclusion: "«mapLevel»(σ)=«mappedClass»",
		Abbrev: Abbrev{
			{Name: "mappedTree", Text: "λc:prod(num,num→prod(I,Z)). " +
				"    (fst(τ(c)),fst(snd(τ(c))),φ(fst(τ(c)),snd(snd(τ(c)))))"},
			{Name: "originalObjects", Text: "λc:prod(num,num→prod(I,Z)). fst(τ(c))"},
			{Name: "mappedObjects", Text: "λc:prod(num,num→prod(I,Z)). fst(«mappedTree»(c))"},
			{Name: "sourceLevel", Text: "λm:num. godement_module(R,C,X,P,a,F,res,m,U)"},
			{Name: "targetLevel", Text: "λm:num. godement_module(R,C,X,P,a,G,res',m,U)"},
			{Name: "fromLevel", Text: "λσ:set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D)))). λm:num. " +
				"    COND(m=n,σ,«sourceLevel»(m).zero)"},
			{Name: "mapLevel", Text: "λσ:set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D)))). " +
				"    godement_complex_map(R,C,X,P,a,G,res',U,φ,«fromLevel»(σ),n)"},
			{Name: "mappedClass", Text: "godement_class(R,C,X,P,a,G,res',n,U,«mappedTree»)"},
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
		n *Expr[Nat],
		U *Expr[A],
		_ *Expr[treeClass],
		τ *Expr[germTree],
		h Fact,
	) {
		hyp := b.Conjuncts(
			h,
			"the coefficient morphism",
			"the source class lies in the carrier",
			"the chosen representative",
			"the target term is a module",
			"the image is in the target carrier")
		tree := b.Have(
			"the source representative is valid",
			"τ∈godement_trees(C,X,P,F,n,U)",
			By(hyp[1], hyp[2], godement_trees.GodementClassRepresentatives.At(R, C, X, P, a, F, res, n, U)))
		imageTree := b.Have(
			"the coefficient map takes valid trees to valid trees",
			"«mappedTree»∈godement_trees(C,X,P,G,n,U)",
			By(tree, hyp[0], GodementCoefficientTree.At(R, C, X, P, F, res, G, resPrime, φ, n, U, τ)))
		imageClass := b.Have(
			"the class of the mapped tree is a target carrier element",
			"«mappedClass»∈«targetLevel»(n).carrier",
			By(imageTree, godement_trees.GodementClassRepresentatives.At(R, C, X, P, a, G, resPrime, n, U)))
		include := b.Have(
			"the union defining the image includes the class of the mapped tree",
			"«mappedClass»⊆«mapLevel»(σ)",
			Simp(Fwd(GodementComplexMapDef)),
			BySets(hyp[2]))
		b.Show(
			"inclusion between classes forces equality",
			By(
				hyp[3],
				hyp[4],
				imageClass,
				include,
				At(godement_trees.GodementClassInclusion, R,
					C,
					X,
					P,
					a,
					G,
					resPrime,
					n,
					U,
					b.Term("«mappedClass»"),
					b.Term("«mapLevel»(σ)"))))
	}),
})}

// GodementMappedRepresentatives chooses a tree for a section and a compatible tree for its image.
var GodementMappedRepresentatives = godementMappedRepresentativesThm{family.Add(registry.ProofEntry{
	Name: "GodementMappedRepresentatives",
	Key:  "prop_17860959243bfae7",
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
			"«sitePoints»",
			"module_site_presheaf(R,C,F,res)", "module_site_presheaf(R,C,G,res')",
			"site_sheaf_map(R,C,F,res,G,res',φ)",
			"module_homomorphism(R,«sourceTerms»(U),«targetTerms»(U),«coefficientOnTerm»(U))",
			"σ∈«sourceTerms»(U).carrier",
		},
		Conclusion: "∃τ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
			"    τ∈godement_trees(C,X,P,F,n,U) ∧ " +
			"    τ∈σ ∧ " +
			"    «mapTree»(τ)∈godement_trees(C,X,P,G,n,U) ∧ " +
			"    «mapTree»(τ)∈«mappedSection»",
		Abbrev: Abbrev{
			{Name: "sourceTerms", Text: "λW:A. godement_module(R,C,X,P,a,F,res,n,W)"},
			{Name: "targetTerms", Text: "λW:A. godement_module(R,C,X,P,a,G,res',n,W)"},
			{Name: "sourceRestrictions", Text: "godement_restriction(R,C,X,P,a,F,res,n)"},
			{Name: "targetRestrictions", Text: "godement_restriction(R,C,X,P,a,G,res',n)"},
			{Name: "packSourceTerm", Text: "λW:A. " +
				"λs:set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D)))). " +
				"λk:num. " +
				"    COND(k=n,s,godement_module(R,C,X,P,a,F,res,k,W).zero)"},
			{Name: "coefficientOnTerm", Text: "λW:A. λs:set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D)))). " +
				"    godement_complex_map(R,C,X,P,a,G,res',W,φ,«packSourceTerm»(W,s),n)"},
			{Name: "mapTree", Text: "λτ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"λc:prod(num,num→prod(I,Z)). " +
				"    (fst(τ(c)),fst(snd(τ(c))),φ(fst(τ(c)),snd(snd(τ(c)))))"},
			{Name: "sourceClass", Text: "godement_class(R,C,X,P,a,F,res,n)"},
			{Name: "targetClass", Text: "godement_class(R,C,X,P,a,G,res',n)"},
			{Name: "mappedSection", Text: "«coefficientOnTerm»(U,σ)"},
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
		h Fact,
	) {
		hyp := b.Conjuncts(
			h,
			"each member of the family is a point",
			"the source presheaf",
			"the target presheaf",
			"the coefficient morphism",
			"the linear term map",
			"the source class")
		τ, rep := b.ObtainAs[germTree](
			"choose a valid tree whose class is the section",
			"∃τ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). "+
				"    τ∈godement_trees(C,X,P,F,n,U) ∧ σ=«sourceClass»(U,τ)",
			By(hyp[5], godement_trees.GodementClassRepresentatives.At(R, C, X, P, a, F, res, n, U)))
		member := b.Have(
			"the chosen tree is a representative",
			"τ∈σ",
			By(
				Normalized,
				hyp[0],
				hyp[1],
				rep,
				godement_trees.GodementTreeOwnClass.At(R, C, J, X, P, a, F, res, n, U, τ)))
		mapped := b.TermAs[targetGermTree]("«mapTree»(τ)")
		valid := b.Have(
			"mapping the leaves preserves validity",
			"«mapTree»(τ)∈godement_trees(C,X,P,G,n,U)",
			By(hyp[3], rep, GodementCoefficientTree.At(R, C, X, P, F, res, G, resPrime, φ, n, U, τ)))
		targetOn := module_homomorphism.HomTarget.Read(hyp[4])
		imageIn := b.Have(
			"the mapped section belongs to the target term carrier",
			"«mappedSection»∈«targetTerms»(U).carrier",
			By(hyp[5], module_homomorphism.HomIn.Read(hyp[4]).AsFact().At(σ)))
		read := b.Have(
			"the mapped class is the class of the mapped tree",
			"«mappedSection»=«targetClass»(U,«mapTree»(τ))",
			By(
				hyp[3],
				hyp[5],
				member,
				targetOn,
				imageIn,
				GodementCoefficientClass.At(R, C, X, P, a, F, res, G, resPrime, φ, n, U, σ, τ)))
		b.Take(τ)
		b.Show(
			"the original and mapped tree represent the two sections",
			By(
				rep,
				read,
				member,
				valid,
				hyp[0],
				hyp[2],
				godement_trees.GodementTreeOwnClass.At(R, C, J, X, P, a, G, resPrime, n, U, mapped)))
	}),
})}
