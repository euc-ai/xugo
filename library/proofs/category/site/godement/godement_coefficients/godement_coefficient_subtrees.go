// godement_coefficient_subtrees.go — in degree n + 1 the map of classes a
// map of presheaves induces is, read in subtree coordinates, the stalk maps
// of the map of classes of degree n.

package godement_coefficients

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/function_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_germ_families"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_trees"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/category/site/site_points"
	"github.com/euc-ai/xugo/library/registry"
)

type treeClass = Set[germTree]

type liftPath = Prod[Nat, Fun[Nat, pointLift]]

type germRepresentative = Prod[A, Prod[Z, D]]

type germTree = Fun[liftPath, germRepresentative]

type targetPointGerm = Set[Prod[A, Prod[Z, E]]]

type targetGermFamily = Fun[pointLift, targetPointGerm]

type sourceSubtreeGerm = Set[Prod[A, Prod[Z, treeClass]]]

type targetSubtreeGerm = Set[Prod[A, Prod[Z, targetTreeClass]]]

type sourceSubtreeFamily = Fun[pointLift, sourceSubtreeGerm]

type targetSubtreeFamily = Fun[pointLift, targetSubtreeGerm]

// GodementCoefficientSubtrees identifies the successor coefficient map with stalk maps of the previous degree.
var GodementCoefficientSubtrees = godementCoefficientSubtreesThm{family.Add(registry.ProofEntry{
	Name: "GodementCoefficientSubtrees",
	Key:  "prop_990cf4990be9422f",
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
			"module_site_presheaf(R,C,«sourceTerms»,«sourceRestrictions»)",
			"module_site_presheaf(R,C,«targetTerms»,«targetRestrictions»)",
			"site_sheaf_map( " +
				"    R,C,«sourceTerms»,«sourceRestrictions»,«targetTerms»,«targetRestrictions»,«coefficientOnTerm»)",
			"module_homomorphism(R,«sourceNextTerm»(U),«targetNextTerm»(U),«successorCoefficient»)",
			"«sourceSubtreeCoordinates»(U,σ)∈«sourcePreviousFamilies»(U).carrier",
			"«targetSubtreeCoordinates»(U,«successorCoefficient»(σ))∈«targetPreviousFamilies»(U).carrier",
			"σ∈«sourceNextTerm»(U).carrier",
		},
		Conclusion: "«targetSubtreeCoordinates»(U,«successorCoefficient»(σ))=«subtreeProductMap»( " +
			"    «sourceSubtreeCoordinates»(U,σ))",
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
				"    site_stalk(C,P(fst(q)),a(fst(q)),«sourceTerms»,«sourceRestrictions»)"},
			{Name: "sourceSubtreeGerm", Text: "λτ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). λq:prod(I,Z). " +
				"    site_germ( " +
				"        C,P(fst(q)),a(fst(q)),λW:A. «sourceTerms»(W).carrier,«sourceRestrictions»,«sourceRootObject»(τ,q),«sourceRootLift»(τ,q),«sourceSubtreeClass»(τ,q))"},
			{Name: "sourceSubtreeCoordinates", Text: "λW:A. " +
				"λσ:set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D)))). " +
				"λq:prod(I,Z). " +
				"    COND( " +
				"        q∈godement_lifts(X,P,W),⋃{«sourceSubtreeGerm»(τ,q):set(prod(A,prod(Z,set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D))))))) | τ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))) | τ∈σ},«sourceRootStalks»( " +
				"            q).zero)"},
			{Name: "sourcePreviousFamilies", Text: "godement_sheaf( " +
				"    C,X,P,a,«sourceTerms»,«sourceRestrictions»)"},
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
				"λσ:set((prod(num,num→prod(I,Z))→prod(A,prod(Z,E)))). " +
				"λq:prod(I,Z). " +
				"    COND( " +
				"        q∈godement_lifts(X,P,W),⋃{«targetSubtreeGerm»(τ,q):set(prod(A,prod(Z,set((prod(num,num→prod(I,Z))→prod(A,prod(Z,E))))))) | τ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,E))) | τ∈σ},«targetRootStalks»( " +
				"            q).zero)"},
			{Name: "targetPreviousFamilies", Text: "godement_sheaf( " +
				"    C,X,P,a,«targetTerms»,«targetRestrictions»)"},
			{Name: "targetNextTerm", Text: "λW:A. godement_module(R,C,X,P,a,G,res',n+1,W)"},
			{Name: "previousStalkMap", Text: "λq:prod(I,Z). " +
				"    site_stalk_map( " +
				"        C,P(fst(q)),a(fst(q)),λW:A. «targetTerms»(W).carrier,«targetRestrictions»,«coefficientOnTerm»)"},
			{Name: "subtreeProductMap", Text: "indexed_module_map( " +
				"    godement_lifts(X,P,U),«targetRootStalks»,«previousStalkMap»)"},
			{Name: "packSuccessor", Text: "λσ:set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D)))). λk:num. " +
				"    COND(k=n+1,σ,godement_module(R,C,X,P,a,F,res,k,U).zero)"},
			{Name: "successorCoefficient", Text: "λσ:set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D)))). " +
				"    godement_complex_map(R,C,X,P,a,G,res',U,φ,«packSuccessor»(σ),n+1)"},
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
		hs := b.Conjuncts(
			h,
			"each member of the family is a point",
			"original source presheaf",
			"original target presheaf",
			"original coefficient map",
			"previous source presheaf",
			"previous target presheaf",
			"previous presheaf map",
			"linear successor map",
			"the coordinates of σ lie in the families of germs",
			"the coordinates of the image of σ lie in the families of germs",
			"source class")
		next := b.TermAs[Nat]("n+1")
		continueSource := b.TermAs[Fun[A, ModuleOps[B, treeClass]]]("«sourceTerms»")
		continueTarget := b.TermAs[Fun[A, ModuleOps[B, targetTreeClass]]]("«targetTerms»")
		previousF := b.TermAs[Fun2[M, treeClass, treeClass]]("«sourceRestrictions»")
		previousG := b.TermAs[Fun2[M, targetTreeClass, targetTreeClass]]("«targetRestrictions»")
		previousMap := b.TermAs[Fun2[A, treeClass, targetTreeClass]]("«coefficientOnTerm»")
		mappedSection := b.TermAs[targetTreeClass]("«successorCoefficient»(σ)")
		imageIn := b.Have(
			"the successor class maps into the successor carrier",
			"«successorCoefficient»(σ)∈«targetNextTerm»(U).carrier",
			By(hs[10], module_homomorphism.HomIn.Read(hs[7]).AsFact().At(σ)))
		τ, rep := b.ObtainAs[germTree](
			"choose corresponding original and mapped trees",
			"∃τ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). "+
				"    τ∈godement_trees(C,X,P,F,n+1,U) ∧ "+
				"    τ∈σ ∧ "+
				"    «mapTree»(τ)∈godement_trees(C,X,P,G,n+1,U) ∧ "+
				"    «mapTree»(τ)∈«successorCoefficient»(σ)",
			By(
				hs[0],
				hs[1],
				hs[2],
				hs[3],
				hs[7],
				hs[10],
				GodementMappedRepresentatives.At(R, C, X, P, a, F, res, G, resPrime, φ, J, next, U, σ)))
		mappedTree := b.TermAs[targetGermTree]("«mapTree»(τ)")
		sourceIn, targetIn := hs[8], hs[9]
		b.Do(Simp(Fwd(function_module.IndexedModuleMapDef)), Funext())
		q := b.FixAs[pointLift]("q")
		b.Cases(b.Term("q∈godement_lifts(X,P,U)"))
		b.When(
			"at an active lift the germ is the germ of the mapped subtree",
			func(c *Argument, active Fact) {
				point := c.Have(
					"the active lift comes from a point",
					"site_point(C,J,P(fst(q)),a(fst(q)))",
					By(hs[0], active, godement_trees.GodementActiveLiftPoint.At(C, J, X, P, a, U, q)))
				sourceGermIn := c.Have(
					"the source coordinate lies in the stalk carrier",
					"«sourceSubtreeCoordinates»(U,σ,q)∈«sourceRootStalks»(q).carrier",
					By(
						sourceIn,
						active,
						At(godement_germ_families.GodementFamilyMembership, C,
							X,
							P,
							a,
							continueSource,
							previousF,
							U,
							c.Term("«sourceSubtreeCoordinates»(U,σ)"))))
				targetGermIn := c.Have(
					"the target coordinate lies in the stalk carrier",
					"«targetSubtreeCoordinates»(U,«successorCoefficient»(σ),q)∈«targetRootStalks»(q).carrier",
					By(
						targetIn,
						active,
						At(godement_germ_families.GodementFamilyMembership, C,
							X,
							P,
							a,
							continueTarget,
							previousG,
							U,
							c.Term("«targetSubtreeCoordinates»(U,«successorCoefficient»(σ))"))))
				src := c.Have(
					"read the source coordinate from the original representative",
					"«sourceSubtreeCoordinates»(U,σ,q)=«sourceSubtreeGerm»(τ,q)",
					By(
						hs[0],
						hs[4],
						hs[10],
						rep,
						active,
						sourceGermIn,
						godement_trees.GodementReadSubtree.At(R, C, J, X, P, a, F, res, n, U, σ, τ, q)))
				dst := c.Have(
					"read the target coordinate from the mapped representative",
					"«targetSubtreeCoordinates»(U,«successorCoefficient»(σ),q)=«targetSubtreeGerm»(«mapTree»(τ),q)",
					By(
						hs[0],
						hs[5],
						imageIn,
						rep,
						active,
						targetGermIn,
						godement_trees.GodementReadSubtree.At(
							R, C, J, X, P, a, G, resPrime, n, U, mappedSection, mappedTree, q)))
				W := c.TermAs[A]("«sourceRootObject»(τ,q)")
				tree := c.TermAs[germTree]("«sourceTreeBelow»(τ,q)")
				section := c.TermAs[treeClass]("«sourceSubtreeClass»(τ,q)")
				valid := c.Have(
					"the original tree chooses a valid object, lift and subtree",
					"«sourceRootObject»(τ,q)∈C.objects ∧ "+
						"«sourceRootLift»(τ,q)∈P(fst(q),«sourceRootObject»(τ,q)) ∧ "+
						"«sourceTreeBelow»(τ,q)∈godement_trees(C,X,P,F,n,«sourceRootObject»(τ,q))",
					By(rep, active, godement_trees.GodementSuccessorTrees.At(C, X, P, F, n, U, τ)))
				subtreeIn := c.Have(
					"the subtree class is a section of the previous term",
					"«sourceSubtreeClass»(τ,q)∈«sourceTerms»(«sourceRootObject»(τ,q)).carrier",
					By(valid, godement_trees.GodementClassRepresentatives.At(R, C, X, P, a, F, res, n, W)))
				own := c.Have(
					"the subtree represents its class",
					"«sourceTreeBelow»(τ,q)∈«sourceSubtreeClass»(τ,q)",
					By(
						hs[0],
						hs[1],
						valid,
						godement_trees.GodementTreeOwnClass.At(R, C, J, X, P, a, F, res, n, W, tree)))
				prevHom := c.Have(
					"the previous term map is linear at the root neighbourhood",
					"module_homomorphism( "+
						"    R,«sourceTerms»(«sourceRootObject»(τ,q)),«targetTerms»(«sourceRootObject»(τ,q)),«coefficientOnTerm»( "+
						"        «sourceRootObject»(τ,q)))",
					By(
						valid,
						hs[6],
						site.SiteSheafMapDef.At(R, C, continueSource, previousF, continueTarget, previousG, previousMap)))
				prevImage := c.Have(
					"the image of the subtree belongs to the previous target term",
					"«coefficientOnTerm»(«sourceRootObject»(τ,q),«sourceSubtreeClass»(τ,q))∈«targetTerms»( "+
						"    «sourceRootObject»(τ,q)).carrier",
					By(subtreeIn, module_homomorphism.HomIn.Read(prevHom).AsFact().At(section)))
				subtreeMap := c.Have(
					"the previous degree map applies the coefficient map to the subtree",
					"«coefficientOnTerm»(«sourceRootObject»(τ,q),«sourceSubtreeClass»(τ,q))=godement_class( "+
						"    R,C,X,P,a,G,res',n,«sourceRootObject»(τ,q),«mapTree»(«sourceTreeBelow»(τ,q)))",
					By(
						hs[3],
						subtreeIn,
						own,
						prevImage,
						module_homomorphism.HomTarget.Read(prevHom),
						GodementCoefficientClass.At(R, C, X, P, a, F, res, G, resPrime, φ, n, W, section, tree)))
				subtreeCommutes := c.Have(
					"mapping a tree keeps its root data and maps its subtree",
					"«targetRootObject»(«mapTree»(τ),q)=«sourceRootObject»(τ,q) ∧ "+
						"«targetRootLift»(«mapTree»(τ),q)=«sourceRootLift»(τ,q) ∧ "+
						"«targetTreeBelow»(«mapTree»(τ),q)=«mapTree»(«sourceTreeBelow»(τ,q))",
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
