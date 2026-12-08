// godement_read_leaf.go — a class of degree 0 is read at a lift through
// any of its trees: its coordinate there is the germ of the tree's leaf.

package godement_germ_families

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_trees"
	"github.com/euc-ai/xugo/library/proofs/category/site/site_points"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/registry"
)

// GodementReadLeaf gives the coordinate of a degree-zero class at a lift using one of its trees.
var GodementReadLeaf = godementReadLeafThm{family.Add(registry.ProofEntry{
	Name: "GodementReadLeaf",
	Key:  "prop_7f52d53b0278898e",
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
			"∀σ:set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D)))). " +
			"∀τ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
			"∀q:prod(I,Z).",
		Hypotheses: []string{
			"«sitePoints»",
			"module_site_presheaf(R,C,F,res)",
			"σ∈godement_module(R,C,X,P,a,F,res,0,U).carrier",
			"τ∈σ",
			"q∈godement_lifts(X,P,U)",
			"«germsOfLeaves»(σ,q)∈site_stalk(C,P(fst(q)),a(fst(q)),F,res).carrier",
		},
		Conclusion: "«germsOfLeaves»(σ,q)=«leafGerm»(τ,q)",
		Abbrev: Abbrev{
			{Name: "germFactors", Text: "λq:prod(I,Z). site_stalk(C,P(fst(q)),a(fst(q)),F,res)"},
			{Name: "germFamilies", Text: "godement_sheaf(C,X,P,a,F,res)"},
			{Name: "germRestriction", Text: "godement_sheaf_restriction(C,X,P,a,F,res)"},
			{Name: "leafObject", Text: "λw:prod(A,prod(Z,prod(M,prod(M,M)))). fst(w)"},
			{Name: "leafLift", Text: "λw:prod(A,prod(Z,prod(M,prod(M,M)))). fst(snd(w))"},
			{Name: "leftArrow", Text: "λw:prod(A,prod(Z,prod(M,prod(M,M)))). fst(snd(snd(w)))"},
			{Name: "rightArrow", Text: "λw:prod(A,prod(Z,prod(M,prod(M,M)))). fst(snd(snd(snd(w))))"},
			{Name: "resultArrow", Text: "λw:prod(A,prod(Z,prod(M,prod(M,M)))). snd(snd(snd(snd(w))))"},
			{Name: "refinesLeaves", Text: "λq:prod(I,Z). λw:prod(A,prod(Z,prod(M,prod(M,M)))). " +
				"    «leafObject»(w)∈C.objects ∧ " +
				"    «leafLift»(w)∈P(fst(q),«leafObject»(w)) ∧ " +
				"    «leftArrow»(w)∈C.morphisms ∧ " +
				"    C.source(«leftArrow»(w))=«leafObject»(w) ∧ " +
				"    C.target(«leftArrow»(w))=fst(σ(«singlePath»(q))) ∧ " +
				"    a(fst(q),«leftArrow»(w),«leafLift»(w))=fst(snd(σ(«singlePath»(q)))) ∧ " +
				"    «rightArrow»(w)∈C.morphisms ∧ " +
				"    C.source(«rightArrow»(w))=«leafObject»(w) ∧ " +
				"    C.target(«rightArrow»(w))=fst(τ(«singlePath»(q))) ∧ " +
				"    a(fst(q),«rightArrow»(w),«leafLift»(w))=fst(snd(τ(«singlePath»(q)))) ∧ " +
				"    «resultArrow»(w)∈C.morphisms ∧ " +
				"    C.source(«resultArrow»(w))=«leafObject»(w) ∧ " +
				"    C.target(«resultArrow»(w))=fst(ρ(«singlePath»(q))) ∧ " +
				"    a(fst(q),«resultArrow»(w),«leafLift»(w))=fst(snd(ρ(«singlePath»(q)))) ∧ " +
				"    res(«resultArrow»(w),snd(snd(ρ(«singlePath»(q))))) = " +
				"    F(«leafObject»(w)).add( " +
				"        F(«leafObject»(w)).smul(u,res(«leftArrow»(w),snd(snd(σ(«singlePath»(q)))))), " +
				"        F(«leafObject»(w)).smul(v,res(«rightArrow»(w),snd(snd(τ(«singlePath»(q)))))))"},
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
			{Name: "zeroCombine", Text: "godement_combination(C,X,P,a,F,res,0,U)"},
			{Name: "zeroFamily", Text: "godement_sheaf(C,X,P,a,F,res,U)"},
			{Name: "valueFiber", Text: "λs:(prod(I,Z)→set(prod(A,prod(Z,D)))). " +
				"    {τ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))) | τ∈«zeroTrees» ∧ «treeGerms»(τ)=s}"},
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
		_ *Expr[treeClass],
		τ *Expr[germTree],
		q *Expr[pointLift],
		h Fact,
	) {
		hs := b.Conjuncts(
			h,
			"each member of the family is a point",
			"coefficient presheaf",
			"source class",
			"representative membership",
			"active point lift",
			"stalk carrier")
		zero := b.TermAs[Nat]("0")
		leaf := b.Have(
			"a representative is a valid tree",
			"τ∈godement_trees(C,X,P,F,0,U)",
			By(hs[2], hs[3], godement_trees.GodementClassRepresentatives.At(R, C, X, P, a, F, res, zero, U)))
		point := b.Have(
			"the active lift comes from a point",
			"site_point(C,J,P(fst(q)),a(fst(q)))",
			By(hs[0], hs[4], godement_trees.GodementActiveLiftPoint.At(C, J, X, P, a, U, q)))
		neighbourhood := b.Have(
			"the leaf supplies a lawful germ representative",
			"fst(τ(«singlePath»(q)))∈C.objects ∧ "+
				"fst(snd(τ(«singlePath»(q))))∈P(fst(q),fst(τ(«singlePath»(q)))) ∧ "+
				"snd(snd(τ(«singlePath»(q))))∈F(fst(τ(«singlePath»(q)))).carrier",
			By(leaf, hs[4], godement_trees.GodementDegreeZeroTrees.At(C, X, P, F, U, τ)))
		input := b.Have(
			"the chosen germ belongs to the inputs of the union",
			"«leafGerm»(τ,q)∈{«leafGerm»(ρ,q):set(prod(A,prod(Z,D))) | "+
				"    ρ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))) | "+
				"    ρ∈σ}",
			BySets(hs[3]))
		contains := b.Have(
			"the coordinate union contains the germ of the chosen tree",
			"«leafGerm»(τ,q)⊆«germsOfLeaves»(σ,q)",
			By(
				hs[4],
				input,
				At(
					set_order.MemberSubsetUnions,
					b.Term(
						"{«leafGerm»(ρ,q):set(prod(A,prod(Z,D))) | ρ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))) | ρ∈σ}"),
					b.Term("«leafGerm»(τ,q)"))))
		b.Show(
			"a stalk element containing a lawful germ equals it",
			By(
				point,
				hs[1],
				neighbourhood,
				hs[5],
				contains,
				At(
					site_points.StalkElementContainingGerm,
					R,
					C,
					J,
					b.Term("P(fst(q))"),
					b.Term("a(fst(q))"),
					F,
					res,
					b.Term("fst(τ(«singlePath»(q)))"),
					b.Term("fst(snd(τ(«singlePath»(q))))"),
					b.Term("snd(snd(τ(«singlePath»(q))))"),
					b.Term("«germsOfLeaves»(σ,q)"))))
	}),
})}
