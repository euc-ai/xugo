// The classes of degree 0 are the families of germs (GodementDegreeZeroGerms):
// a combination of trees of degree 0 is the combination of their germ
// families, a class reads the germ family of any of its trees, restriction
// reads the families at the pushed lifts, and reading the germs of a class
// of degree 0 commutes with restriction.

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
	"github.com/euc-ai/xugo/library/proofs/sets/set_algebra"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

type treeClass = Set[germTree]

// GodementZeroIdentification — the classes of trees of degree 0 over an object
// are the families of germs over it: reading a class at each lift is an
// isomorphism onto the sheaf of families of germs (GodementDegreeZeroGerms at
// one object).
var GodementZeroIdentification = godementZeroIdentificationThm{family.Add(registry.ProofEntry{
	Name: "GodementZeroIdentification",
	Key:  "prop_e17ba46b5a73931a",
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
			"category(C)",
			"«sitePoints»",
			"module_site_presheaf(R,C,F,res)",
			"U∈C.objects",
		},
		Conclusion: "module_isomorphism( " +
			"    R,godement_module(R,C,X,P,a,F,res,0,U),«zeroFamily»,«germsOfLeaves»)",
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
		given Fact,
	) {
		h := b.Conjuncts(
			given,
			"the category",
			"each member of the family is a point",
			"the module presheaf",
			"the object")
		target := b.TermAs[ModuleOps[B, germFamily]]("«zeroFamily»")
		trees := b.TermAs[Set[germTree]]("«zeroTrees»")
		treeGerms := b.TermAs[Fun[germTree, germFamily]]("«treeGerms»")
		classGerms := b.TermAs[Fun[treeClass, germFamily]]("«germsOfLeaves»")
		combine := b.TermAs[treeCombination]("«zeroCombine»")
		presheaf := b.Have(
			"families of germs form a module presheaf",
			"module_site_presheaf(R,C,«germFamilies»,«germRestriction»)",
			By(h[0], h[1], h[2], godement_germ_families.GodementFamiliesPresheaf.At(R, C, J, X, P, a, F, res)))
		targetOn := b.Have(
			"the families of germs over this object form a module",
			"module_on(R,«zeroFamily»)",
			By(
				h[3],
				presheaf,
				site.ModuleSitePresheafDef.At(
					R,
					C,
					b.TermAs[Fun[A, ModuleOps[B, germFamily]]]("«germFamilies»"),
					b.TermAs[Fun2[M, germFamily, germFamily]]("«germRestriction»"))))
		representation := b.Conjuncts(
			godementLeafFamilies.At(C, X, P, a, F, res, U),
			"trees give families in the target carrier",
			"each target family has a representative")
		treeIn, everyFamily := representation[0], representation[1]
		image := b.Have(
			"the germ families of trees range over the full indexed product",
			"image(«treeGerms»,«zeroTrees»)=«zeroFamily».carrier",
			Simp(Fwd(set_basic.Extension)),
			Derive(func(c *Argument) {
				s := c.FixAs[germFamily]("s")
				c.Iff()
				c.Forward(
					"a family in the image of the trees belongs to the indexed product",
					func(d *Argument, in Fact) {
						τ, rep := d.ObtainAs[germTree](
							"choose a tree representing the image element",
							"∃τ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). s=«treeGerms»(τ) ∧ τ∈«zeroTrees»",
							By(in, set_basic.InImage.At(treeGerms, trees, s)))
						d.Show(
							"the tree contributes its family to the carrier",
							By(rep, treeIn.At(τ)))
					})
				c.Backward(
					"a section of the indexed product has a representative in the image",
					func(d *Argument, in Fact) {
						τ, rep := d.ObtainAs[germTree](
							"choose the tree for the target family",
							"∃τ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). τ∈«zeroTrees» ∧ «treeGerms»(τ)=s",
							By(in, everyFamily.At(s)))
						d.Show(
							"the representative tree maps onto the section",
							By(rep, set_image.FunInImage.At(treeGerms, trees, τ)))
					})
			}))
		b.Show(
			"the map that reads the germs of leaves identifies tree classes with families of germs",
			Unfold(godement_trees.GodementModuleDef),
			Unfold(godement_trees.GodementClassDef),
			By(
				targetOn,
				image,
				h[1],
				h[2],
				At(godementZeroCombinationValues, R, C, J, X, P, a, F, res, U),
				At(godementZeroFiberValues, C, X, P, a, F, res, U),
				module_homomorphism.CombinationClassModule.At(
					R, target, trees, treeGerms, combine, classGerms)))
	}),
})}

type liftPath = Prod[Nat, Fun[Nat, pointLift]]

type germRepresentative = Prod[A, Prod[Z, D]]

type germTree = Fun[liftPath, germRepresentative]

type leafRefinement = Prod[A, Prod[Z, Prod[M, Prod[M, M]]]]

// treeCombination is the type of a relation K(u, x, v, y, z) saying that the
// tree z combines the trees x and y with the scalars u and v.
type treeCombination = Fun[B, Fun[germTree, Fun3[B, germTree, germTree, Bool]]]

// godementZeroCombination — two trees of degree 0 combined as
// godement_combination says have, at each lift, a common refinement of the
// three leaves on which the leaf sections satisfy the equation.
var godementZeroCombination = godementZeroCombinationThm{family.Add(registry.ProofEntry{
	Name: "godementZeroCombination",
	Key:  "prop_e0a69a444658a5b0",
	Reading: "In degree zero each path has length one and " +
		"the refinement data are chosen independently at its lift.",
	Build: family.Theorem(Statement{
		Binders: "∀C:category_ops(A,M). " +
			"∀X:set(I). " +
			"∀P:(I→A→set(Z)). " +
			"∀a:(I→M→Z→Z). " +
			"∀F:(A→module_ops(B,D)). " +
			"∀res:(M→D→D). " +
			"∀U:A. " +
			"∀u v:B. " +
			"∀σ τ ρ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))).",
		Conclusion: "godement_combination(C,X,P,a,F,res,0,U,u,σ,v,τ,ρ) ⇔ " +
			"∀q:prod(I,Z). " +
			"    q∈godement_lifts(X,P,U) ⇒ ∃w:prod(A,prod(Z,prod(M,prod(M,M)))). «refinesLeaves»(q,w)",
		Abbrev: Abbrev{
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
		},
	}, func(b *Argument, C *Expr[CategoryOps[A, M]], X *Expr[Set[I]], P *Expr[Fun3[I, A, Z, Bool]],
		a *Expr[Fun3[I, M, Z, Z]], F *Arrow[A, ModuleOps[B, D]], res *Arrow2[M, D, D],
		U *Expr[A], _, _ *Expr[B], _, _, _ *Expr[germTree],
	) {
		unitLength := b.Have(
			"one is the full path length in degree zero",
			"0<1 ∧ 1≤0+1 ∧ 1=0+1 ∧ 1-1=0",
			ByArith())
		b.Iff()
		b.Forward(
			"a tree refinement gives a common refinement at each lift",
			func(c *Argument, combination Fact) {
				o, _, g, h, k, refines := c.Unpack5(
					c.Unfolded(combination, godement_trees.GodementCombinationDef), "o", "z", "g", "h", "k")
				q := c.FixAs[pointLift]("q")
				at := c.Assume()
				single := c.TermAs[liftPath]("«singlePath»(q)")
				pathLaw := At(godement_trees.GodementSinglePath, X, P, U, o, single)
				isPath := c.Have(
					"the active lift gives a path of length one",
					"«singlePath»(q)∈godement_paths(X,P,U,o,1)",
					By(at, pathLaw))
				witness := c.TermAs[leafRefinement](
					"(o(«singlePath»(q)),z(«singlePath»(q)),g(«singlePath»(q)),h(«singlePath»(q)),k(«singlePath»(q)))")
				c.Take(witness)
				c.Show(
					"the three arrow restrictions give the same leaf equation",
					Simp(Fwd(pairs.Fst), Fwd(pairs.Snd)),
					By(
						unitLength,
						isPath,
						refines.At(single, c.TermAs[Nat]("1")),
						At(godement_trees.GodementPushSinglePath, a, g, q),
						At(godement_trees.GodementPushSinglePath, a, h, q),
						At(godement_trees.GodementPushSinglePath, a, k, q),
						pairs.Snd.Inst(TypeBinder.BindA[Nat](), TypeBinder.BindB[Fun[Nat, pointLift]]()),
						carrier.SingleEntry.At(q)))
			})
		b.Backward(
			"choose the pointwise refinements independently at the one-entry paths",
			func(c *Argument, pointwise Fact) {
				condition := c.TermAs[Fun2[pointLift, leafRefinement, Bool]]("«refinesLeaves»")
				_, chosen := c.ObtainAs[Fun[pointLift, leafRefinement]](
					"choose the refinement data at each lift",
					"∃r:(prod(I,Z)→prod(A,prod(Z,prod(M,prod(M,M))))). ∀q:prod(I,Z). "+
						"    q∈godement_lifts(X,P,U) ⇒ «refinesLeaves»(q,r(q))",
					By(pointwise, functions.ChooseOn.At(condition, c.TermAs[Set[pointLift]]("godement_lifts(X,P,U)"))))
				o := c.TermAs[Fun[liftPath, A]]("λc:prod(num,num→prod(I,Z)). fst(r(snd(c,0)))")
				z := c.TermAs[Fun[liftPath, Z]]("λc:prod(num,num→prod(I,Z)). fst(snd(r(snd(c,0))))")
				g := c.TermAs[Fun[liftPath, M]]("λc:prod(num,num→prod(I,Z)). fst(snd(snd(r(snd(c,0)))))")
				h := c.TermAs[Fun[liftPath, M]]("λc:prod(num,num→prod(I,Z)). fst(snd(snd(snd(r(snd(c,0))))))")
				k := c.TermAs[Fun[liftPath, M]]("λc:prod(num,num→prod(I,Z)). snd(snd(snd(snd(r(snd(c,0))))))")
				c.Do(Unfold(godement_trees.GodementCombinationDef))
				c.Take(o)
				c.Take(z)
				c.Take(g)
				c.Take(h)
				c.Take(k)
				c.FixAs[liftPath]("c")
				c.FixAs[Nat]("L")
				path := c.Assume()
				length := c.Have(
					"the path has exactly one lift",
					"L=1 ∧ L-1=0 ∧ L=0+1",
					ByArith(path))
				p := c.TermAs[liftPath]("c")
				instance := godement_trees.GodementSinglePath.At(X, P, U, o, p)
				q, at := c.ObtainAs[pointLift](
					"write the path as the singleton of its lift",
					"∃q:prod(I,Z). q∈godement_lifts(X,P,U) ∧ c=«singlePath»(q)",
					By(path, length, instance))
				entry := c.Have(
					"the first entry of c is q",
					"snd(c,0)=q",
					By(
						Normalized,
						at,
						pairs.Snd.At(c.TermAs[Nat]("1"), c.TermAs[Fun[Nat, pointLift]]("tuple_single(q)")),
						carrier.SingleEntry.At(q)))
				data := c.Have(
					"the chosen refinement data at q satisfy the leaf equation",
					"«refinesLeaves»(q,r(q))",
					By(at, chosen.At(q)))
				c.Show(
					"the chosen data provide a tree refinement",
					By(
						Normalized,
						length,
						at,
						entry,
						data,
						godement_trees.GodementPushSinglePath.At(a, g, q),
						godement_trees.GodementPushSinglePath.At(a, h, q),
						godement_trees.GodementPushSinglePath.At(a, k, q)))
			})
	}),
})}

// godementLeafEquation — three trees of degree 0 have a common refinement at a
// lift on which their leaf sections satisfy u·s + v·t = r exactly when their
// germs at the lift do.
var godementLeafEquation = godementLeafEquationThm{family.Add(registry.ProofEntry{
	Name: "godementLeafEquation",
	Key:  "prop_d007e3d0387fd599",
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
			"∀q:prod(I,Z). " +
			"∀u v:B. " +
			"∀σ τ ρ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))).",
		Hypotheses: []string{
			"«sitePoints»",
			"module_site_presheaf(R,C,F,res)",
			"q∈godement_lifts(X,P,U)",
			"u∈R.carrier",
			"v∈R.carrier",
			"σ∈godement_trees(C,X,P,F,0,U)",
			"τ∈godement_trees(C,X,P,F,0,U)",
			"ρ∈godement_trees(C,X,P,F,0,U)",
		},
		Conclusion: "(∃w:prod(A,prod(Z,prod(M,prod(M,M)))). «refinesLeaves»(q,w)) ⇔ " +
			"«germAtLeaf»(«resultLeaf»)=«stalkAt».add( " +
			"    «stalkAt».smul(u,«germAtLeaf»(«leftLeaf»)),«stalkAt».smul(v,«germAtLeaf»(«rightLeaf»)))",
		Abbrev: Abbrev{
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
			{Name: "germAt", Text: "site_germ(C,P(fst(q)),a(fst(q)),λW:A. F(W).carrier,res)"},
			{Name: "stalkAt", Text: "site_stalk(C,P(fst(q)),a(fst(q)),F,res)"},
			{Name: "germAtLeaf", Text: "λw:prod(A,prod(Z,D)). «germAt»(fst(w),fst(snd(w)),snd(snd(w)))"},
			{Name: "leftLeaf", Text: "σ(«singlePath»(q))"},
			{Name: "rightLeaf", Text: "τ(«singlePath»(q))"},
			{Name: "resultLeaf", Text: "ρ(«singlePath»(q))"},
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
		q *Expr[pointLift],
		u, v *Expr[B],
		σ, τ, ρ *Expr[germTree],
		given Fact,
	) {
		h := b.Conjuncts(
			given,
			"each member of the family is a point",
			"the module presheaf",
			"an active lift",
			"first scalar",
			"second scalar",
			"first tree",
			"second tree",
			"result tree")
		index := b.Have(
			"the active lift has a point index",
			"fst(q)∈X",
			BySets(h[2], godement_trees.GodementLiftsDef.At(X, P, U)))
		points := h[0]
		point := b.Have(
			"the active lift indexes a point of the site",
			"site_point(C,J,P(fst(q)),a(fst(q)))",
			By(index, points.At(b.TermAs[I]("fst(q)"))))
		copresheaf := b.Have(
			"this point has its covariant lift functor",
			"site_copresheaf(C,P(fst(q)),a(fst(q)))",
			By(site_points.FilteringFunctor.Read(site_points.SitePointFiltering.Read(point))))
		baseCategory := b.Have(
			"the lift functor is defined on the category",
			"category(C)",
			By(copresheaf, site_points.SiteCopresheafDef))

		leftLaws := b.Have(
			"every leaf of the left tree is a valid representative of a germ",
			Statement{
				Binders: "∀p:prod(I,Z).",
				Hypotheses: []string{
					"p∈godement_lifts(X,P,U)",
				},
				Conclusion: "fst(σ(«singlePath»(p)))∈C.objects ∧ " +
					"fst(snd(σ(«singlePath»(p))))∈P(fst(p),fst(σ(«singlePath»(p)))) ∧ " +
					"snd(snd(σ(«singlePath»(p))))∈F(fst(σ(«singlePath»(p)))).carrier",
			},
			By(h[5], godement_trees.GodementDegreeZeroTrees.At(C, X, P, F, U, σ)))
		validσ := b.Have(
			"the leaf of the left tree at the active lift is valid",
			"fst(«leftLeaf»)∈C.objects ∧ "+
				"fst(snd(«leftLeaf»))∈P(fst(q),fst(«leftLeaf»)) ∧ "+
				"snd(snd(«leftLeaf»))∈F(fst(«leftLeaf»)).carrier",
			By(h[2], leftLaws.At(q)))
		Uσ := b.TermAs[A]("fst(«leftLeaf»)")
		xσ := b.TermAs[Z]("fst(snd(«leftLeaf»))")
		sσ := b.TermAs[D]("snd(snd(«leftLeaf»))")
		rightLaws := b.Have(
			"every leaf of the right tree is a valid representative of a germ",
			Statement{
				Binders: "∀p:prod(I,Z).",
				Hypotheses: []string{
					"p∈godement_lifts(X,P,U)",
				},
				Conclusion: "fst(τ(«singlePath»(p)))∈C.objects ∧ " +
					"fst(snd(τ(«singlePath»(p))))∈P(fst(p),fst(τ(«singlePath»(p)))) ∧ " +
					"snd(snd(τ(«singlePath»(p))))∈F(fst(τ(«singlePath»(p)))).carrier",
			},
			By(h[6], godement_trees.GodementDegreeZeroTrees.At(C, X, P, F, U, τ)))
		validτ := b.Have(
			"the leaf of the right tree at the active lift is valid",
			"fst(«rightLeaf»)∈C.objects ∧ "+
				"fst(snd(«rightLeaf»))∈P(fst(q),fst(«rightLeaf»)) ∧ "+
				"snd(snd(«rightLeaf»))∈F(fst(«rightLeaf»)).carrier",
			By(h[2], rightLaws.At(q)))
		Uτ := b.TermAs[A]("fst(«rightLeaf»)")
		xτ := b.TermAs[Z]("fst(snd(«rightLeaf»))")
		sτ := b.TermAs[D]("snd(snd(«rightLeaf»))")
		resultLaws := b.Have(
			"every leaf of the result tree is a valid representative of a germ",
			Statement{
				Binders: "∀p:prod(I,Z).",
				Hypotheses: []string{
					"p∈godement_lifts(X,P,U)",
				},
				Conclusion: "fst(ρ(«singlePath»(p)))∈C.objects ∧ " +
					"fst(snd(ρ(«singlePath»(p))))∈P(fst(p),fst(ρ(«singlePath»(p)))) ∧ " +
					"snd(snd(ρ(«singlePath»(p))))∈F(fst(ρ(«singlePath»(p)))).carrier",
			},
			By(h[7], godement_trees.GodementDegreeZeroTrees.At(C, X, P, F, U, ρ)))
		validρ := b.Have(
			"the leaf of the result tree at the active lift is valid",
			"fst(«resultLeaf»)∈C.objects ∧ "+
				"fst(snd(«resultLeaf»))∈P(fst(q),fst(«resultLeaf»)) ∧ "+
				"snd(snd(«resultLeaf»))∈F(fst(«resultLeaf»)).carrier",
			By(h[2], resultLaws.At(q)))
		Uρ := b.TermAs[A]("fst(«resultLeaf»)")
		xρ := b.TermAs[Z]("fst(snd(«resultLeaf»))")
		sρ := b.TermAs[D]("snd(snd(«resultLeaf»))")
		pointP := b.TermAs[Fun[A, Set[Z]]]("P(fst(q))")
		pointA := b.TermAs[Fun2[M, Z, Z]]("a(fst(q))")
		equivalence := b.Have(
			"packing the common refinement preserves exactly the pointwise section equation",
			"(∃w:prod(A,prod(Z,prod(M,prod(M,M)))). «refinesLeaves»(q,w)) ⇔ "+
				"∃g h k:M. ∃z:Z. "+
				"    site_point_span( "+
				"        C,P(fst(q)),a(fst(q)),fst(«leftLeaf»),fst(snd(«leftLeaf»)),fst(«rightLeaf»),fst(snd(«rightLeaf»)),g,h,z) ∧ "+
				"    k∈C.morphisms ∧ "+
				"    C.source(k)=C.source(g) ∧ "+
				"    C.target(k)=fst(«resultLeaf») ∧ "+
				"    a(fst(q),k,z)=fst(snd(«resultLeaf»)) ∧ "+
				"    res(k,snd(snd(«resultLeaf»)))=F(C.source(g)).add( "+
				"        F(C.source(g)).smul(u,res(g,snd(snd(«leftLeaf»)))),F(C.source(g)).smul(v,res(h,snd( "+
				"                    snd(«rightLeaf»)))))",
			Derive(func(c *Argument) {
				c.Iff()
				c.Forward(
					"the packed refinement supplies the three arrows and lift",
					func(d *Argument, packed Fact) {
						_, fiber := d.UnpackAs[leafRefinement](packed, "w")
						g, h, k :=
							d.TermAs[M]("«leftArrow»(w)"), d.TermAs[M]("«rightArrow»(w)"), d.TermAs[M]("«resultArrow»(w)")
						z := d.TermAs[Z]("«leafLift»(w)")
						d.Take(g)
						d.Take(h)
						d.Take(k)
						d.Take(z)
						d.Show(
							"the projections give the pointed span and the result equation",
							By(fiber, site_points.SitePointSpanDef.At(C, pointP, pointA, Uσ, xσ, Uτ, xτ, g, h, z)))
					})
				c.Backward(
					"pack the common source, the lift, and the three arrows",
					func(d *Argument, equation Fact) {
						g, _, _, _, fiber := d.Unpack4As[M, M, M, Z](equation, "g", "h", "k", "z")
						w := d.TermAs[leafRefinement]("(C.source(g),z,g,h,k)")
						d.Take(w)
						span := d.Have(
							"the first two arrows form a pointed span",
							"site_point_span( "+
								"    C,P(fst(q)),a(fst(q)),fst(«leftLeaf»),fst(snd(«leftLeaf»)),fst(«rightLeaf»),fst(snd(«rightLeaf»)),g,h,z)",
							By(fiber))
						properties := d.Unfolded(span, site_points.SitePointSpanDef)
						object := d.Have(
							"the common neighbourhood is an object of the category",
							"C.source(g)∈C.objects",
							By(properties, category.MorphismEnds.Read(baseCategory).AsFact().At(g)))
						d.Show(
							"the packed data give the defining pointwise equation",
							Simp(Fwd(pairs.Fst), Fwd(pairs.Snd)),
							By(properties, fiber, object))
					})
			}))
		b.Show(
			"the common refinement criterion is the stalk equation",
			By(
				equivalence,
				point,
				h[1],
				h[3],
				h[4],
				validσ,
				validτ,
				validρ,
				At(
					site_points.GermCombinationEquation,
					R,
					C,
					J,
					pointP,
					pointA,
					F,
					res,
					Uσ,
					Uτ,
					Uρ,
					xσ,
					xτ,
					xρ,
					u,
					v,
					sσ,
					sτ,
					sρ)))
	}),
})}

// godementLeafFamilies — every family of germs over an object is the family of
// germs of a tree of degree 0, its leaves chosen representatives of the germs.
var godementLeafFamilies = godementLeafFamiliesThm{family.Add(registry.ProofEntry{
	Name: "godementLeafFamilies",
	Key:  "prop_381718a6f40a8926",
	Reading: "A degree-zero tree gives a family of germs, and every " +
		"such family admits a tree of representatives by choice on its lifts.",
	Build: family.Theorem(Statement{
		Binders: "∀C:category_ops(A,M). " +
			"∀X:set(I). " +
			"∀P:(I→A→set(Z)). " +
			"∀a:(I→M→Z→Z). " +
			"∀F:(A→module_ops(B,D)). " +
			"∀res:(M→D→D). " +
			"∀U:A.",
		Conclusion: "(∀τ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
			"    τ∈godement_trees(C,X,P,F,0,U) ⇒ «germsOfTree»(τ)∈godement_sheaf(C,X,P,a,F,res,U).carrier) ∧ " +
			"(∀s:(prod(I,Z)→set(prod(A,prod(Z,D)))). " +
			"    s∈godement_sheaf(C,X,P,a,F,res,U).carrier ⇒ " +
			"    ∃τ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
			"        τ∈godement_trees(C,X,P,F,0,U) ∧ «germsOfTree»(τ)=s)",
		Abbrev: Abbrev{
			{Name: "repGerm", Text: "λq:prod(I,Z). λw:prod(A,prod(Z,D)). " +
				"    site_germ(C,P(fst(q)),a(fst(q)),λW:A. F(W).carrier,res,fst(w),fst(snd(w)),snd(snd(w)))"},
			{Name: "germsOfTree", Text: "λτ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). λq:prod(I,Z). " +
				"    COND(q∈godement_lifts(X,P,U),«repGerm»(q,τ(«singlePath»(q))),site_stalk( " +
				"            C,P(fst(q)),a(fst(q)),F,res).zero)"},
			{Name: "repValid", Text: "λq:prod(I,Z). λw:prod(A,prod(Z,D)). " +
				"    fst(w)∈C.objects ∧ fst(snd(w))∈P(fst(q),fst(w)) ∧ snd(snd(w))∈F(fst(w)).carrier"},
		},
	}, func(
		b *Argument,
		C *Expr[CategoryOps[A, M]],
		X *Expr[Set[I]],
		P *Expr[Fun3[I, A, Z, Bool]],
		a *Expr[Fun3[I, M, Z, Z]],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		U *Expr[A],
	) {
		b.Show(
			"the families of germs are exactly the families represented by degree-zero trees",
			SplitConjAll(
				Case(
					"a lawful tree gives a family of germs",
					Derive(func(c *Argument) {
						τ := c.FixAs[germTree]("τ")
						tree := c.Assume()
						valid := c.Have(
							"each leaf is a representative of a germ at its point",
							"∀q:prod(I,Z). q∈godement_lifts(X,P,U) ⇒ «repValid»(q,τ(«singlePath»(q)))",
							By(tree, godement_trees.GodementDegreeZeroTrees.At(C, X, P, F, U, τ)))
						germValues := c.Have(
							"at every lift the chosen representative contributes a stalk element",
							Statement{
								Binders: "∀q:prod(I, Z).",
								Hypotheses: []string{
									"q ∈ godement_lifts(X, P, U)",
								},
								Conclusion: "«repGerm»(q, τ(«singlePath»(q))) ∈ " +
									"site_stalk(C, P(fst(q)), a(fst(q)), F, res).carrier",
							},
							Derive(func(d *Argument) {
								q := d.FixAs[pointLift]("q")
								active := d.Assume()
								rep := d.Have(
									"the representative lies over an object and has a section",
									"«repValid»(q,τ(«singlePath»(q)))",
									By(active, valid.At(q)))
								d.Show(
									"the carrier contains the germ of this representative",
									By(
										rep,
										site_points.InSiteStalk.At(
											C,
											d.TermAs[Fun[A, Set[Z]]]("P(fst(q))"),
											d.TermAs[Fun2[M, Z, Z]]("a(fst(q))"),
											F,
											res,
											d.TermAs[pointGerm]("«repGerm»(q,τ(«singlePath»(q)))"))))
							}))
						correct := c.Have(
							"the normalized family has the required active and inactive coordinates",
							"(∀q:prod(I,Z). "+
								"    q∈godement_lifts(X,P,U) ⇒ "+
								"    «germsOfTree»(τ,q)∈site_stalk(C,P(fst(q)),a(fst(q)),F,res).carrier) ∧ "+
								"(∀q:prod(I,Z). "+
								"    q∉godement_lifts(X,P,U) ⇒ «germsOfTree»(τ,q)=site_stalk(C,P(fst(q)),a(fst(q)),F,res).zero)",
							SplitConjAll(
								Case(
									"the active coordinates take their germ values",
									Derive(func(d *Argument) {
										q := d.FixAs[pointLift]("q")
										d.Show(
											"the conditional reads the germ at an active coordinate",
											By(d.Assume(), germValues.At(q)))
									})),
								Case(
									"inactive coordinates take the stalk zero",
									StripQuant(),
									StripImp(),
									Basic()),
							))
						c.Show(
							"the coordinate conditions hold on lifts and off lifts",
							By(
								correct,
								godement_germ_families.GodementFamilyMembership.At(
									C, X, P, a, F, res, U, c.TermAs[germFamily]("«germsOfTree»(τ)"))))
					})),
				Case(
					"each family has a tree of representatives",
					Derive(func(c *Argument) {
						s := c.FixAs[germFamily]("s")
						section := c.Assume()
						active := c.Have(
							"the value at each lift belongs to its stalk",
							"∀q:prod(I,Z). q∈godement_lifts(X,P,U) ⇒ s(q)∈site_stalk(C,P(fst(q)),a(fst(q)),F,res).carrier",
							By(section, godement_germ_families.GodementFamilyMembership.At(C, X, P, a, F, res, U, s)))
						inactive := c.Have(
							"the family has the prescribed zero at every inactive index",
							"∀q:prod(I,Z). q∉godement_lifts(X,P,U) ⇒ s(q)=site_stalk(C,P(fst(q)),a(fst(q)),F,res).zero",
							By(section, godement_germ_families.GodementFamilyMembership.At(C, X, P, a, F, res, U, s)))
						canChoose := c.Have(
							"at every lift there is a valid representative of the value",
							Statement{
								Binders: "∀q:prod(I, Z).",
								Hypotheses: []string{
									"q ∈ godement_lifts(X, P, U)",
								},
								Conclusion: "∃w:prod(A, prod(Z, D)). «repValid»(q, w) ∧ «repGerm»(q, w) = s(q)",
							},
							Derive(func(d *Argument) {
								q := d.FixAs[pointLift]("q")
								on := d.Assume()
								_, _, _, rep := d.Obtain3As[A, Z, D](
									"choose a representative of the stalk section",
									"∃W:A.∃z:Z.∃t:D. "+
										"    s(q)=site_germ(C,P(fst(q)),a(fst(q)),λW:A. F(W).carrier,res,W,z,t) ∧ "+
										"    W∈C.objects ∧ "+
										"    z∈P(fst(q),W) ∧ "+
										"    t∈F(W).carrier",
									By(
										on,
										active.At(q),
										site_points.InSiteStalk.At(C, d.TermAs[Fun[A, Set[Z]]]("P(fst(q))"),
											d.TermAs[Fun2[M, Z, Z]]("a(fst(q))"), F, res, d.TermAs[pointGerm]("s(q)"))))
								d.Take(d.TermAs[germRepresentative]("(W,z,t)"))
								d.Show(
									"pack the object, lift and section as a representative",
									Simp(Fwd(pairs.Fst), Fwd(pairs.Snd)),
									By(rep))
							}))
						predicate := c.TermAs[Fun2[pointLift, germRepresentative, Bool]](
							"λq:prod(I,Z). λw:prod(A,prod(Z,D)). «repValid»(q,w) ∧ «repGerm»(q,w)=s(q)")
						_, representatives := c.ObtainAs[Fun[pointLift, germRepresentative]](
							"choose a family of representatives",
							"∃r:(prod(I,Z)→prod(A,prod(Z,D))). ∀q:prod(I,Z). "+
								"    q∈godement_lifts(X,P,U) ⇒ «repValid»(q,r(q)) ∧ «repGerm»(q,r(q))=s(q)",
							By(canChoose, functions.ChooseOn.At(predicate, c.TermAs[Set[pointLift]]("godement_lifts(X,P,U)"))))
						τ := c.TermAs[germTree]("λc:prod(num,num→prod(I,Z)). r(snd(c,0))")
						single := c.Have(
							"the singleton path reads its own chosen representative",
							"∀q:prod(I,Z). r(snd(«singlePath»(q),0))=r(q)",
							Simp(Fwd(pairs.Snd), Fwd(carrier.SingleEntry)),
							Basic())
						tree := c.Have(
							"the chosen representatives form a degree-zero tree",
							"(λc:prod(num,num→prod(I,Z)). r(snd(c,0)))∈godement_trees(C,X,P,F,0,U)",
							Derive(func(d *Argument) {
								leaves := d.Have(
									"the representatives make lawful leaves",
									"∀q:prod(I,Z). q∈godement_lifts(X,P,U) ⇒ «repValid»(q,r(snd(«singlePath»(q),0)))",
									By(single, representatives))
								d.Show(
									"the degree-zero tree condition reads exactly these leaves",
									By(leaves, godement_trees.GodementDegreeZeroTrees.At(C, X, P, F, U, τ)))
							}))
						c.Take(τ)
						c.Show(
							"the family of germs of the chosen tree is the original family",
							SplitConjAll(
								Case(
									"the representative family is a lawful tree",
									By(tree)),
								Case(
									"both families have the same values at all coordinates",
									Funext(),
									Derive(func(d *Argument) {
										q := d.FixAs[pointLift]("q")
										value := d.Have(
											"the value at the coordinate is the original stalk section",
											"«germsOfTree»(λc:prod(num,num→prod(I,Z)). r(snd(c,0)),q)=s(q)",
											By(representatives.At(q), inactive.At(q), single.At(q)))
										d.Show(
											"the families agree as functions at this coordinate",
											By(value))
									})),
							))
					})),
			))
	}),
})}

type sourceSubtreeGerm = Set[Prod[A, Prod[Z, treeClass]]]

type sourceSubtreeFamily = Fun[pointLift, sourceSubtreeGerm]

// godementZeroCombinationValues — a combination of trees of degree 0 is the
// same combination of their families of leaf germs.
var godementZeroCombinationValues = godementZeroCombinationValuesThm{family.Add(registry.ProofEntry{
	Name: "godementZeroCombinationValues",
	Key:  "prop_912a3b36fd6fd2ee",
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
			"∀u v:B. " +
			"∀σ τ ρ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))).",
		Hypotheses: []string{
			"«sitePoints»",
			"module_site_presheaf(R,C,F,res)",
			"u∈R.carrier",
			"v∈R.carrier",
			"σ∈«zeroTrees»",
			"τ∈«zeroTrees»",
			"ρ∈«zeroTrees»",
		},
		Conclusion: "(«zeroCombine»(u,σ,v,τ,ρ) ⇔ " +
			"    «treeGerms»(ρ)=«zeroFamily».add(«zeroFamily».smul(u,«treeGerms»(σ)),«zeroFamily».smul( " +
			"            v,«treeGerms»(τ))))",
		Abbrev: Abbrev{
			{Name: "germFactors", Text: "λq:prod(I,Z). site_stalk(C,P(fst(q)),a(fst(q)),F,res)"},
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
			{Name: "zeroTrees", Text: "godement_trees(C,X,P,F,0,U)"},
			{Name: "zeroCombine", Text: "godement_combination(C,X,P,a,F,res,0,U)"},
			{Name: "zeroFamily", Text: "godement_sheaf(C,X,P,a,F,res,U)"},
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
			"each index is a point",
			"the module presheaf")
		coordinateFormula := b.Have(
			"the product combination has its pointwise germ formula",
			"∀u v:B. ∀σ τ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). ∀q:prod(I,Z). "+
				"    «zeroFamily».add(«zeroFamily».smul(u,«treeGerms»(σ)),«zeroFamily».smul(v,«treeGerms»(τ)),q) = "+
				"    COND( "+
				"        q∈godement_lifts(X,P,U),«germFactors»(q).add(«germFactors»(q).smul(u,«leafGerm»(σ,q)),«germFactors»(q).smul(v,«leafGerm»(τ,q))),«germFactors»( "+
				"            q).zero)",
			Derive(func(c *Argument) {
				c.FixAs[B]("u")
				c.FixAs[B]("v")
				c.FixAs[germTree]("σ")
				c.FixAs[germTree]("τ")
				c.FixAs[pointLift]("q")
				c.Cases(c.Term("q∈godement_lifts(X,P,U)"))
				c.When(
					"the coordinate is active",
					func(d *Argument, active Fact) {
						d.Show(
							"the conditional product reads the two leaf germs",
							Simp(
								Fwd(godement_germ_families.GodementSheafDef),
								Fwd(function_module.IndexedProductModuleDef),
								Fwd(module_record.ModAddDef),
								Fwd(module_record.ModSmulDef),
								Fwd(active)),
							Basic())
					})
				c.Otherwise(
					"the coordinate is inactive",
					func(d *Argument, inactive Fact) {
						d.Show(
							"the conditional product reads the prescribed zero",
							Simp(
								Fwd(godement_germ_families.GodementSheafDef),
								Fwd(function_module.IndexedProductModuleDef),
								Fwd(module_record.ModAddDef),
								Fwd(module_record.ModSmulDef),
								Fwd(inactive)),
							Basic())
					})
			}))
		coordinates := b.Have(
			"on active lifts, the product combines the three germ families coordinatewise",
			"∀u v:B. ∀σ τ ρ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). "+
				"    («treeGerms»(ρ)=«zeroFamily».add(«zeroFamily».smul(u,«treeGerms»(σ)),«zeroFamily».smul( "+
				"                v,«treeGerms»(τ)))) ⇔ "+
				"    (∀q:prod(I,Z). "+
				"        q∈godement_lifts(X,P,U) ⇒ "+
				"        «leafGerm»(ρ,q)=«germFactors»(q).add( "+
				"            «germFactors»(q).smul(u,«leafGerm»(σ,q)),«germFactors»(q).smul(v,«leafGerm»(τ,q))))",
			Derive(func(c *Argument) {
				u, v := c.FixAs[B]("u"), c.FixAs[B]("v")
				sigma, tau := c.FixAs[germTree]("σ"), c.FixAs[germTree]("τ")
				c.FixAs[germTree]("ρ")
				c.Iff()
				c.Forward(
					"read the equality at an active coordinate",
					func(d *Argument, equality Fact) {
						q := d.FixAs[pointLift]("q")
						active := d.Assume()
						at := d.Have(
							"evaluate the equality at the specified lift",
							"«treeGerms»(ρ,q)=«zeroFamily».add( "+
								"    «zeroFamily».smul(u,«treeGerms»(σ)),«zeroFamily».smul(v,«treeGerms»(τ)),q)",
							equality.CongrArg(d.Term("λh:(prod(I,Z)→set(prod(A,prod(Z,D)))). h(q)")),
							Basic())
						d.Show(
							"at that coordinate the conditional products read the given germs",
							By(at, active, coordinateFormula.At(u, v, sigma, tau, q)))
					})
				c.Backward(
					"the active equalities and the inactive zeros give equality of functions",
					func(d *Argument, pointwise Fact) {
						d.Do(Funext())
						q := d.FixAs[pointLift]("q")
						d.Show(
							"at each coordinate the two functions take the same value",
							By(pointwise.At(q), coordinateFormula.At(u, v, sigma, tau, q)))
					})
			}))
		b.Show(
			"the tree combination relation computes the linear combination of value families",
			Derive(func(c *Argument) {
				u, v := c.FixAs[B]("u"), c.FixAs[B]("v")
				sigma, tau, rho := c.FixAs[germTree]("σ"), c.FixAs[germTree]("τ"), c.FixAs[germTree]("ρ")
				in := c.Assume()
				law := godementZeroCombination.At(C, X, P, a, F, res, U, u, v, sigma, tau, rho)
				pointwise := At(godementLeafEquation, R, C, J, X, P, a, F, res, U)
				fibers := c.Have(
					"at each lift the germ equation is the equation on a common refinement",
					Statement{
						Binders: "∀q:prod(I, Z).",
						Hypotheses: []string{
							"q ∈ godement_lifts(X,P,U)",
						},
						Conclusion: "(∃w:prod(A, prod(Z, prod(M, prod(M, M)))). «refinesLeaves»(q, w)) ⇔ " +
							"«leafGerm»(ρ, q) = " +
							"«germFactors»(q).add(«germFactors»(q).smul(u, «leafGerm»(σ, q)), " +
							"    «germFactors»(q).smul(v, «leafGerm»(τ, q)))",
					},
					Derive(func(d *Argument) {
						q := d.FixAs[pointLift]("q")
						d.Show(
							"use the pointwise refinement criterion",
							By(h[0], h[1], in, d.Assume(), pointwise.At(q, u, v, sigma, tau, rho)))
					}))
				c.Iff()
				c.Forward(
					"a combination of trees gives the germ equation at each lift",
					func(d *Argument, combination Fact) {
						refinements := d.Have(
							"the tree combination gives a pointwise refinement",
							Statement{
								Binders: "∀q:prod(I, Z).",
								Hypotheses: []string{
									"q ∈ godement_lifts(X, P, U)",
								},
								Conclusion: "∃w:prod(A, prod(Z, prod(M, prod(M, M)))). «refinesLeaves»(q, w)",
							},
							By(combination, law))
						germs := d.Have(
							"the refinement gives the equation of germ values",
							Statement{
								Binders: "∀q:prod(I, Z).",
								Hypotheses: []string{
									"q ∈ godement_lifts(X, P, U)",
								},
								Conclusion: "«leafGerm»(ρ, q) = " +
									"«germFactors»(q).add(«germFactors»(q).smul(u, «leafGerm»(σ, q)), " +
									"    «germFactors»(q).smul(v, «leafGerm»(τ, q)))",
							},
							Derive(func(e *Argument) {
								q := e.FixAs[pointLift]("q")
								active := e.Assume()
								local := e.Have(
									"there is a refinement witnessing the equation at this lift",
									"∃w:prod(A,prod(Z,prod(M,prod(M,M)))). «refinesLeaves»(q,w)",
									By(active, refinements.At(q)))
								e.Show(
									"the common refinement gives the germ equation",
									By(active, local, fibers.At(q)))
							}))
						d.Show(
							"the product module combines the coordinate equations",
							By(germs, coordinates.At(u, v, sigma, tau, rho)))
					})
				c.Backward(
					"the family equation gives a refinement at every lift",
					func(d *Argument, values Fact) {
						germs := d.Have(
							"the equation of families gives a germ equation at each lift",
							Statement{
								Binders: "∀q:prod(I, Z).",
								Hypotheses: []string{
									"q ∈ godement_lifts(X, P, U)",
								},
								Conclusion: "«leafGerm»(ρ, q) = " +
									"«germFactors»(q).add(«germFactors»(q).smul(u, «leafGerm»(σ, q)), " +
									"    «germFactors»(q).smul(v, «leafGerm»(τ, q)))",
							},
							By(values, coordinates.At(u, v, sigma, tau, rho)))
						refinements := d.Have(
							"the coordinate equations admit pointed refinements",
							Statement{
								Binders: "∀q:prod(I, Z).",
								Hypotheses: []string{
									"q ∈ godement_lifts(X, P, U)",
								},
								Conclusion: "∃w:prod(A, prod(Z, prod(M, prod(M, M)))). «refinesLeaves»(q, w)",
							},
							Derive(func(e *Argument) {
								q := e.FixAs[pointLift]("q")
								active := e.Assume()
								local := e.Have(
									"the three germ values satisfy the linear equation",
									"«leafGerm»(ρ,q)=«germFactors»(q).add(«germFactors»(q).smul(u,«leafGerm»(σ,q)),«germFactors»( "+
										"        q).smul(v,«leafGerm»(τ,q)))",
									By(active, germs.At(q)))
								e.Show(
									"the germ equation has a common refinement",
									By(active, local, fibers.At(q)))
							}))
						d.Show(
							"pointwise refinements give the tree combination",
							By(refinements, law))
					})
			}))
	}),
})}

// godementZeroFiberValues — the family of leaf germs read off the fiber of a
// family of germs over the trees of degree 0 is that family.
var godementZeroFiberValues = godementZeroFiberValuesThm{family.Add(registry.ProofEntry{
	Name: "godementZeroFiberValues",
	Key:  "prop_e1b69e78f56e4c6a",
	Build: family.Theorem(Statement{
		Binders: "∀C:category_ops(A,M). " +
			"∀X:set(I). " +
			"∀P:(I→A→set(Z)). " +
			"∀a:(I→M→Z→Z). " +
			"∀F:(A→module_ops(B,D)). " +
			"∀res:(M→D→D). " +
			"∀U:A. " +
			"∀τ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))).",
		Hypotheses: []string{"τ∈«zeroTrees»"},
		Conclusion: "«germsOfLeaves»(«valueFiber»(«treeGerms»(τ)))=«treeGerms»(τ)",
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
			{Name: "valueFiber", Text: "λs:(prod(I,Z)→set(prod(A,prod(Z,D)))). " +
				"    {τ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))) | τ∈«zeroTrees» ∧ «treeGerms»(τ)=s}"},
		},
	}, func(b *Argument, _ *Expr[CategoryOps[A, M]], _ *Expr[Set[I]], _ *Expr[Fun3[I, A, Z, Bool]],
		_ *Expr[Fun3[I, M, Z, Z]], _ *Arrow[A, ModuleOps[B, D]], _ *Arrow2[M, D, D], _ *Expr[A],
	) {
		lifts := b.TermAs[Set[pointLift]]("godement_lifts(X,P,U)")
		b.Show(
			"a nonempty fiber reads the value of its representative",
			Derive(func(c *Argument) {
				tau := c.FixAs[germTree]("τ")
				in := c.Assume()
				fiber := c.TermAs[treeClass]("«valueFiber»(«treeGerms»(τ))")
				nonempty := c.Have(
					"the fiber contains its representative",
					"∃σ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). σ∈«valueFiber»(«treeGerms»(τ))",
					Derive(func(d *Argument) {
						d.Take(tau)
						d.Show(
							"the tree lies in its own fiber",
							BySets(in))
					}))
				fixed := c.Have(
					"all trees in the fiber give the same germ at each active lift",
					"∀σ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). "+
						"    σ∈«valueFiber»(«treeGerms»(τ)) ⇒ "+
						"    (∀q:prod(I,Z). q∈godement_lifts(X,P,U) ⇒ «leafGerm»(σ,q)=«treeGerms»(τ,q))",
					Derive(func(d *Argument) {
						d.FixAs[germTree]("σ")
						fiberIn := d.Assume()
						equal := d.Have(
							"the fiber has one common family",
							"«treeGerms»(σ)=«treeGerms»(τ)",
							BySets(fiberIn))
						d.FixAs[pointLift]("q")
						active := d.Assume()
						at := d.Have(
							"the two families agree when evaluated at the lift",
							"«treeGerms»(σ,q)=«treeGerms»(τ,q)",
							equal.CongrArg(d.Term("λh:(prod(I,Z)→set(prod(A,prod(Z,D)))). h(q)")),
							Basic())
						d.Show(
							"at an active lift the tree family reads the germ",
							By(at, active))
					}))
				inactive := c.Have(
					"outside the lifts the family takes the stalk zero",
					"∀q:prod(I,Z). q∉godement_lifts(X,P,U) ⇒ «treeGerms»(τ,q)=«germFactors»(q).zero",
					StripQuant(),
					StripImp(),
					Basic())
				c.Show(
					"the union at each active lift recovers the common germ",
					By(
						nonempty,
						fixed,
						inactive,
						set_algebra.UnionsOfAgreeingFamilies.At(
							lifts,
							fiber,
							c.TermAs[Fun2[germTree, pointLift, pointGerm]]("«leafGerm»"),
							c.TermAs[germFamily]("λq:prod(I,Z). «germFactors»(q).zero"),
							c.TermAs[germFamily]("«treeGerms»(τ)"))))
			}))
	}),
})}

// GodementZeroClassValues — the class of a tree of degree 0 is the fiber of
// its family of leaf germs, and reading the germs of the class gives that
// family back.
var GodementZeroClassValues = godementZeroClassValuesThm{family.Add(registry.ProofEntry{
	Name: "GodementZeroClassValues",
	Key:  "prop_33e7fb75c00f8b91",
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
			"∀τ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))).",
		Hypotheses: []string{
			"coverage(C,J)",
			"«sitePoints»",
			"module_site_presheaf(R,C,F,res)",
			"U∈C.objects",
			"τ∈«zeroTrees»",
		},
		Conclusion: "«leafClass»(τ)=«valueFiber»(«treeGerms»(τ)) ∧ " +
			"«germsOfLeaves»(«leafClass»(τ))=«treeGerms»(τ)",
		Abbrev: Abbrev{
			{Name: "germFactors", Text: "λq:prod(I,Z). site_stalk(C,P(fst(q)),a(fst(q)),F,res)"},
			{Name: "germFamilies", Text: "godement_sheaf(C,X,P,a,F,res)"},
			{Name: "germRestriction", Text: "godement_sheaf_restriction(C,X,P,a,F,res)"},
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
			{Name: "leafClass", Text: "godement_class(R,C,X,P,a,F,res,0,U)"},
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
			"each index is a point",
			"the module presheaf",
			"the object")
		presheaf := b.Have(
			"families of germs form a module presheaf",
			"module_site_presheaf(R,C,«germFamilies»,«germRestriction»)",
			By(
				h[0],
				h[1],
				h[2],
				site.CoverageCategory.At(C, J),
				godement_germ_families.GodementFamiliesPresheaf.At(R, C, J, X, P, a, F, res)))
		targetOn := b.Have(
			"the families of germs over this object form a module",
			"module_on(R,«zeroFamily»)",
			By(
				h[3],
				presheaf,
				site.ModuleSitePresheafDef.At(
					R,
					C,
					b.TermAs[Fun[A, ModuleOps[B, germFamily]]]("«germFamilies»"),
					b.TermAs[Fun2[M, germFamily, germFamily]]("«germRestriction»"))))
		leafFamilies := godementLeafFamilies.At(C, X, P, a, F, res, U)
		representation := b.Conjuncts(
			leafFamilies,
			"trees give families in the target carrier",
			"each target family has a representative")
		combinations := At(godementZeroCombinationValues, R, C, J, X, P, a, F, res, U)
		fibers := b.Have(
			"each tree class is the fiber of its representative's germ family",
			Statement{
				Binders: "∀τ:(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))).",
				Hypotheses: []string{
					"τ ∈ «zeroTrees»",
				},
				Conclusion: "«leafClass»(τ) = «valueFiber»(«treeGerms»(τ))",
			},
			Unfold(godement_trees.GodementClassDef),
			By(
				h[1],
				h[2],
				targetOn,
				representation[0],
				combinations,
				module_homomorphism.CombinationClassValueFiber.Inst(
					TypeBinder.BindB[B](),
					TypeBinder.BindD[germFamily](),
					TypeBinder.BindE[germTree]()).At(
					R,
					b.TermAs[ModuleOps[B, germFamily]]("«zeroFamily»"),
					b.TermAs[Set[germTree]]("«zeroTrees»"),
					b.TermAs[Fun[germTree, germFamily]]("«treeGerms»"),
					b.Term("«zeroCombine»"))))
		fiberRead := At(godementZeroFiberValues, C, X, P, a, F, res, U)
		tau := b.FixAs[germTree]("τ")
		in := b.Assume()
		fiber := b.Have(
			"the representative determines its class fiber",
			"«leafClass»(τ)=«valueFiber»(«treeGerms»(τ))",
			By(in, fibers.At(tau)))
		b.Show(
			"the class is its germ fiber and the identification reads its representative",
			SplitConj(
				Case(
					"the class is its fiber",
					By(fiber)),
				Case(
					"read the family of this fiber",
					Simp(Fwd(fiber)),
					By(in, fiberRead.At(tau))),
			))
	}),
})}

// GodementZeroClassesAgree — two trees of degree 0 with the same leaves at
// every lift have one class.
var GodementZeroClassesAgree = godementZeroClassesAgreeThm{family.Add(registry.ProofEntry{
	Name: "GodementZeroClassesAgree",
	Key:  "prop_278d760a48fc0bbb",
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
			"∀σ τ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))).",
		Hypotheses: []string{
			"coverage(C,J)",
			"«sitePoints»",
			"module_site_presheaf(R,C,F,res)",
			"U∈C.objects",
			"σ∈«zeroTrees»",
			"τ∈«zeroTrees»",
			"∀q:prod(I,Z). q∈godement_lifts(X,P,U) ⇒ σ(«singlePath»(q))=τ(«singlePath»(q))",
		},
		Conclusion: "«leafClass»(σ)=«leafClass»(τ)",
		Abbrev: Abbrev{
			{Name: "germFactors", Text: "λq:prod(I,Z). site_stalk(C,P(fst(q)),a(fst(q)),F,res)"},
			{Name: "leafGerm", Text: "λτ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). λq:prod(I,Z). " +
				"    site_germ(C,P(fst(q)),a(fst(q)),λW:A. F(W).carrier,res, " +
				"        fst(τ(«singlePath»(q))),fst(snd(τ(«singlePath»(q)))),snd(snd(τ(«singlePath»(q)))))"},
			{Name: "treeGerms", Text: "λτ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). λq:prod(I,Z). " +
				"    COND(q∈godement_lifts(X,P,U),«leafGerm»(τ,q),«germFactors»(q).zero)"},
			{Name: "zeroTrees", Text: "godement_trees(C,X,P,F,0,U)"},
			{Name: "valueFiber", Text: "λs:(prod(I,Z)→set(prod(A,prod(Z,D)))). " +
				"    {τ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))) | τ∈«zeroTrees» ∧ «treeGerms»(τ)=s}"},
			{Name: "leafClass", Text: "godement_class(R,C,X,P,a,F,res,0,U)"},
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
		σ, τ *Expr[germTree],
		given Fact,
	) {
		h := b.Conjuncts(
			given,
			"the coverage",
			"each index is a point",
			"the module presheaf",
			"the object",
			"the first tree",
			"the second tree",
			"the trees agree on active singleton paths")
		germs := b.Have(
			"the two trees give the same family of germs",
			"«treeGerms»(σ)=«treeGerms»(τ)",
			Funext(),
			Derive(func(c *Argument) {
				q := c.FixAs[pointLift]("q")
				c.Show(
					"both active germs coincide and inactive values use the same zero",
					By(h[6].At(q)))
			}))
		maps := At(GodementZeroClassValues, R, C, J, X, P, a, F, res, U)
		first := b.Have(
			"the first class is the fiber of its family",
			"«leafClass»(σ)=«valueFiber»(«treeGerms»(σ))",
			By(h[0], h[1], h[2], h[3], h[4], maps.At(σ)))
		second := b.Have(
			"the second class is the fiber of its family",
			"«leafClass»(τ)=«valueFiber»(«treeGerms»(τ))",
			By(h[0], h[1], h[2], h[3], h[5], maps.At(τ)))
		b.Show(
			"equal families have the same fiber class",
			Simp(Fwd(first), Fwd(second), Fwd(germs)),
			Basic())
	}),
})}

// godementPullLeafGerms — the family of leaf germs of a tree pulled back along
// an arrow is the restriction of the tree's family of leaf germs.
var godementPullLeafGerms = godementPullLeafGermsThm{family.Add(registry.ProofEntry{
	Name: "godementPullLeafGerms",
	Key:  "prop_6bc8965e88bbf465",
	Build: family.Theorem(Statement{
		Binders: "∀C:category_ops(A,M). " +
			"∀J:(A→set(set(M))). " +
			"∀X:set(I). " +
			"∀P:(I→A→set(Z)). " +
			"∀a:(I→M→Z→Z). " +
			"∀F:(A→module_ops(B,D)). " +
			"∀res:(M→D→D). " +
			"∀f:M. " +
			"∀τ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))).",
		Hypotheses: []string{
			"category(C)",
			"«sitePoints»",
			"f∈C.morphisms",
		},
		Conclusion: "«germs»(C.source(f),godement_tree_pull(a,f,τ)) = " +
			"«germRestriction»(f,«germs»(C.target(f),τ))",
		Abbrev: Abbrev{
			{Name: "germFactors", Text: "λq:prod(I,Z). site_stalk(C,P(fst(q)),a(fst(q)),F,res)"},
			{Name: "germRestriction", Text: "godement_sheaf_restriction(C,X,P,a,F,res)"},
			{Name: "leafGerm", Text: "λτ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). λq:prod(I,Z). " +
				"    site_germ(C,P(fst(q)),a(fst(q)),λW:A. F(W).carrier,res, " +
				"        fst(τ(«singlePath»(q))),fst(snd(τ(«singlePath»(q)))),snd(snd(τ(«singlePath»(q)))))"},
			{Name: "germs", Text: "λU:A. λτ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). λq:prod(I,Z). " +
				"    COND(q∈godement_lifts(X,P,U),«leafGerm»(τ,q),«germFactors»(q).zero)"},
		},
	}, func(b *Argument, C *Expr[CategoryOps[A, M]], J *Arrow2[A, Set[M], Bool], X *Expr[Set[I]],
		P *Expr[Fun3[I, A, Z, Bool]], a *Expr[Fun3[I, M, Z, Z]], _ *Arrow[A, ModuleOps[B, D]],
		_ *Arrow2[M, D, D], f *Expr[M], τ *Expr[germTree], given Fact,
	) {
		h := b.Conjuncts(
			given,
			"the category",
			"each index is a point",
			"the morphism")
		category := h[0]
		points := h[1]
		lifts := b.Have(
			"the lifts form a covariant functor of sets",
			"site_copresheaf(C,godement_lifts(X,P),«pushLift»)",
			By(category, points, godement_trees.GodementLiftsCopresheaf.At(C, J, X, P, a)))
		carries := b.Have(
			"an active lift is pushed to a lift of the target",
			Statement{
				Binders: "∀f:M. ∀q:prod(I, Z).",
				Hypotheses: []string{
					"f ∈ C.morphisms",
					"q ∈ godement_lifts(X,P,C.source(f))",
				},
				Conclusion: "«pushLift»(f, q) ∈ godement_lifts(X,P,C.target(f))",
			},
			By(
				lifts,
				site_points.SiteCopresheafDef.At(C, b.TermAs[Fun[A, Set[pointLift]]]("godement_lifts(X,P)"),
					b.TermAs[Fun2[M, pointLift, pointLift]]("«pushLift»"))))
		b.Do(Funext())
		q := b.FixAs[pointLift]("q")
		b.Cases(b.Term("q∈godement_lifts(X,P,C.source(f))"))
		b.When(
			"a source lift has a germ coordinate",
			func(c *Argument, active Fact) {
				pushed := c.Have(
					"the pushed source lift is active over the target",
					"«pushLift»(f,q)∈godement_lifts(X,P,C.target(f))",
					By(h[2], active, carries.At(f, q)))
				read := c.Have(
					"the pushed first lift determines the tree value",
					"godement_tree_pull(a,f,τ,«singlePath»(q))=τ(«singlePath»(«pushLift»(f,q)))",
					By(godement_trees.GodementPullSingleton.At(a, f, τ, q)))
				c.Show(
					"the tree at a source lift reads its value at the pushed target lift",
					Simp(
						Fwd(godement_germ_families.GodementSheafRestrictionDef),
						Fwd(pointed_presheaf.CopresheafPullbackDef),
						Fwd(active),
						Fwd(pushed),
						Fwd(read),
						Fwd(pairs.Fst)),
					Basic())
			})
		b.Otherwise(
			"a coordinate outside the source lifts is zero",
			func(c *Argument, inactive Fact) {
				c.Show(
					"both functions take the prescribed zero off the lifts",
					Simp(
						Fwd(godement_germ_families.GodementSheafRestrictionDef),
						Fwd(pointed_presheaf.CopresheafPullbackDef),
						Fwd(inactive)),
					Basic())
			})
	}),
})}

// godementRestrictionFibers — a map on classes that reads values through
// fibers commutes with restriction when pulling back trees does on values.
var godementRestrictionFibers = godementRestrictionFibersThm{family.Add(registry.ProofEntry{
	Name: "godementRestrictionFibers",
	Key:  "prop_23d184e4fbd0a414",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A,M). " +
			"∀X:set(I). " +
			"∀P:(I→A→set(Z)). " +
			"∀a:(I→M→Z→Z). " +
			"∀F:(A→module_ops(B,D)). " +
			"∀res:(M→D→D). " +
			"∀n:num. " +
			"∀f:M. " +
			"∀g:(A→(prod(num,num→prod(I,Z))→prod(A,prod(Z,D)))→E). " +
			"∀h:(E→E). " +
			"∀t:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))).",
		Hypotheses: []string{
			"∀s:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"    s∈«trees»(C.target(f)) ⇒ «class»(C.target(f),s)=«fiber»(C.target(f),g(C.target(f),s))",
			"∀s:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"    s∈«trees»(C.source(f)) ⇒ «class»(C.source(f),s)=«fiber»(C.source(f),g(C.source(f),s))",
			"∀s:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"    s∈«trees»(C.target(f)) ⇒ " +
				"    godement_tree_pull(a,f,s)∈«trees»(C.source(f)) ∧ " +
				"    g(C.source(f),godement_tree_pull(a,f,s))=h(g(C.target(f),s))",
			"t∈«trees»(C.target(f))",
		},
		Conclusion: "godement_restriction(R,C,X,P,a,F,res,n,f,«class»(C.target(f),t))=«class»( " +
			"    C.source(f),godement_tree_pull(a,f,t))",
		Abbrev: Abbrev{
			{Name: "trees", Text: "godement_trees(C,X,P,F,n)"},
			{Name: "class", Text: "godement_class(R,C,X,P,a,F,res,n)"},
			{Name: "fiber", Text: "λV:A. λs:E. " +
				"    {t:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))) | t∈«trees»(V) ∧ g(V,t)=s}"},
			{Name: "imageClasses", Text: "λγ:set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D)))). " +
				"    {«class»(C.source(f),godement_tree_pull(a,f,w)):set( " +
				"            (prod(num,num→prod(I,Z))→prod(A,prod(Z,D)))) | " +
				"        w:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))) | " +
				"        w∈γ}"},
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
		n *Expr[Nat],
		f *Expr[M],
		_ *Arrow2[A, germTree, E],
		_ *Arrow[E, E],
		given Fact,
	) {
		d := b.Conjuncts(
			given,
			"classes are fibers over the target",
			"classes are fibers over the source",
			"pullbacks are trees with the pulled value")
		t := b.FixAs[germTree]("t")
		valid := b.Assume()
		represented := b.Have(
			"the target class is the fiber of the initial value",
			"«class»(C.target(f),t)=«fiber»(C.target(f),g(C.target(f),t))",
			By(valid, d[0].At(t)))
		chosen := b.Have(
			"the chosen representative belongs to that fiber",
			"t∈«class»(C.target(f),t)",
			BySets(valid, represented))
		pullT := b.TermAs[germTree]("godement_tree_pull(a,f,t)")
		pullValid := b.Have(
			"the chosen tree pulls back to a tree of the common restricted value",
			"godement_tree_pull(a,f,t)∈«trees»(C.source(f)) ∧ "+
				"g(C.source(f),godement_tree_pull(a,f,t))=h(g(C.target(f),t))",
			By(valid, d[2].At(t)))
		pullClass := b.Have(
			"its pullback class is the fiber of the restricted value",
			"«class»(C.source(f),godement_tree_pull(a,f,t))=«fiber»(C.source(f),h(g(C.target(f),t)))",
			By(pullValid, d[1].At(pullT)))
		unique := b.Have(
			"every representative in the input class has the same pulled class",
			Statement{
				Binders: "∀w:(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))).",
				Hypotheses: []string{
					"w ∈ «class»(C.target(f), t)",
				},
				Conclusion: "«class»(C.source(f), godement_tree_pull(a,f,w)) = " +
					"«class»(C.source(f), godement_tree_pull(a,f,t))",
			},
			Derive(func(c *Argument) {
				w := c.FixAs[germTree]("w")
				in := c.Assume()
				reps := c.Have(
					"all representatives give the initial value",
					"w∈«trees»(C.target(f)) ∧ g(C.target(f),w)=g(C.target(f),t)",
					BySets(in, represented))
				wValid := c.Have(
					"the pulled representative gives the common restricted value",
					"godement_tree_pull(a,f,w)∈«trees»(C.source(f)) ∧ "+
						"g(C.source(f),godement_tree_pull(a,f,w))=h(g(C.target(f),t))",
					By(reps, d[2].At(w)))
				fiber := c.Have(
					"the other pullback class is the same fiber",
					"«class»(C.source(f),godement_tree_pull(a,f,w))=«fiber»(C.source(f),h(g(C.target(f),t)))",
					By(wValid, d[1].At(c.TermAs[germTree]("godement_tree_pull(a,f,w)"))))
				c.Show(
					"both classes have the same fiber",
					By(pullClass, fiber))
			}))
		only := b.Have(
			"the image of the representatives is a singleton class",
			"«imageClasses»(«class»(C.target(f),t))={«class»(C.source(f),godement_tree_pull(a,f,t))}",
			BySets(chosen, unique))
		source := b.TermAs[treeClass]("«class»(C.target(f),t)")
		b.Show(
			"taking the union of the pulled classes returns its unique class",
			By(
				godement_trees.GodementRestrictionDef.At(R, C, X, P, a, F, res, n, f, source),
				only,
				set_algebra.UnionsSing.At(b.TermAs[treeClass]("«class»(C.source(f),godement_tree_pull(a,f,t))"))))
	}),
})}

// godementZeroLowerData — the classes of degree 0 restrict by pulling back
// trees, and combine as their trees combine: the data the successor
// identification reads one degree up.
var godementZeroLowerData = godementZeroLowerDataThm{family.Add(registry.ProofEntry{
	Name: "godementZeroLowerData",
	Key:  "prop_4c35fdebc42d79de",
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
		Conclusion: "(∀f:M. ∀t:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
			"    f∈C.morphisms ∧ t∈«treesAt»(C.target(f)) ⇒ " +
			"    «restrictionAt»(f,«classAt»(C.target(f),t))=«classAt»(C.source(f),godement_tree_pull(a,f,t))) ∧ " +
			"(∀U:A. ∀u v:B. ∀σ τ ρ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
			"    U∈C.objects ∧ " +
			"    u∈R.carrier ∧ " +
			"    v∈R.carrier ∧ " +
			"    σ∈«treesAt»(U) ∧ " +
			"    τ∈«treesAt»(U) ∧ " +
			"    ρ∈«treesAt»(U) ⇒ " +
			"    (godement_combination(C,X,P,a,F,res,0,U,u,σ,v,τ,ρ) ⇔ " +
			"        «classAt»(U,ρ)=«zeroLevel»(U).add(«zeroLevel»(U).smul(u,«classAt»(U,σ)),«zeroLevel»( " +
			"                U).smul(v,«classAt»(U,τ)))))",
		Abbrev: Abbrev{
			{Name: "germFactors", Text: "λq:prod(I,Z). site_stalk(C,P(fst(q)),a(fst(q)),F,res)"},
			{Name: "germFamilies", Text: "godement_sheaf(C,X,P,a,F,res)"},
			{Name: "germRestriction", Text: "godement_sheaf_restriction(C,X,P,a,F,res)"},
			{Name: "leafGerm", Text: "λτ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). λq:prod(I,Z). " +
				"    site_germ(C,P(fst(q)),a(fst(q)),λW:A. F(W).carrier,res, " +
				"        fst(τ(«singlePath»(q))),fst(snd(τ(«singlePath»(q)))),snd(snd(τ(«singlePath»(q)))))"},
			{Name: "germs", Text: "λU:A. λτ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). λq:prod(I,Z). " +
				"    COND(q∈godement_lifts(X,P,U),«leafGerm»(τ,q),«germFactors»(q).zero)"},
			{Name: "readLeaves", Text: "λU:A. " +
				"λγ:set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D)))). " +
				"λq:prod(I,Z). " +
				"    COND( " +
				"        q∈godement_lifts(X,P,U),⋃{«leafGerm»(τ,q):set(prod(A,prod(Z,D))) | τ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))) | τ∈γ},«germFactors»( " +
				"            q).zero)"},
			{Name: "fiber", Text: "λU:A. λs:(prod(I,Z)→set(prod(A,prod(Z,D)))). " +
				"    {τ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))) | " +
				"        τ∈godement_trees(C,X,P,F,0,U) ∧ «germs»(U,τ)=s}"},
			{Name: "treesAt", Text: "godement_trees(C,X,P,F,0)"},
			{Name: "classAt", Text: "godement_class(R,C,X,P,a,F,res,0)"},
			{Name: "restrictionAt", Text: "godement_restriction(R,C,X,P,a,F,res,0)"},
			{Name: "zeroLevel", Text: "godement_module(R,C,X,P,a,F,res,0)"},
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
			"the original module presheaf")
		zero := b.TermAs[Nat]("0")
		classes := At(GodementZeroClassValues, R, C, J, X, P, a, F, res)
		ident := At(GodementZeroIdentification, R, C, J, X, P, a, F, res)
		carrier := At(godement_trees.GodementClassCarrier, R, C, X, P, a, F, res, zero)
		cat := b.Have(
			"the site has its underlying category",
			"category(C)",
			By(h[0], site.CoverageCategory.At(C, J)))
		b.Show(
			"degree-zero restrictions and module combinations act on the represented classes",
			SplitConj(
				Case(
					"the restriction reads the class of a pulled tree",
					Derive(func(c *Argument) {
						f, t := c.FixAs[M]("f"), c.FixAs[germTree]("t")
						in := c.Assume()
						morphism := c.Have(
							"the restriction is along a morphism",
							"f∈C.morphisms",
							By(in))
						ends := c.Have(
							"both endpoints are objects",
							"C.source(f)∈C.objects ∧ C.target(f)∈C.objects",
							By(morphism, category.MorphismEnds.Read(cat).AsFact().At(f)))
						source, target := c.TermAs[A]("C.source(f)"), c.TermAs[A]("C.target(f)")
						sourceFibers := c.Have(
							"classes over the source are fibers of germ families",
							Statement{
								Binders: "∀r:(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))).",
								Hypotheses: []string{
									"r ∈ «treesAt»(C.source(f))",
								},
								Conclusion: "«classAt»(C.source(f), r) = «fiber»(C.source(f), «germs»(C.source(f), r))",
							},
							Derive(func(d *Argument) {
								r := d.FixAs[germTree]("r")
								d.Show(
									"read the fiber of the representative value",
									By(h[0], h[1], h[2], ends, d.Assume(), classes.At(source, r)))
							}))
						targetFibers := c.Have(
							"classes over the target are fibers of germ families",
							Statement{
								Binders: "∀r:(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))).",
								Hypotheses: []string{
									"r ∈ «treesAt»(C.target(f))",
								},
								Conclusion: "«classAt»(C.target(f), r) = «fiber»(C.target(f), «germs»(C.target(f), r))",
							},
							Derive(func(d *Argument) {
								r := d.FixAs[germTree]("r")
								d.Show(
									"read the fiber of the representative value",
									By(h[0], h[1], h[2], ends, d.Assume(), classes.At(target, r)))
							}))
						pull := c.Have(
							"pulling valid trees preserves validity and restricts their germ families",
							Statement{
								Binders: "∀r:(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))).",
								Hypotheses: []string{
									"r ∈ «treesAt»(C.target(f))",
								},
								Conclusion: "godement_tree_pull(a, f, r) ∈ «treesAt»(C.source(f)) ∧ " +
									"«germs»(C.source(f), godement_tree_pull(a, f, r)) = «germRestriction»(f, «germs»(C.target(f), r))",
							},
							Derive(func(d *Argument) {
								r := d.FixAs[germTree]("r")
								d.Show(
									"combine the tree pullback and the leaf germ pullback laws",
									By(
										h[0],
										h[1],
										morphism,
										d.Assume(),
										site.CoverageCategory.At(C, J),
										godement_trees.GodementPullTrees.At(C, J, X, P, a, F, zero, f, r),
										godementPullLeafGerms.At(C, J, X, P, a, F, res, f, r)))
							}))
						c.Show(
							"restrict a fiber by pulling any of its representatives",
							By(
								in,
								targetFibers,
								sourceFibers,
								pull,
								godementRestrictionFibers.At(
									R,
									C,
									X,
									P,
									a,
									F,
									res,
									zero,
									f,
									c.TermAs[Fun2[A, germTree, germFamily]]("«germs»"),
									c.TermAs[Fun[germFamily, germFamily]]("«germRestriction»(f)"),
									t)))
					})),
				Case(
					"the class linear combination is the representative combination",
					Derive(func(c *Argument) {
						U := c.FixAs[A]("U")
						u, v := c.FixAs[B]("u"), c.FixAs[B]("v")
						sigma, tau, rho := c.FixAs[germTree]("σ"), c.FixAs[germTree]("τ"), c.FixAs[germTree]("ρ")
						in := c.Assume()
						isom := c.Have(
							"the identification with families of leaf germs is an isomorphism",
							"module_isomorphism(R,«zeroLevel»(U),«germFamilies»(U),«readLeaves»(U))",
							By(cat, h[1], h[2], in, ident.At(U)))
						readClass := c.Have(
							"a valid tree contributes a carrier class read as its germ family",
							Statement{
								Binders: "∀t:(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))).",
								Hypotheses: []string{
									"t ∈ «treesAt»(U)",
								},
								Conclusion: "«classAt»(U, t) ∈ «zeroLevel»(U).carrier ∧ " +
									"«readLeaves»(U, «classAt»(U, t)) = «germs»(U, t)",
							},
							Derive(func(d *Argument) {
								t := d.FixAs[germTree]("t")
								valid := d.Assume()
								exists := d.Have(
									"the tree is a valid representative of its class",
									"∃s:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). s∈«treesAt»(U) ∧ «classAt»(U,s)=«classAt»(U,t)",
									Derive(func(e *Argument) {
										e.Take(t)
										e.Show(
											"the representative is valid",
											By(valid))
									}))
								d.Show(
									"read the class carrier and germ-family value",
									SplitConj(
										Case(
											"the class lies in the carrier",
											By(exists, carrier.At(U, d.TermAs[treeClass]("«classAt»(U,t)")))),
										Case(
											"the class has its tree's family",
											By(h[0], h[1], h[2], in, valid, classes.At(U, t))),
									))
							}))
						combo := godementZeroCombinationValues.At(
							R, C, J, X, P, a, F, res, U, u, v, sigma, tau, rho)
						linear := module_homomorphism.CombinationThroughClasses.At(
							R,
							c.TermAs[ModuleOps[B, treeClass]]("«zeroLevel»(U)"),
							c.TermAs[ModuleOps[B, germFamily]]("«germFamilies»(U)"),
							c.TermAs[Set[germTree]]("«treesAt»(U)"),
							c.TermAs[Fun[germTree, treeClass]]("«classAt»(U)"),
							c.TermAs[Fun[germTree, germFamily]]("«germs»(U)"),
							c.TermAs[Fun[treeClass, germFamily]]("«readLeaves»(U)"),
							c.TermAs[treeCombination]("godement_combination(C,X,P,a,F,res,0,U)"),
							u,
							v,
							sigma,
							tau,
							rho)
						c.Show(
							"reflect the linear combination under the germ-family isomorphism",
							By(h[1], h[2], in, isom, readClass, combo, linear))
					})),
			))
	}),
})}

// godementZeroNaturality — reading the germs of a class of degree 0 commutes
// with restriction along an arrow.
var godementZeroNaturality = godementZeroNaturalityThm{family.Add(registry.ProofEntry{
	Name: "godementZeroNaturality",
	Key:  "prop_6e2ed002626f0d92",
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
			"∀γ:set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D)))).",
		Hypotheses: []string{
			"coverage(C,J)", "«sitePoints»", "module_site_presheaf(R,C,F,res)",
			"f∈C.morphisms", "γ∈godement_module(R,C,X,P,a,F,res,0,C.target(f)).carrier",
		},
		Conclusion: "godement_restriction(R,C,X,P,a,F,res,0,f,γ)∈godement_module( " +
			"    R,C,X,P,a,F,res,0,C.source(f)).carrier ∧ " +
			"«readLeaves»(C.source(f),godement_restriction(R,C,X,P,a,F,res,0,f,γ)) = " +
			"«germRestriction»(f,«readLeaves»(C.target(f),γ))",
		Abbrev: Abbrev{
			{Name: "germFactors", Text: "λq:prod(I,Z). site_stalk(C,P(fst(q)),a(fst(q)),F,res)"},
			{Name: "germRestriction", Text: "godement_sheaf_restriction(C,X,P,a,F,res)"},
			{Name: "leafGerm", Text: "λτ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). λq:prod(I,Z). " +
				"    site_germ(C,P(fst(q)),a(fst(q)),λW:A. F(W).carrier,res, " +
				"        fst(τ(«singlePath»(q))),fst(snd(τ(«singlePath»(q)))),snd(snd(τ(«singlePath»(q)))))"},
			{Name: "germs", Text: "λU:A. λτ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). λq:prod(I,Z). " +
				"    COND(q∈godement_lifts(X,P,U),«leafGerm»(τ,q),«germFactors»(q).zero)"},
			{Name: "readLeaves", Text: "λU:A. " +
				"λγ:set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D)))). " +
				"λq:prod(I,Z). " +
				"    COND( " +
				"        q∈godement_lifts(X,P,U),⋃{«leafGerm»(τ,q):set(prod(A,prod(Z,D))) | τ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))) | τ∈γ},«germFactors»( " +
				"            q).zero)"},
			{Name: "fiber", Text: "λU:A. λs:(prod(I,Z)→set(prod(A,prod(Z,D)))). " +
				"    {τ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))) | " +
				"        τ∈godement_trees(C,X,P,F,0,U) ∧ «germs»(U,τ)=s}"},
			{Name: "leafClass", Text: "godement_class(R,C,X,P,a,F,res,0)"},
			{Name: "pulledClasses", Text: "{«leafClass»(C.source(f),godement_tree_pull(a,f,τ)):set( " +
				"        (prod(num,num→prod(I,Z))→prod(A,prod(Z,D)))) | " +
				"    τ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))) | " +
				"    τ∈γ}"},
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
		γ *Expr[treeClass],
		given Fact,
	) {
		h := b.Conjuncts(
			given,
			"the coverage",
			"each index is a point",
			"the module presheaf",
			"the morphism",
			"the class over the target")
		cat := b.Have(
			"the coverage has an underlying category",
			"category(C)",
			By(h[0], site.CoverageCategory.At(C, J)))
		ends := b.Have(
			"the ends of the morphism are objects",
			"C.source(f)∈C.objects ∧ C.target(f)∈C.objects",
			By(h[3], category.MorphismEnds.Read(cat).AsFact().At(f)))
		classes := GodementZeroClassValues.Inst(
			TypeBinder.BindB[B](),
			TypeBinder.BindA[A](),
			TypeBinder.BindM[M](),
			TypeBinder.BindI[I](),
			TypeBinder.BindZ[Z](),
			TypeBinder.BindD[D]())
		carrier := At(godement_trees.GodementClassCarrier, R, C, X, P, a, F, res, b.TermAs[Nat]("0"))
		source := b.TermAs[A]("C.source(f)")
		target := b.TermAs[A]("C.target(f)")
		atSource := b.Have(
			"read classes over the source",
			Statement{
				Binders: "∀τ:(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))).",
				Hypotheses: []string{
					"τ ∈ godement_trees(C, X, P, F, 0, C.source(f))",
				},
				Conclusion: "«leafClass»(C.source(f), τ) = «fiber»(C.source(f), «germs»(C.source(f), τ)) ∧ " +
					"«readLeaves»(C.source(f), «leafClass»(C.source(f), τ)) = «germs»(C.source(f), τ)",
			},
			By(h[0], h[1], h[2], ends, classes.At(R, C, J, X, P, a, F, res, source)))
		atTarget := b.Have(
			"read classes over the target",
			Statement{
				Binders: "∀τ:(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))).",
				Hypotheses: []string{
					"τ ∈ godement_trees(C, X, P, F, 0, C.target(f))",
				},
				Conclusion: "«leafClass»(C.target(f), τ) = «fiber»(C.target(f), «germs»(C.target(f), τ)) ∧ " +
					"«readLeaves»(C.target(f), «leafClass»(C.target(f), τ)) = «germs»(C.target(f), τ)",
			},
			By(h[0], h[1], h[2], ends, classes.At(R, C, J, X, P, a, F, res, target)))
		tau, representative := b.ObtainAs[germTree](
			"choose a tree representing the given class",
			"∃τ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). "+
				"    τ∈godement_trees(C,X,P,F,0,C.target(f)) ∧ γ=«leafClass»(C.target(f),τ)",
			By(h[4], carrier.At(target, γ)))
		original := b.Have(
			"the class over the target has its representative's germ family",
			"γ=«fiber»(C.target(f),«germs»(C.target(f),τ)) ∧ "+
				"«readLeaves»(C.target(f),γ)=«germs»(C.target(f),τ)",
			By(representative, atTarget.At(tau)))
		pulled := b.TermAs[germTree]("godement_tree_pull(a,f,τ)")
		validPulled := b.Have(
			"the pulled representative is a tree over the source",
			"godement_tree_pull(a,f,τ)∈godement_trees(C,X,P,F,0,C.source(f))",
			By(
				cat,
				h[1],
				h[3],
				representative,
				godement_trees.GodementPullTrees.At(C, J, X, P, a, F, b.TermAs[Nat]("0"), f, tau)))
		pullGerms := At(godementPullLeafGerms, C, J, X, P, a, F, res, f)
		pulledValue := b.Have(
			"the family of the pulled representative is the restriction of its family",
			"«germs»(C.source(f),godement_tree_pull(a,f,τ))=«germRestriction»(f,«germs»(C.target(f),τ))",
			By(cat, h[1], h[3], pullGerms.At(tau)))
		images := b.Have(
			"each pullback class in the union equals the pullback class of the chosen representative",
			Statement{
				Binders: "∀σ:(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))).",
				Hypotheses: []string{
					"σ ∈ γ",
				},
				Conclusion: "«leafClass»(C.source(f), godement_tree_pull(a,f,σ)) = " +
					"«leafClass»(C.source(f), godement_tree_pull(a,f,τ))",
			},
			Derive(func(c *Argument) {
				sigma := c.FixAs[germTree]("σ")
				in := c.Assume()
				values := c.Have(
					"trees in the same class have the same germ family",
					"σ∈godement_trees(C,X,P,F,0,C.target(f)) ∧ «germs»(C.target(f),σ)=«germs»(C.target(f),τ)",
					BySets(in, original))
				pulledSigma := c.Have(
					"the other tree pulls back to a valid tree over the source",
					"godement_tree_pull(a,f,σ)∈godement_trees(C,X,P,F,0,C.source(f))",
					By(
						cat,
						h[1],
						h[3],
						values,
						godement_trees.GodementPullTrees.At(C, J, X, P, a, F, c.TermAs[Nat]("0"), f, sigma)))
				pulledSigmaValue := c.Have(
					"read the family of the pulled tree",
					"«germs»(C.source(f),godement_tree_pull(a,f,σ))=«germRestriction»(f,«germs»(C.target(f),σ))",
					By(cat, h[1], h[3], pullGerms.At(sigma)))
				unpulledEqual := c.Have(
					"the original representative families agree",
					"«germs»(C.target(f),σ)=«germs»(C.target(f),τ)",
					By(values))
				same := c.Have(
					"the pulled trees still have the same germ family",
					"«germs»(C.source(f),godement_tree_pull(a,f,σ))=«germs»(C.source(f),godement_tree_pull(a,f,τ))",
					Simp(Fwd(pulledSigmaValue), Fwd(pulledValue), Fwd(unpulledEqual)),
					Basic())
				leftFiber := c.Have(
					"the source class of the other tree is its fiber",
					"«leafClass»(C.source(f),godement_tree_pull(a,f,σ))=«fiber»(C.source(f),«germs»( "+
						"        C.source(f),godement_tree_pull(a,f,σ)))",
					By(pulledSigma, atSource.At(c.TermAs[germTree]("godement_tree_pull(a,f,σ)"))))
				rightFiber := c.Have(
					"the source class of the chosen tree is its fiber",
					"«leafClass»(C.source(f),godement_tree_pull(a,f,τ))=«fiber»(C.source(f),«germs»( "+
						"        C.source(f),godement_tree_pull(a,f,τ)))",
					By(validPulled, atSource.At(pulled)))
				c.Show(
					"the source classes are fibers of the same family",
					Simp(Fwd(leftFiber), Fwd(rightFiber), Fwd(same)),
					Basic())
			}))
		tauIn := b.Have(
			"the representative belongs to its fiber",
			"τ∈γ",
			BySets(representative, original))
		single := b.Have(
			"the pullback classes form a singleton",
			"«pulledClasses»={«leafClass»(C.source(f),godement_tree_pull(a,f,τ))}",
			BySets(tauIn, images))
		restricted := b.Have(
			"the restriction is the class of the pulled representative",
			"godement_restriction(R,C,X,P,a,F,res,0,f,γ)=«leafClass»(C.source(f),godement_tree_pull(a,f,τ))",
			By(
				godement_trees.GodementRestrictionDef.At(R, C, X, P, a, F, res, b.TermAs[Nat]("0"), f, γ),
				single,
				set_algebra.UnionsSing.At(
					b.TermAs[treeClass]("«leafClass»(C.source(f),godement_tree_pull(a,f,τ))"))))
		carrierWitness := b.Have(
			"the pulled class has a valid representative over the source",
			"∃r:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). "+
				"    r∈godement_trees(C,X,P,F,0,C.source(f)) ∧ "+
				"    «leafClass»(C.source(f),r)=«leafClass»(C.source(f),godement_tree_pull(a,f,τ))",
			Derive(func(c *Argument) {
				c.Take(pulled)
				c.Show(
					"use the pulled valid tree as representative",
					By(validPulled))
			}))
		classIn := b.Have(
			"the pulled class belongs to the carrier over the source",
			"«leafClass»(C.source(f),godement_tree_pull(a,f,τ))∈godement_module(R,C,X,P,a,F,res,0,C.source( "+
				"        f)).carrier",
			By(
				carrierWitness,
				carrier.At(source, b.TermAs[treeClass]("«leafClass»(C.source(f),godement_tree_pull(a,f,τ))"))))
		b.Show(
			"restriction gives a section whose leaf germs are the restricted germ family",
			SplitConj(
				Case(
					"the class of the pulled tree belongs to the carrier",
					Simp(Fwd(restricted)),
					By(classIn)),
				Case(
					"taking germs of leaves commutes with restriction",
					Derive(func(c *Argument) {
						readSource := c.Have(
							"the source class reads the family of the pulled tree",
							"«readLeaves»(C.source(f),«leafClass»(C.source(f),godement_tree_pull(a,f,τ)))=«germs»( "+
								"    C.source(f),godement_tree_pull(a,f,τ))",
							By(validPulled, atSource.At(pulled)))
						readTarget := c.Have(
							"the target class reads the family of the chosen tree",
							"«readLeaves»(C.target(f),γ)=«germs»(C.target(f),τ)",
							By(original))
						c.Show(
							"both sides compute the pulled family",
							Simp(Fwd(restricted), Fwd(readSource), Fwd(readTarget), Fwd(pulledValue)),
							Basic())
					})),
			))
	}),
})}
