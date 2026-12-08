// The successor identification: a tree of degree n + 1 read as a tree of
// degree 0 whose sections are the classes of its subtrees («flatten»), a
// tree of degree 0 of classes rebuilt by grafting representatives, the
// combination of trees of degree n + 1 read at every lift as a root
// refinement with a combination of subtrees, and the classes of degree n + 1
// identified with the families of germs of the classes of degree n,
// naturally in the object.

package godement_terms

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/cartesian/carrier"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/category/category"
	"github.com/euc-ai/xugo/library/proofs/category/site/cech/pointed_presheaf"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_germ_families"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_trees"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/category/site/site_points"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_monus"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_algebra"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

type classTree = Fun[liftPath, Prod[A, Prod[Z, treeClass]]]

// godementFlattenSuccessor — reading a tree of degree n + 1 at the chain of
// each lift as the object, the lift and the class of its subtree gives a tree
// of degree 0 of classes, and every tree of degree 0 of classes is so read off
// a tree of degree n + 1, grafted from representatives of its classes.
var godementFlattenSuccessor = godementFlattenSuccessorThm{family.Add(registry.ProofEntry{
	Name: "godementFlattenSuccessor",
	Key:  "prop_f7eaf6d260e0d9b7",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A,M). " +
			"∀X:set(I). " +
			"∀P:(I→A→set(Z)). " +
			"∀a:(I→M→Z→Z). " +
			"∀F:(A→module_ops(B,D)). " +
			"∀res:(M→D→D). " +
			"∀n:num. " +
			"∀U:A.",
		Conclusion: "(∀t:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
			"    t∈godement_trees(C,X,P,F,n+1,U) ⇒ «flatten»(t)∈godement_trees(C,X,P,«lowerModule»,0,U)) ∧ " +
			"(∀r:(prod(num,num→prod(I,Z))→prod(A,prod(Z,set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D))))))). " +
			"    r∈godement_trees(C,X,P,«lowerModule»,0,U) ⇒ " +
			"    ∃t:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
			"        t∈godement_trees(C,X,P,F,n+1,U) ∧ " +
			"        (∀q:prod(I,Z). " +
			"            q∈godement_lifts(X,P,U) ⇒ «flatten»(t,«singlePath»(q))=r(«singlePath»(q))))",
		Abbrev: Abbrev{
			{Name: "lowerModule", Text: "godement_module(R,C,X,P,a,F,res,n)"},
			{Name: "lowerClass", Text: "godement_class(R,C,X,P,a,F,res,n)"},
			{Name: "graft", Text: "λr:(prod(I,Z)→prod(A,prod(Z,D))). " +
				"λt:(prod(I,Z)→(prod(num,num→prod(I,Z))→prod(A,prod(Z,D)))). " +
				"λc:prod(num,num→prod(I,Z)). " +
				"    COND(fst(c)=1,r(snd(c,0)),t(snd(c,0),«pathTail»(c)))"},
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
		U *Expr[A],
	) {
		lower := b.TermAs[Fun[A, ModuleOps[B, treeClass]]]("«lowerModule»")
		flat := At(godement_trees.GodementDegreeZeroTrees, C, X, P, lower, U)
		next := At(godement_trees.GodementSuccessorTrees, C, X, P, F, n, U)
		classes := At(godement_trees.GodementClassRepresentatives, R, C, X, P, a, F, res, n)
		b.Show(
			"successor trees give and realize degree-zero trees of subtree classes at every lift",
			SplitConj(
				Case(
					"flatten a successor tree",
					Derive(func(c *Argument) {
						t := c.FixAs[germTree]("t")
						valid := c.Assume()
						rep := c.Have(
							"every first coordinate has a valid neighbourhood and subtree",
							Statement{
								Binders: "∀q:prod(I, Z).",
								Hypotheses: []string{
									"q ∈ godement_lifts(X, P, U)",
								},
								Conclusion: "fst(t(«singlePath»(q))) ∈ C.objects ∧ " +
									"fst(snd(t(«singlePath»(q)))) ∈ P(fst(q), fst(t(«singlePath»(q)))) ∧ " +
									"«subtree»(t, q) ∈ godement_trees(C, X, P, F, n, fst(t(«singlePath»(q))))",
							},
							By(valid, next.At(t)))
						flatRep := c.Have(
							"every first coordinate is a representative with a subtree class",
							Statement{
								Binders: "∀q:prod(I, Z).",
								Hypotheses: []string{
									"q ∈ godement_lifts(X, P, U)",
								},
								Conclusion: "fst(«flatten»(t, «singlePath»(q))) ∈ C.objects ∧ " +
									"fst(snd(«flatten»(t, «singlePath»(q)))) ∈ P(fst(q), fst(«flatten»(t, «singlePath»(q)))) ∧ " +
									"snd(snd(«flatten»(t, «singlePath»(q)))) ∈ " +
									"«lowerModule»(fst(«flatten»(t, «singlePath»(q)))).carrier",
							},
							Derive(func(d *Argument) {
								q := d.FixAs[pointLift]("q")
								on := d.Assume()
								W := d.TermAs[A]("fst(t(«singlePath»(q)))")
								in := d.Have(
									"the chosen subtree class belongs to the lower carrier",
									"«lowerClass»(fst(t(«singlePath»(q))),«subtree»(t,q))∈«lowerModule»( "+
										"    fst(t(«singlePath»(q)))).carrier",
									By(on, rep.At(q), classes.At(W)))
								d.Show(
									"the valid subtree gives a class in the lower carrier",
									Simp(Fwd(pairs.Fst), Fwd(pairs.Snd), Fwd(carrier.SingleEntry)),
									By(on, rep.At(q), in))
							}))
						c.Show(
							"the flattened tree meets the degree-zero tree criterion",
							By(flatRep, flat.At(c.TermAs[classTree]("«flatten»(t)"))))
					})),
				Case(
					"assemble lower representatives of the leaf classes",
					Derive(func(c *Argument) {
						r := c.FixAs[classTree]("r")
						valid := c.Assume()
						local := c.Have(
							"each flat leaf is a valid representative of a class",
							Statement{
								Binders: "∀q:prod(I, Z).",
								Hypotheses: []string{
									"q ∈ godement_lifts(X, P, U)",
								},
								Conclusion: "fst(r(«singlePath»(q))) ∈ C.objects ∧ " +
									"fst(snd(r(«singlePath»(q)))) ∈ P(fst(q), fst(r(«singlePath»(q)))) ∧ " +
									"snd(snd(r(«singlePath»(q)))) ∈ «lowerModule»(fst(r(«singlePath»(q)))).carrier",
							},
							By(valid, flat.At(r)))
						canChoose := c.Have(
							"every leaf class has a valid representative tree",
							Statement{
								Binders: "∀q:prod(I, Z).",
								Hypotheses: []string{
									"q ∈ godement_lifts(X, P, U)",
								},
								Conclusion: "∃t:(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). " +
									"    t ∈ godement_trees(C, X, P, F, n, fst(r(«singlePath»(q)))) ∧ " +
									"    «lowerClass»(fst(r(«singlePath»(q))), t) = snd(snd(r(«singlePath»(q))))",
							},
							Derive(func(d *Argument) {
								q := d.FixAs[pointLift]("q")
								W := d.TermAs[A]("fst(r(«singlePath»(q)))")
								d.Show(
									"the lower carrier consists of classes of valid trees",
									By(d.Assume(), local.At(q), classes.At(W)))
							}))
						_, chosen := c.ObtainAs[Fun[pointLift, germTree]](
							"choose a lower representative for each leaf class",
							"∃k:(prod(I,Z)→(prod(num,num→prod(I,Z))→prod(A,prod(Z,D)))). ∀q:prod(I,Z). "+
								"    q∈godement_lifts(X,P,U) ⇒ "+
								"    k(q)∈godement_trees(C,X,P,F,n,fst(r(«singlePath»(q)))) ∧ "+
								"    «lowerClass»(fst(r(«singlePath»(q))),k(q))=snd(snd(r(«singlePath»(q))))",
							By(
								canChoose,
								functions.ChooseOn.At(
									c.TermAs[Fun2[pointLift, germTree, Bool]](
										"λq:prod(I,Z). λt:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). "+
											"    t∈godement_trees(C,X,P,F,n,fst(r(«singlePath»(q)))) ∧ "+
											"    «lowerClass»(fst(r(«singlePath»(q))),t)=snd(snd(r(«singlePath»(q))))"),
									c.TermAs[Set[pointLift]]("godement_lifts(X,P,U)"))))
						root := c.TermAs[Fun[pointLift, germRepresentative]](
							"λq:prod(I,Z). (fst(r(«singlePath»(q))),fst(snd(r(«singlePath»(q)))),junk)")
						_, treeDef := c.LetAs[germTree](
							"t", "«graft»((λq:prod(I,Z). (fst(r(«singlePath»(q))),fst(snd(r(«singlePath»(q)))),junk)),k)")
						tree := c.TermAs[germTree]("t")
						graft := At(godement_trees.GodementGraftChoices,
							root, c.TermAs[Fun[pointLift, germTree]]("k"))
						pointwise := c.Have(
							"the grafted tree has legal roots, legal subtrees and the designated flat leaf classes",
							Statement{
								Binders: "∀q:prod(I, Z).",
								Hypotheses: []string{
									"q ∈ godement_lifts(X, P, U)",
								},
								Conclusion: "fst(t(«singlePath»(q))) ∈ C.objects ∧ " +
									"fst(snd(t(«singlePath»(q)))) ∈ P(fst(q), fst(t(«singlePath»(q)))) ∧ " +
									"«subtree»(t, q) ∈ godement_trees(C, X, P, F, n, fst(t(«singlePath»(q)))) ∧ " +
									"«flatten»(t, «singlePath»(q)) = r(«singlePath»(q))",
							},
							Derive(func(d *Argument) {
								q := d.FixAs[pointLift]("q")
								on := d.Assume()
								rootRead := d.Have(
									"the root of the grafted tree is the specified first neighbourhood",
									"t(«singlePath»(q))=(fst(r(«singlePath»(q))),fst(snd(r(«singlePath»(q)))),junk)",
									Simp(Fwd(treeDef)),
									By(graft.At(q)))
								tailRead := d.Have(
									"the subtree agrees with the chosen representative on all positive paths",
									"∀e:prod(num,num→prod(I,Z)). 0<fst(e) ⇒ «subtree»(t,q,e)=k(q,e)",
									Simp(Fwd(treeDef)),
									By(graft.At(q)))
								W := d.TermAs[A]("fst(r(«singlePath»(q)))")
								read := d.TermAs[germTree]("«subtree»(t,q)")
								picked := d.TermAs[germTree]("k(q)")
								validTail := d.Have(
									"the grafted subtree has the chosen tree's validity",
									"«subtree»(t,q)∈godement_trees(C,X,P,F,n,fst(t(«singlePath»(q))))",
									Simp(Fwd(rootRead), Fwd(pairs.Fst)),
									By(
										on,
										chosen.At(q),
										tailRead,
										godement_trees.GodementPaddedTreeCongruence.At(C, X, P, F, n, W, read, picked)))
								readClass := d.Have(
									"positive agreement gives the chosen subtree class",
									"«lowerClass»(fst(r(«singlePath»(q))),«subtree»(t,q))=snd(snd(r(«singlePath»(q))))",
									By(
										on,
										chosen.At(q),
										tailRead,
										godement_trees.GodementPaddedClassCongruence.At(R, C, X, P, a, F, res, n, W, read, picked)))
								legalRoot := d.Have(
									"the grafted root has its original object and lift",
									"fst(t(«singlePath»(q)))∈C.objects ∧ "+
										"fst(snd(t(«singlePath»(q))))∈P(fst(q),fst(t(«singlePath»(q))))",
									Simp(Fwd(rootRead), Fwd(pairs.Fst), Fwd(pairs.Snd)),
									By(on, local.At(q)))
								entry := d.Have(
									"the singleton path has first lift q",
									"snd(«singlePath»(q),0)=q",
									Simp(Fwd(pairs.Snd), Fwd(carrier.SingleEntry)),
									Basic())
								eta := d.Have(
									"the three coordinates of the prescribed leaf reconstruct that leaf",
									"(fst(r(«singlePath»(q))),fst(snd(r(«singlePath»(q)))),snd(snd(r(«singlePath»(q)))))=r( "+
										"    «singlePath»(q))",
									By(
										pairs.PairEta.At(d.TermAs[Prod[A, Prod[Z, treeClass]]]("r(«singlePath»(q))")),
										pairs.PairEta.At(d.TermAs[Prod[Z, treeClass]]("snd(r(«singlePath»(q)))"))))
								leaf := d.Have(
									"the flattened graft has the original root triple",
									"«flatten»(t,«singlePath»(q))=r(«singlePath»(q))",
									Simp(Fwd(rootRead), Fwd(entry), Fwd(pairs.Fst), Fwd(pairs.Snd), Fwd(readClass)),
									By(eta))
								d.Show(
									"the root, subtree and flattened leaf all satisfy the required conditions",
									By(legalRoot, validTail, leaf))
							}))
						c.Take(tree)
						c.Show(
							"the grafted tree is valid and flattens to the prescribed leaves",
							By(pointwise, next.At(tree)))
					})),
			))
	}),
})}

// godementSuccessorRefinement — a combination of trees of degree n + 1 is,
// at every lift q to U, a refinement w of the three roots on which the
// subtrees after q, pulled along the three arrows of w, combine in degree n:
// the successor twin of godementZeroCombination. Forward, the refinement data
// of the combination read at the chain of q and at the chains with q in
// front; backward, the data chosen at each lift (functions.ChooseOn) graft
// into data for the whole tree.
var godementSuccessorRefinement = godementSuccessorRefinementThm{family.Add(registry.ProofEntry{
	Name: "godementSuccessorRefinement",
	Key:  "prop_2af2cef7d8eff622",
	Build: family.Theorem(Statement{
		Binders: "∀C:category_ops(A,M). " +
			"∀X:set(I). " +
			"∀P:(I→A→set(Z)). " +
			"∀a:(I→M→Z→Z). " +
			"∀F:(A→module_ops(B,D)). " +
			"∀res:(M→D→D). " +
			"∀n:num. " +
			"∀U:A. " +
			"∀u v:B. " +
			"∀σ τ ρ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))).",
		Conclusion: "godement_combination(C,X,P,a,F,res,n+1,U,u,σ,v,τ,ρ) ⇔ " +
			"∀q:prod(I,Z). " +
			"    q∈godement_lifts(X,P,U) ⇒ " +
			"    ∃w:prod(A,prod(Z,prod(M,prod(M,M)))). «rootRefines»(q,w) ∧ «tailCombination»(q,w)",
		Abbrev: Abbrev{
			{Name: "leafObject", Text: "λw:prod(A,prod(Z,prod(M,prod(M,M)))). fst(w)"},
			{Name: "leafLift", Text: "λw:prod(A,prod(Z,prod(M,prod(M,M)))). fst(snd(w))"},
			{Name: "leftArrow", Text: "λw:prod(A,prod(Z,prod(M,prod(M,M)))). fst(snd(snd(w)))"},
			{Name: "rightArrow", Text: "λw:prod(A,prod(Z,prod(M,prod(M,M)))). fst(snd(snd(snd(w))))"},
			{Name: "resultArrow", Text: "λw:prod(A,prod(Z,prod(M,prod(M,M)))). snd(snd(snd(snd(w))))"},
			{Name: "rootRefines", Text: "λq:prod(I,Z). λw:prod(A,prod(Z,prod(M,prod(M,M)))). " +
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
				"    a(fst(q),«resultArrow»(w),«leafLift»(w))=fst(snd(ρ(«singlePath»(q))))"},
			{Name: "wObject", Text: "λw:prod((prod(num,num→prod(I,Z))→A),prod( " +
				"            (prod(num,num→prod(I,Z))→Z),prod((prod(num,num→prod(I,Z))→M),prod( " +
				"                    (prod(num,num→prod(I,Z))→M),(prod(num,num→prod(I,Z))→M))))). " +
				"    fst(w)"},
			{Name: "wLift", Text: "λw:prod((prod(num,num→prod(I,Z))→A),prod( " +
				"            (prod(num,num→prod(I,Z))→Z),prod((prod(num,num→prod(I,Z))→M),prod( " +
				"                    (prod(num,num→prod(I,Z))→M),(prod(num,num→prod(I,Z))→M))))). " +
				"    fst(snd(w))"},
			{Name: "wLeft", Text: "λw:prod((prod(num,num→prod(I,Z))→A),prod( " +
				"            (prod(num,num→prod(I,Z))→Z),prod((prod(num,num→prod(I,Z))→M),prod( " +
				"                    (prod(num,num→prod(I,Z))→M),(prod(num,num→prod(I,Z))→M))))). " +
				"    fst(snd(snd(w)))"},
			{Name: "wRight", Text: "λw:prod((prod(num,num→prod(I,Z))→A),prod( " +
				"            (prod(num,num→prod(I,Z))→Z),prod((prod(num,num→prod(I,Z))→M),prod( " +
				"                    (prod(num,num→prod(I,Z))→M),(prod(num,num→prod(I,Z))→M))))). " +
				"    fst(snd(snd(snd(w))))"},
			{Name: "wResult", Text: "λw:prod((prod(num,num→prod(I,Z))→A),prod( " +
				"            (prod(num,num→prod(I,Z))→Z),prod((prod(num,num→prod(I,Z))→M),prod( " +
				"                    (prod(num,num→prod(I,Z))→M),(prod(num,num→prod(I,Z))→M))))). " +
				"    snd(snd(snd(snd(w))))"},
			{Name: "refinementChecks", Text: "λm:num. " +
				"λs':(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"λt':(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"λr':(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"λw:prod((prod(num,num→prod(I,Z))→A),prod((prod(num,num→prod(I,Z))→Z),prod( " +
				"                (prod(num,num→prod(I,Z))→M),prod((prod(num,num→prod(I,Z))→M),( " +
				"                        prod(num,num→prod(I,Z))→M))))). " +
				"λc:prod(num,num→prod(I,Z)). " +
				"λL:num. " +
				"    «wObject»(w,c) ∈ C.objects ∧ " +
				"    «wLift»(w,c) ∈ P(fst(snd(c, L - 1)), «wObject»(w,c)) ∧ " +
				"    «wLeft»(w,c) ∈ C.morphisms ∧ " +
				"    C.source(«wLeft»(w,c)) = «wObject»(w,c) ∧ " +
				"    C.target(«wLeft»(w,c)) = fst(s'(godement_chain_push(a, «wLeft»(w), c))) ∧ " +
				"    a(fst(snd(c, L - 1)), «wLeft»(w,c), «wLift»(w,c)) = " +
				"    fst(snd(s'(godement_chain_push(a, «wLeft»(w), c)))) ∧ " +
				"    «wRight»(w,c) ∈ C.morphisms ∧ " +
				"    C.source(«wRight»(w,c)) = «wObject»(w,c) ∧ " +
				"    C.target(«wRight»(w,c)) = fst(t'(godement_chain_push(a, «wRight»(w), c))) ∧ " +
				"    a(fst(snd(c, L - 1)), «wRight»(w,c), «wLift»(w,c)) = " +
				"    fst(snd(t'(godement_chain_push(a, «wRight»(w), c)))) ∧ " +
				"    «wResult»(w,c) ∈ C.morphisms ∧ " +
				"    C.source(«wResult»(w,c)) = «wObject»(w,c) ∧ " +
				"    C.target(«wResult»(w,c)) = fst(r'(godement_chain_push(a, «wResult»(w), c))) ∧ " +
				"    a(fst(snd(c, L - 1)), «wResult»(w,c), «wLift»(w,c)) = " +
				"    fst(snd(r'(godement_chain_push(a, «wResult»(w), c)))) ∧ " +
				"    (L = m + 1 ⇒ " +
				"        res(«wResult»(w,c), snd(snd(r'(godement_chain_push(a, «wResult»(w), c))))) = " +
				"        F(«wObject»(w,c)).add(F(«wObject»(w,c)).smul(u, " +
				"                res(«wLeft»(w,c), snd(snd(s'(godement_chain_push(a, «wLeft»(w), c)))))), " +
				"            F(«wObject»(w,c)).smul(v, " +
				"                res(«wRight»(w,c), snd(snd(t'(godement_chain_push(a, «wRight»(w), c))))))))"},
			{Name: "validRefinement", Text: "λm:num. " +
				"λV:A. " +
				"λs':(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"λt':(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"λr':(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"λw:prod((prod(num,num→prod(I,Z))→A),prod((prod(num,num→prod(I,Z))→Z),prod( " +
				"                (prod(num,num→prod(I,Z))→M),prod((prod(num,num→prod(I,Z))→M),( " +
				"                        prod(num,num→prod(I,Z))→M))))). " +
				"∀c:prod(num,num→prod(I,Z)). " +
				"∀L:num. " +
				"    0<L ∧ L≤m+1 ∧ c∈godement_paths(X,P,V,«wObject»(w),L) ⇒ «refinementChecks»(m,s',t',r',w,c,L)"},
			{Name: "leftTail", Text: "λq:prod(I,Z). λw:prod(A,prod(Z,prod(M,prod(M,M)))). " +
				"    godement_tree_pull(a,«leftArrow»(w),«subtree»(σ,q))"},
			{Name: "rightTail", Text: "λq:prod(I,Z). λw:prod(A,prod(Z,prod(M,prod(M,M)))). " +
				"    godement_tree_pull(a,«rightArrow»(w),«subtree»(τ,q))"},
			{Name: "resultTail", Text: "λq:prod(I,Z). λw:prod(A,prod(Z,prod(M,prod(M,M)))). " +
				"    godement_tree_pull(a,«resultArrow»(w),«subtree»(ρ,q))"},
			{Name: "tailCombination", Text: "λq:prod(I,Z). λw:prod(A,prod(Z,prod(M,prod(M,M)))). " +
				"    godement_combination( " +
				"        C,X,P,a,F,res,n,«leafObject»(w),u,«leftTail»(q,w),v,«rightTail»(q,w),«resultTail»(q,w))"},
			{Name: "chosenRefinement", Text: "λq:prod(I,Z). " +
				"λp:prod(prod(A,prod(Z,prod(M,prod(M,M)))),prod((prod(num,num→prod(I,Z))→A),prod( " +
				"                (prod(num,num→prod(I,Z))→Z),prod((prod(num,num→prod(I,Z))→M),prod( " +
				"                        (prod(num,num→prod(I,Z))→M),(prod(num,num→prod(I,Z))→M)))))). " +
				"    «rootRefines»(q,fst(p)) ∧ " +
				"    «validRefinement»( " +
				"        n,«leafObject»(fst(p)),«leftTail»(q,fst(p)),«rightTail»(q,fst(p)),«resultTail»(q,fst(p)),snd( " +
				"            p))"},
			{Name: "graftA", Text: "λr:(prod(I,Z)→A). " +
				"λt:(prod(I,Z)→prod(num,num→prod(I,Z))→A). " +
				"λc:prod(num,num→prod(I,Z)). " +
				"    COND(fst(c)=1,r(snd(c,0)),t(snd(c,0),«pathTail»(c)))"},
			{Name: "graftZ", Text: "λr:(prod(I,Z)→Z). " +
				"λt:(prod(I,Z)→prod(num,num→prod(I,Z))→Z). " +
				"λc:prod(num,num→prod(I,Z)). " +
				"    COND(fst(c)=1,r(snd(c,0)),t(snd(c,0),«pathTail»(c)))"},
			{Name: "graftM", Text: "λr:(prod(I,Z)→M). " +
				"λt:(prod(I,Z)→prod(num,num→prod(I,Z))→M). " +
				"λc:prod(num,num→prod(I,Z)). " +
				"    COND(fst(c)=1,r(snd(c,0)),t(snd(c,0),«pathTail»(c)))"},
			{Name: "firstPushedPath", Text: "λf:M. λc:prod(num,num→prod(I,Z)). " +
				"    (fst(c),λm:num. COND(m=0 ∧ 0<fst(c),(fst(snd(c,0)),a(fst(snd(c,0)),f,snd(snd(c,0)))),snd(c,m)))"},
		},
	}, func(
		b *Argument,
		C *Expr[CategoryOps[A, M]],
		X *Expr[Set[I]],
		P *Expr[Fun3[I, A, Z, Bool]],
		a *Expr[Fun3[I, M, Z, Z]],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		n *Expr[Nat],
		U *Expr[A],
		u, v *Expr[B],
		σ, τ, ρ *Expr[germTree],
	) {
		b.Iff()
		b.Forward(
			"a combination at n + 1 gives, at each lift, a root refinement and a combination of the subtrees",
			func(b *Argument, given Fact) {
				o, _, g, h, k, refinement := b.Unpack5(
					b.Unfolded(given, godement_trees.GodementCombinationDef), "o", "z", "g", "h", "k")
				q := b.FixAs[pointLift]("q")
				active := b.Assume()
				first := b.TermAs[liftPath]("«singlePath»(q)")
				firstLength := b.TermAs[Nat]("1")
				firstPath := b.Have(
					"the first lift is a path in the refinement",
					"«singlePath»(q)∈godement_paths(X,P,U,o,1)",
					By(active, At(godement_trees.GodementSinglePath, X, P, U, o, first)))
				unit := b.Have(
					"the first path lies within the refinement depth",
					"0<1 ∧ 1≤n+1+1 ∧ 1-1=0",
					ByArith())
				w := b.TermAs[leafRefinement](
					"(o(«singlePath»(q)),z(«singlePath»(q)),g(«singlePath»(q)),h(«singlePath»(q)),k(«singlePath»(q)))")
				b.Take(w)
				b.Show(
					"the first neighbourhood and the tail give the pointwise refinement",
					SplitConj(
						Case(
							"the first neighbourhood and three arrows satisfy the root conditions",
							Simp(Fwd(pairs.Fst), Fwd(pairs.Snd)),
							By(
								unit,
								firstPath,
								refinement.At(first, firstLength),
								At(godement_trees.GodementPushSinglePath, a, g, q),
								At(godement_trees.GodementPushSinglePath, a, h, q),
								At(godement_trees.GodementPushSinglePath, a, k, q),
								pairs.Snd.Inst(TypeBinder.BindA[Nat](), TypeBinder.BindB[Fun[Nat, pointLift]]()),
								carrier.SingleEntry.At(q))),
						Case(
							"the remaining refinement data witness a combination of the restricted subtrees",
							Derive(func(d *Argument) {

								choice := d.TermAs[Fun[liftPath, A]]("λc:prod(num,num→prod(I,Z)). o(«prependLift»(q,c))")
								subLift := d.TermAs[Fun[liftPath, Z]]("λc:prod(num,num→prod(I,Z)). z(«prependLift»(q,c))")
								subLeft := d.TermAs[Fun[liftPath, M]]("λc:prod(num,num→prod(I,Z)). g(«prependLift»(q,c))")
								subRight := d.TermAs[Fun[liftPath, M]]("λc:prod(num,num→prod(I,Z)). h(«prependLift»(q,c))")
								subOut := d.TermAs[Fun[liftPath, M]]("λc:prod(num,num→prod(I,Z)). k(«prependLift»(q,c))")
								d.Do(Simp(Fwd(pairs.Fst), Fwd(pairs.Snd)), Unfold(godement_trees.GodementCombinationDef))
								d.Take(choice)
								d.Take(subLift)
								d.Take(subLeft)
								d.Take(subRight)
								d.Take(subOut)
								path := d.FixAs[liftPath]("c")
								L := d.FixAs[Nat]("L")
								given := d.Assume()
								full := d.TermAs[liftPath]("«prependLift»(q,c)")
								fullL := d.TermAs[Nat]("L+1")
								inFull := d.Have(
									"the tail lifts to a path of the original refinement",
									"«prependLift»(q,c)∈godement_paths(X,P,U,o,L+1)",
									By(active, given, At(godement_trees.GodementPrependPaths, X, P, U, o, q, path, L)))
								bound := d.Have(
									"the full path is in range and is full length exactly when the tail is",
									"0<L+1 ∧ L+1≤n+1+1 ∧ L+1-1=L ∧ L≠0 ∧ (L=n+1 ⇒ L+1=n+1+1)",
									ByArith(given))
								last := d.Have(
									"the tail and the prefixed path end in the same lift",
									"snd(«prependLift»(q,c),L+1-1)=snd(c,L-1)",
									Simp(Fwd(pairs.Snd), Fwd(carrier.PrependEntries), Fwd(nat_monus.AddSubCancel)),
									By(bound))
								d.Show(
									"evaluate the original refinements on the corresponding path with its first lift",
									Simp(Fwd(godement_trees.GodementTreePullDef)),
									By(
										inFull,
										bound,
										last,
										refinement.At(full, fullL),
										At(godement_trees.GodementPushPrependedPath, a, g, q, path),
										At(godement_trees.GodementPushPrependedPath, a, h, q, path),
										At(godement_trees.GodementPushPrependedPath, a, k, q, path)))

							})),
					))
			})
		b.Backward(
			"root refinements with combinations of the subtrees graft into a combination at n + 1",
			func(b *Argument, given Fact) {
				witnessLaw := At(godement_trees.GodementCombinationWitness, C, X, P, a, F, res)
				ready := b.Have(
					"each initial lift has a common neighbourhood and five chosen refinement maps",
					Statement{
						Binders: "∀q:prod(I, Z).",
						Hypotheses: []string{
							"q ∈ godement_lifts(X, P, U)",
						},
						Conclusion: "∃p:prod(prod(A, prod(Z, prod(M, prod(M, M)))), " +
							"        prod(prod(num, num → prod(I, Z)) → A, " +
							"            prod(prod(num, num → prod(I, Z)) → Z, " +
							"                prod(prod(num, num → prod(I, Z)) → M, " +
							"                    prod(prod(num, num → prod(I, Z)) → M, prod(num, num → prod(I, Z)) → M))))). " +
							"    «chosenRefinement»(q, p)",
					},
					Derive(func(c *Argument) {
						q := c.FixAs[pointLift]("q")
						active := c.Assume()
						_, local := c.ObtainAs[leafRefinement](
							"choose the common first neighbourhood",
							"∃w:prod(A,prod(Z,prod(M,prod(M,M)))). «rootRefines»(q,w) ∧ «tailCombination»(q,w)",
							By(active, given.At(q)))
						law := witnessLaw.At(
							n,
							c.TermAs[A]("«leafObject»(w)"),
							u,
							v,
							c.TermAs[germTree]("«leftTail»(q,w)"),
							c.TermAs[germTree]("«rightTail»(q,w)"),
							c.TermAs[germTree]("«resultTail»(q,w)"))
						_, refinement := c.ObtainAs[refinementChoice](
							"choose the tail refinement maps",
							"∃r:prod((prod(num,num→prod(I,Z))→A),prod((prod(num,num→prod(I,Z))→Z),prod( "+
								"                (prod(num,num→prod(I,Z))→M),prod((prod(num,num→prod(I,Z))→M),( "+
								"                        prod(num,num→prod(I,Z))→M))))). "+
								"    «validRefinement»(n,«leafObject»(w),«leftTail»(q,w),«rightTail»(q,w),«resultTail»(q,w),r)",
							By(local, law))
						c.Take(c.TermAs[pointedRefinement]("(w,r)"))
						c.Show(
							"the tuple gives the required root and tail data",
							Simp(Fwd(pairs.Fst), Fwd(pairs.Snd)),
							By(local, refinement))
					}))
				_, selected := b.ObtainAs[Fun[pointLift, pointedRefinement]](
					"choose the witnesses independently over each initial lift",
					"∃p:(prod(I,Z)→prod(prod(A,prod(Z,prod(M,prod(M,M)))),prod((prod(num,num→prod(I,Z))→A),prod( "+
						"                    (prod(num,num→prod(I,Z))→Z),prod((prod(num,num→prod(I,Z))→M),prod( "+
						"                            (prod(num,num→prod(I,Z))→M),(prod(num,num→prod(I,Z))→M))))))). "+
						"∀q:prod(I,Z). "+
						"    q∈godement_lifts(X,P,U) ⇒ «chosenRefinement»(q,p(q))",
					By(
						ready,
						functions.ChooseOn.At(
							b.TermAs[Fun2[pointLift, pointedRefinement, Bool]]("«chosenRefinement»"),
							b.TermAs[Set[pointLift]]("godement_lifts(X,P,U)"))))
				o, oDef := b.LetAs[Fun[liftPath, A]](
					"O", "«graftA»((λq:prod(I,Z). «leafObject»(fst(p(q)))),(λq:prod(I,Z). «wObject»(snd(p(q)))))")
				_, zDef := b.LetAs[Fun[liftPath, Z]](
					"Zf", "«graftZ»((λq:prod(I,Z). «leafLift»(fst(p(q)))),(λq:prod(I,Z). «wLift»(snd(p(q)))))")
				g, gDef := b.LetAs[Fun[liftPath, M]](
					"G", "«graftM»((λq:prod(I,Z). «leftArrow»(fst(p(q)))),(λq:prod(I,Z). «wLeft»(snd(p(q)))))")
				h, hDef := b.LetAs[Fun[liftPath, M]](
					"Hf", "«graftM»((λq:prod(I,Z). «rightArrow»(fst(p(q)))),(λq:prod(I,Z). «wRight»(snd(p(q)))))")
				k, kDef := b.LetAs[Fun[liftPath, M]](
					"Kf", "«graftM»((λq:prod(I,Z). «resultArrow»(fst(p(q)))),(λq:prod(I,Z). «wResult»(snd(p(q)))))")
				graftM := godement_trees.GodementGraftChoices.Inst(
					TypeBinder.BindI[I](), TypeBinder.BindZ[Z](), TypeBinder.BindE[M]())
				graftA := b.Have(
					"the grafted map O reads the root and the positive tail",
					"∀q:prod(I,Z). "+
						"    O(«singlePath»(q))=(λq:prod(I,Z). «leafObject»(fst(p(q))))(q) ∧ "+
						"    (∀e:prod(num,num→prod(I,Z)). "+
						"        0<fst(e) ⇒ O(«prependLift»(q,e))=(λq:prod(I,Z). «wObject»(snd(p(q))))(q,e))",
					Simp(Fwd(oDef)),
					By(At(
						godement_trees.GodementGraftChoices,
						b.TermAs[Fun[pointLift, A]]("λq:prod(I,Z). «leafObject»(fst(p(q)))"),
						b.TermAs[Fun2[pointLift, liftPath, A]]("λq:prod(I,Z). «wObject»(snd(p(q)))"))))
				graftZ := b.Have(
					"the grafted map Zf reads the root and the positive tail",
					"∀q:prod(I,Z). "+
						"    Zf(«singlePath»(q))=(λq:prod(I,Z). «leafLift»(fst(p(q))))(q) ∧ "+
						"    (∀e:prod(num,num→prod(I,Z)). "+
						"        0<fst(e) ⇒ Zf(«prependLift»(q,e))=(λq:prod(I,Z). «wLift»(snd(p(q))))(q,e))",
					Simp(Fwd(zDef)),
					By(At(
						godement_trees.GodementGraftChoices,
						b.TermAs[Fun[pointLift, Z]]("λq:prod(I,Z). «leafLift»(fst(p(q)))"),
						b.TermAs[Fun2[pointLift, liftPath, Z]]("λq:prod(I,Z). «wLift»(snd(p(q)))"))))
				graftG := b.Have(
					"the grafted map G reads the root and the positive tail",
					"∀q:prod(I,Z). "+
						"    G(«singlePath»(q))=(λq:prod(I,Z). «leftArrow»(fst(p(q))))(q) ∧ "+
						"    (∀e:prod(num,num→prod(I,Z)). "+
						"        0<fst(e) ⇒ G(«prependLift»(q,e))=(λq:prod(I,Z). «wLeft»(snd(p(q))))(q,e))",
					Simp(Fwd(gDef)),
					By(graftM.At(
						b.TermAs[Fun[pointLift, M]]("λq:prod(I,Z). «leftArrow»(fst(p(q)))"),
						b.TermAs[Fun2[pointLift, liftPath, M]]("λq:prod(I,Z). «wLeft»(snd(p(q)))"))))
				graftH := b.Have(
					"the grafted map Hf reads the root and the positive tail",
					"∀q:prod(I,Z). "+
						"    Hf(«singlePath»(q))=(λq:prod(I,Z). «rightArrow»(fst(p(q))))(q) ∧ "+
						"    (∀e:prod(num,num→prod(I,Z)). "+
						"        0<fst(e) ⇒ Hf(«prependLift»(q,e))=(λq:prod(I,Z). «wRight»(snd(p(q))))(q,e))",
					Simp(Fwd(hDef)),
					By(graftM.At(
						b.TermAs[Fun[pointLift, M]]("λq:prod(I,Z). «rightArrow»(fst(p(q)))"),
						b.TermAs[Fun2[pointLift, liftPath, M]]("λq:prod(I,Z). «wRight»(snd(p(q)))"))))
				graftK := b.Have(
					"the grafted map Kf reads the root and the positive tail",
					"∀q:prod(I,Z). "+
						"    Kf(«singlePath»(q))=(λq:prod(I,Z). «resultArrow»(fst(p(q))))(q) ∧ "+
						"    (∀e:prod(num,num→prod(I,Z)). "+
						"        0<fst(e) ⇒ Kf(«prependLift»(q,e))=(λq:prod(I,Z). «wResult»(snd(p(q))))(q,e))",
					Simp(Fwd(kDef)),
					By(graftM.At(
						b.TermAs[Fun[pointLift, M]]("λq:prod(I,Z). «resultArrow»(fst(p(q)))"),
						b.TermAs[Fun2[pointLift, liftPath, M]]("λq:prod(I,Z). «wResult»(snd(p(q)))"))))
				whole := b.Have(
					"the five grafted maps witness the combination of the original trees",
					"∃r:prod((prod(num,num→prod(I,Z))→A),prod((prod(num,num→prod(I,Z))→Z),prod( "+
						"                (prod(num,num→prod(I,Z))→M),prod((prod(num,num→prod(I,Z))→M),( "+
						"                        prod(num,num→prod(I,Z))→M))))). "+
						"    «validRefinement»(n+1,U,σ,τ,ρ,r)",
					Derive(func(c *Argument) {
						c.Take(c.TermAs[refinementChoice]("(O,Zf,G,Hf,Kf)"))
						c.Do(Simp(Fwd(pairs.Fst), Fwd(pairs.Snd)))
						path := c.FixAs[liftPath]("c")
						L := c.FixAs[Nat]("L")
						bounds := c.Assume()
						c.Cases(c.Term("L=1"))
						c.When(
							"the path has only its first lift",
							func(d *Argument, one Fact) {
								q, first := d.ObtainAs[pointLift](
									"the first lift determines this path",
									"∃q:prod(I,Z). q∈godement_lifts(X,P,U) ∧ c=«singlePath»(q)",
									By(bounds, one, godement_trees.GodementSinglePath.At(X, P, U, o, path)))
								root := d.Have(
									"the chosen data satisfy the first neighbourhood condition",
									"«rootRefines»(q,fst(p(q)))",
									By(first, selected.At(q)))
								notLast := d.Have(
									"the first position is before the full length",
									"L≠n+1+1 ∧ L-1=0",
									ByArith(one))
								firstPath := d.Have(
									"the singleton path is the selected first path",
									"c=«singlePath»(q)",
									By(first))
								rootSizes := d.Conjuncts(
									notLast,
									"the first path is not a leaf",
									"the first lift has index zero")
								liftAtRoot := d.Have(
									"the last lift of this singleton path is q",
									"snd(c,L-1)=q",
									Simp(Fwd(firstPath), Fwd(rootSizes[1]), Fwd(pairs.Snd), Fwd(carrier.SingleEntry)),
									Basic())
								objectRoot := d.Conjuncts(
									graftA.At(q),
									"read the root choice",
									"read the remaining choices")[0]
								liftRoot := d.Conjuncts(
									graftZ.At(q),
									"read the root choice",
									"read the remaining choices")[0]
								leftRoot := d.Conjuncts(
									graftG.At(q),
									"read the root choice",
									"read the remaining choices")[0]
								rightRoot := d.Conjuncts(
									graftH.At(q),
									"read the root choice",
									"read the remaining choices")[0]
								resultRoot := d.Conjuncts(
									graftK.At(q),
									"read the root choice",
									"read the remaining choices")[0]
								leftPush := d.Have(
									"pushing the first path along the left arrows keeps its only lift",
									"godement_chain_push(a,G,«singlePath»(q))=«singlePath»(q)",
									By(godement_trees.GodementPushSinglePath.At(a, g, q)))
								rightPush := d.Have(
									"pushing the first path along the right arrows keeps its only lift",
									"godement_chain_push(a,Hf,«singlePath»(q))=«singlePath»(q)",
									By(godement_trees.GodementPushSinglePath.At(a, h, q)))
								resultPush := d.Have(
									"pushing the first path along the result arrows keeps its only lift",
									"godement_chain_push(a,Kf,«singlePath»(q))=«singlePath»(q)",
									By(godement_trees.GodementPushSinglePath.At(a, k, q)))
								d.Show(
									"grafting reads the chosen first neighbourhood and arrows",
									Simp(
										Fwd(liftAtRoot),
										Fwd(rootSizes[0]),
										Fwd(objectRoot),
										Fwd(liftRoot),
										Fwd(leftRoot),
										Fwd(rightRoot),
										Fwd(resultRoot),
										Fwd(leftPush),
										Fwd(rightPush),
										Fwd(resultPush),
										Fwd(firstPath)),
									By(root))
							})
						c.Otherwise(
							"the path has a nonempty tail",
							func(d *Argument, notOne Fact) {
								tailLength := d.TermAs[Nat]("L-1")
								isLong := d.Have(
									"the tail length is positive and at most the smaller depth",
									"0<L-1 ∧ L-1≤n+1 ∧ L-1+1=L ∧ ((L=n+1+1) ⇒ L-1=n+1)",
									ByArith(bounds, notOne))
								len := d.Have(
									"the path's stored length is L",
									"fst(c)=L",
									By(bounds, godement_trees.GodementPathMembership.At(X, P, U, o, L, path)))
								decompose := d.Have(
									"the path consists of a first lift and a tail",
									"∃q:prod(I,Z). ∃d:prod(num,num→prod(I,Z)). c=«prependLift»(q,d) ∧ fst(d)=L-1",
									Derive(func(e *Argument) {
										e.Take(e.TermAs[pointLift]("snd(c,0)"))
										e.Take(e.TermAs[liftPath]("«pathTail»(c)"))
										positive := e.Have(
											"the full path is nonempty",
											"0<fst(c)",
											ByArith(bounds, len))
										e.Show(
											"prepend the first entry to the tail",
											SplitConj(
												Case(
													"rebuilding gives the original path",
													By(positive, godement_trees.GodementRebuildPath.At(path))),
												Case(
													"the tail has one fewer entry",
													Simp(Fwd(pairs.Fst)),
													ByArith(len)),
											))
									}))
								q, tail, split := d.Unpack2As[pointLift, liftPath](decompose, "q", "d")
								prefixed := d.Conjuncts(
									split,
									"the full path is a prefixed tail",
									"the stored tail length")[0]
								prefixedO := d.TermAs[Fun[liftPath, A]]("λe:prod(num,num→prod(I,Z)). O(«prependLift»(q,e))")
								pathParts := d.Have(
									"the first lift lies over the base and the tail is a path through the grafted choices",
									"q∈godement_lifts(X,P,U) ∧ "+
										"d∈godement_paths(X,P,O(«singlePath»(q)),λe:prod(num,num→prod(I,Z)). O(«prependLift»(q,e)),L-1)",
									By(
										Normalized,
										bounds,
										isLong,
										split,
										godement_trees.GodementPrependPaths.At(X, P, U, o, q, tail, tailLength)))
								tailObject := d.TermAs[A]("«leafObject»(fst(p(q)))")
								tailMap := d.TermAs[Fun[liftPath, A]]("«wObject»(snd(p(q)))")
								obj := d.Conjuncts(
									graftA.At(q),
									"the root object",
									"objects on positive tails")
								pathSets := d.Have(
									"tail paths read the chosen local objects",
									"godement_paths(X,P,«leafObject»(fst(p(q))),λe:prod(num,num→prod(I,Z)). O(«prependLift»(q,e)),L-1)=godement_paths( "+
										"    X,P,«leafObject»(fst(p(q))),«wObject»(snd(p(q))),L-1)",
									By(
										obj[1],
										godement_trees.GodementPaddedPathCongruence.At(X, P, tailObject, prefixedO, tailMap, tailLength)))
								tailPath := d.Have(
									"the tail belongs to the paths of the selected refinement",
									"d∈godement_paths(X,P,«leafObject»(fst(p(q))),«wObject»(snd(p(q))),L-1)",
									By(pathParts, obj[0], pathSets))
								valid := d.Have(
									"the chosen local witness satisfies the refinement law",
									"«validRefinement»( "+
										"    n,«leafObject»(fst(p(q))),«leftTail»(q,fst(p(q))),«rightTail»(q,fst(p(q))),«resultTail»(q,fst(p(q))),snd( "+
										"        p(q)))",
									By(pathParts, selected.At(q)))
								positive := d.Have(
									"the tail is nonempty",
									"0<fst(d)",
									ByArith(isLong, split))
								last := d.Have(
									"the full path and the tail end at the same lift",
									"snd(c,L-1)=snd(d,L-1-1)",
									Derive(func(e *Argument) {
										nonzero := e.Have(
											"the last index follows the root",
											"L-1≠0",
											ByArith(isLong))
										e.Show(
											"read the final entry in the prefixed path",
											Simp(Fwd(prefixed), Fwd(pairs.Snd), Fwd(carrier.PrependEntries), Fwd(nonzero)),
											Basic())
									}))
								readObject := d.Have(
									"the full path reads the chosen tail object",
									"O(c)=«wObject»(snd(p(q)),d)",
									By(Normalized, split, positive, obj[1].At(tail)))
								readLift := d.Have(
									"the full path reads the chosen tail lift",
									"Zf(c)=«wLift»(snd(p(q)),d)",
									By(
										Normalized,
										split,
										positive,
										d.Conjuncts(
											graftZ.At(q),
											"root lift",
											"tail lifts")[1].At(tail)))
								leftParts := d.Conjuncts(
									graftG.At(q),
									"the first left arrow",
									"the left arrows on nonempty tail prefixes")
								leftPush := d.Have(
									"the pushed tails use the selected local left arrows",
									"godement_chain_push(a,λe:prod(num,num→prod(I,Z)). G(«prependLift»(q,e)),d)=godement_chain_push( "+
										"    a,«wLeft»(snd(p(q))),d)",
									By(
										leftParts[1],
										godement_trees.GodementPushCongruence.At(a,
											d.TermAs[Fun[liftPath, M]]("λe:prod(num,num→prod(I,Z)). G(«prependLift»(q,e))"),
											d.TermAs[Fun[liftPath, M]]("«wLeft»(snd(p(q)))"), tail)))
								leftPrefixed := d.Have(
									"pushing the full path along the left arrows uses the pulled subtree",
									"godement_chain_push(a,G,c)=«prependLift»(q,«firstPushedPath»( "+
										"        «leftArrow»(fst(p(q))),godement_chain_push(a,«wLeft»(snd(p(q))),d)))",
									Simp(
										Fwd(prefixed),
										Fwd(godement_trees.GodementPushPrependedPath),
										Fwd(leftParts[0]),
										Fwd(leftPush)),
									Basic())
								leftArrow := d.Have(
									"read the full left arrow from the chosen tail refinement",
									"G(c)=«wLeft»(snd(p(q)),d)",
									By(Normalized, split, positive, leftParts[1].At(tail)))
								leftTree := d.Have(
									"read σ at the full pushed path through its pulled subtree",
									"σ(godement_chain_push(a,G,c))=godement_tree_pull( "+
										"    a,«leftArrow»(fst(p(q))),«subtree»(σ,q),godement_chain_push(a,«wLeft»(snd(p(q))),d))",
									Simp(Fwd(leftPrefixed), Fwd(godement_trees.GodementTreePullDef)),
									Basic())
								rightParts := d.Conjuncts(
									graftH.At(q),
									"the first right arrow",
									"the right arrows on nonempty tail prefixes")
								rightPush := d.Have(
									"the pushed tails use the selected local right arrows",
									"godement_chain_push(a,λe:prod(num,num→prod(I,Z)). Hf(«prependLift»(q,e)),d)=godement_chain_push( "+
										"    a,«wRight»(snd(p(q))),d)",
									By(
										rightParts[1],
										godement_trees.GodementPushCongruence.At(a,
											d.TermAs[Fun[liftPath, M]]("λe:prod(num,num→prod(I,Z)). Hf(«prependLift»(q,e))"),
											d.TermAs[Fun[liftPath, M]]("«wRight»(snd(p(q)))"), tail)))
								rightPrefixed := d.Have(
									"pushing the full path along the right arrows uses the pulled subtree",
									"godement_chain_push(a,Hf,c)=«prependLift»(q,«firstPushedPath»( "+
										"        «rightArrow»(fst(p(q))),godement_chain_push(a,«wRight»(snd(p(q))),d)))",
									Simp(
										Fwd(prefixed),
										Fwd(godement_trees.GodementPushPrependedPath),
										Fwd(rightParts[0]),
										Fwd(rightPush)),
									Basic())
								rightArrow := d.Have(
									"read the full right arrow from the chosen tail refinement",
									"Hf(c)=«wRight»(snd(p(q)),d)",
									By(Normalized, split, positive, rightParts[1].At(tail)))
								rightTree := d.Have(
									"read τ at the full pushed path through its pulled subtree",
									"τ(godement_chain_push(a,Hf,c))=godement_tree_pull( "+
										"    a,«rightArrow»(fst(p(q))),«subtree»(τ,q),godement_chain_push(a,«wRight»(snd(p(q))),d))",
									Simp(Fwd(rightPrefixed), Fwd(godement_trees.GodementTreePullDef)),
									Basic())
								resultParts := d.Conjuncts(
									graftK.At(q),
									"the first result arrow",
									"the result arrows on nonempty tail prefixes")
								resultPush := d.Have(
									"the pushed tails use the selected local result arrows",
									"godement_chain_push(a,λe:prod(num,num→prod(I,Z)). Kf(«prependLift»(q,e)),d)=godement_chain_push( "+
										"    a,«wResult»(snd(p(q))),d)",
									By(
										resultParts[1],
										godement_trees.GodementPushCongruence.At(a,
											d.TermAs[Fun[liftPath, M]]("λe:prod(num,num→prod(I,Z)). Kf(«prependLift»(q,e))"),
											d.TermAs[Fun[liftPath, M]]("«wResult»(snd(p(q)))"), tail)))
								resultPrefixed := d.Have(
									"pushing the full path along the result arrows uses the pulled subtree",
									"godement_chain_push(a,Kf,c)=«prependLift»(q,«firstPushedPath»( "+
										"        «resultArrow»(fst(p(q))),godement_chain_push(a,«wResult»(snd(p(q))),d)))",
									Simp(
										Fwd(prefixed),
										Fwd(godement_trees.GodementPushPrependedPath),
										Fwd(resultParts[0]),
										Fwd(resultPush)),
									Basic())
								resultArrow := d.Have(
									"read the full result arrow from the chosen tail refinement",
									"Kf(c)=«wResult»(snd(p(q)),d)",
									By(Normalized, split, positive, resultParts[1].At(tail)))
								resultTree := d.Have(
									"read ρ at the full pushed path through its pulled subtree",
									"ρ(godement_chain_push(a,Kf,c))=godement_tree_pull( "+
										"    a,«resultArrow»(fst(p(q))),«subtree»(ρ,q),godement_chain_push(a,«wResult»(snd(p(q))),d))",
									Simp(Fwd(resultPrefixed), Fwd(godement_trees.GodementTreePullDef)),
									Basic())
								checked := d.Have(
									"read the chosen refinement checks at the tail",
									"«refinementChecks»( "+
										"    n,«leftTail»(q,fst(p(q))),«rightTail»(q,fst(p(q))),«resultTail»(q,fst(p(q))),snd(p(q)),d,L-1)",
									By(isLong, tailPath, valid.At(tail, tailLength)))
								d.Show(
									"the local refinement gives the objects, lifts, arrows and leaf equation of the full path",
									Simp(
										Fwd(last),
										Fwd(readObject),
										Fwd(readLift),
										Fwd(leftArrow),
										Fwd(leftTree),
										Fwd(rightArrow),
										Fwd(rightTree),
										Fwd(resultArrow),
										Fwd(resultTree)),
									By(isLong, checked))
							})
					}))
				b.Show(
					"some globally grafted maps satisfy the combination definition",
					By(whole, witnessLaw.At(b.TermAs[Nat]("n+1"), U, u, v, σ, τ, ρ)))
			})
	}),
})}

type pointedRefinement = Prod[leafRefinement, refinementChoice]

// godementSuccessorCombination — when, at every lift and root refinement,
// combining the pulled subtrees in degree n is the equation of their classes,
// a combination of trees of degree n + 1 is a combination in degree 0 of their
// flattenings.
var godementSuccessorCombination = godementSuccessorCombinationThm{family.Add(registry.ProofEntry{
	Name: "godementSuccessorCombination",
	Key:  "prop_4753142312e596d9",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A,M). " +
			"∀X:set(I). " +
			"∀P:(I→A→set(Z)). " +
			"∀a:(I→M→Z→Z). " +
			"∀F:(A→module_ops(B,D)). " +
			"∀res:(M→D→D). " +
			"∀n:num. " +
			"∀U:A. " +
			"∀u v:B. " +
			"∀σ τ ρ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))).",
		Hypotheses: []string{
			"∀q:prod(I,Z). ∀w:prod(A,prod(Z,prod(M,prod(M,M)))). " +
				"    q∈godement_lifts(X,P,U) ∧ «rootRefines»(q,w) ⇒ " +
				"    («tailCombination»(q,w) ⇔ «lowerEquation»(q,w))",
		},
		Conclusion: "godement_combination(C,X,P,a,F,res,n+1,U,u,σ,v,τ,ρ) ⇔ " +
			"godement_combination( " +
			"    C,X,P,a,«lowerModule»,«lowerRes»,0,U,u,«flatten»(σ),v,«flatten»(τ),«flatten»(ρ))",
		Abbrev: Abbrev{
			{Name: "leafObject", Text: "λw:prod(A,prod(Z,prod(M,prod(M,M)))). fst(w)"},
			{Name: "leafLift", Text: "λw:prod(A,prod(Z,prod(M,prod(M,M)))). fst(snd(w))"},
			{Name: "leftArrow", Text: "λw:prod(A,prod(Z,prod(M,prod(M,M)))). fst(snd(snd(w)))"},
			{Name: "rightArrow", Text: "λw:prod(A,prod(Z,prod(M,prod(M,M)))). fst(snd(snd(snd(w))))"},
			{Name: "resultArrow", Text: "λw:prod(A,prod(Z,prod(M,prod(M,M)))). snd(snd(snd(snd(w))))"},
			{Name: "rootRefines", Text: "λq:prod(I,Z). λw:prod(A,prod(Z,prod(M,prod(M,M)))). " +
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
				"    a(fst(q),«resultArrow»(w),«leafLift»(w))=fst(snd(ρ(«singlePath»(q))))"},
			{Name: "lowerModule", Text: "godement_module(R,C,X,P,a,F,res,n)"},
			{Name: "lowerClass", Text: "godement_class(R,C,X,P,a,F,res,n)"},
			{Name: "lowerRes", Text: "godement_restriction(R,C,X,P,a,F,res,n)"},
			{Name: "classOfSubtree", Text: "λt:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). λq:prod(I,Z). " +
				"    «lowerClass»(fst(t(«singlePath»(q))),«subtree»(t,q))"},
			{Name: "pulledSubtree", Text: "λt:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"λq:prod(I,Z). " +
				"λf:M. " +
				"    godement_tree_pull(a,f,«subtree»(t,q))"},
			{Name: "tailCombination", Text: "λq:prod(I,Z). λw:prod(A,prod(Z,prod(M,prod(M,M)))). " +
				"    godement_combination(C,X,P,a,F,res,n,«leafObject»(w),u,«pulledSubtree»(σ,q,«leftArrow»(w)), " +
				"        v,«pulledSubtree»(τ,q,«rightArrow»(w)),«pulledSubtree»(ρ,q,«resultArrow»(w)))"},
			{Name: "lowerEquation", Text: "λq:prod(I,Z). λw:prod(A,prod(Z,prod(M,prod(M,M)))). " +
				"    «lowerRes»(«resultArrow»(w),«classOfSubtree»(ρ,q)) = " +
				"    «lowerModule»(«leafObject»(w)).add(«lowerModule»(«leafObject»(w)).smul(u,«lowerRes»( " +
				"                «leftArrow»(w),«classOfSubtree»(σ,q))), " +
				"        «lowerModule»(«leafObject»(w)).smul(v,«lowerRes»(«rightArrow»(w),«classOfSubtree»(τ,q))))"},
		},
	}, func(
		b *Argument,
		_ *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		X *Expr[Set[I]],
		P *Expr[Fun3[I, A, Z, Bool]],
		a *Expr[Fun3[I, M, Z, Z]],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		n *Expr[Nat],
		U *Expr[A],
		u, v *Expr[B],
		σ, τ, ρ *Expr[germTree],
		local Fact,
	) {
		refinement := At(godementSuccessorRefinement, C, X, P, a, F, res, n, U, u, v, σ, τ, ρ)
		flattened := b.Simplified(
			godementZeroCombination.At(
				C,
				X,
				P,
				a,
				b.TermAs[Fun[A, ModuleOps[B, treeClass]]]("«lowerModule»"),
				b.TermAs[Fun2[M, treeClass, treeClass]]("«lowerRes»"),
				U,
				u,
				v,
				b.TermAs[classTree]("«flatten»(σ)"),
				b.TermAs[classTree]("«flatten»(τ)"),
				b.TermAs[classTree]("«flatten»(ρ)")),
			Fwd(pairs.Fst),
			Fwd(pairs.Snd),
			Fwd(carrier.SingleEntry))
		b.Iff()
		b.Forward(
			"pass from the successor refinement to a refinement of its flattened leaves",
			func(c *Argument, combined Fact) {
				tails := c.Have(
					"the successor combination gives the tail refinements",
					Statement{
						Binders: "∀q:prod(I, Z).",
						Hypotheses: []string{
							"q ∈ godement_lifts(X, P, U)",
						},
						Conclusion: "∃w:prod(A, prod(Z, prod(M, prod(M, M)))). " +
							"    «rootRefines»(q, w) ∧ «tailCombination»(q, w)",
					},
					By(combined, refinement))
				flat := c.Have(
					"the flattened leaves have common refinements",
					Statement{
						Binders: "∀q:prod(I, Z).",
						Hypotheses: []string{
							"q ∈ godement_lifts(X, P, U)",
						},
						Conclusion: "∃w:prod(A, prod(Z, prod(M, prod(M, M)))). «rootRefines»(q, w) ∧ «lowerEquation»(q, w)",
					},
					Derive(func(d *Argument) {
						q := d.FixAs[pointLift]("q")
						active := d.Assume()
						w, ref := d.ObtainAs[leafRefinement](
							"take a common first neighbourhood",
							"∃w:prod(A,prod(Z,prod(M,prod(M,M)))). «rootRefines»(q,w) ∧ «tailCombination»(q,w)",
							By(active, tails.At(q)))
						d.Take(w)
						d.Show(
							"use the same first neighbourhood and the equivalent tail condition",
							By(active, ref, local.At(q, w)))
					}))
				c.Show(
					"the flattening is a degree-zero combination",
					By(flat, flattened))
			})
		b.Backward(
			"graft the tail refinements obtained from the flattened leaves",
			func(c *Argument, combined Fact) {
				flat := c.Have(
					"the flattened combination gives common first refinements",
					Statement{
						Binders: "∀q:prod(I, Z).",
						Hypotheses: []string{
							"q ∈ godement_lifts(X, P, U)",
						},
						Conclusion: "∃w:prod(A, prod(Z, prod(M, prod(M, M)))). «rootRefines»(q, w) ∧ «lowerEquation»(q, w)",
					},
					By(combined, flattened))
				tails := c.Have(
					"the first refinements have common tail refinements",
					Statement{
						Binders: "∀q:prod(I, Z).",
						Hypotheses: []string{
							"q ∈ godement_lifts(X, P, U)",
						},
						Conclusion: "∃w:prod(A, prod(Z, prod(M, prod(M, M)))). " +
							"    «rootRefines»(q, w) ∧ «tailCombination»(q, w)",
					},
					Derive(func(d *Argument) {
						q := d.FixAs[pointLift]("q")
						active := d.Assume()
						w, ref := d.ObtainAs[leafRefinement](
							"take a common first neighbourhood",
							"∃w:prod(A,prod(Z,prod(M,prod(M,M)))). «rootRefines»(q,w) ∧ «lowerEquation»(q,w)",
							By(active, flat.At(q)))
						d.Take(w)
						d.Show(
							"use the same first neighbourhood and the equivalent tail condition",
							By(active, ref, local.At(q, w)))
					}))
				c.Show(
					"grafting gives a successor combination",
					By(tails, refinement))
			})
	}),
})}

type subtreeGerm = Set[Prod[A, Prod[Z, treeClass]]]

type subtreeFamily = Fun[pointLift, subtreeGerm]

// godementSubtreeFamilies — the families of germs of the subtree classes of
// the trees of degree n + 1 over U are all the families of germs of classes of
// degree n over U.
var godementSubtreeFamilies = godementSubtreeFamiliesThm{family.Add(registry.ProofEntry{
	Name: "godementSubtreeFamilies",
	Key:  "prop_22c212e215f51cd9",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A,M). " +
			"∀X:set(I). " +
			"∀P:(I→A→set(Z)). " +
			"∀a:(I→M→Z→Z). " +
			"∀F:(A→module_ops(B,D)). " +
			"∀res:(M→D→D). " +
			"∀n:num. " +
			"∀U:A.",
		Conclusion: "image(«subtreeGerms»(U),«nextTrees»(U))=«subtreeGermModule»(U).carrier",
		Abbrev: Abbrev{
			{Name: "lowerModule", Text: "godement_module(R,C,X,P,a,F,res,n)"},
			{Name: "lowerRes", Text: "godement_restriction(R,C,X,P,a,F,res,n)"},
			{Name: "lowerStalk", Text: "λq:prod(I,Z). " +
				"    site_stalk(C,P(fst(q)),a(fst(q)),«lowerModule»,«lowerRes»)"},
			{Name: "classLeafGerm", Text: "λr:(prod(num,num→prod(I,Z))→prod(A,prod(Z,set( " +
				"                    (prod(num,num→prod(I,Z))→prod(A,prod(Z,D))))))). " +
				"λq:prod(I,Z). " +
				"    site_germ( " +
				"        C,P(fst(q)),a(fst(q)),λW:A. «lowerModule»(W).carrier,«lowerRes»,fst(r(«singlePath»(q))),fst(snd(r(«singlePath»(q)))),snd(snd(r(«singlePath»(q)))))"},
			{Name: "classLeafFamily", Text: "λV:A. " +
				"λr:(prod(num,num→prod(I,Z))→prod(A,prod(Z,set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D))))))). " +
				"λq:prod(I,Z). " +
				"    COND(q∈godement_lifts(X,P,V),«classLeafGerm»(r,q),«lowerStalk»(q).zero)"},
			{Name: "subtreeGerms", Text: "λV:A. λt:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"    «classLeafFamily»(V,«flatten»(t))"},
			{Name: "subtreeGermModule", Text: "godement_sheaf(C,X,P,a,«lowerModule»,«lowerRes»)"},
			{Name: "nextTrees", Text: "godement_trees(C,X,P,F,n+1)"},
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
		U *Expr[A],
	) {
		lower := b.TermAs[Fun[A, ModuleOps[B, treeClass]]]("«lowerModule»")
		lowerRes := b.TermAs[Fun2[M, treeClass, treeClass]]("«lowerRes»")
		leaves := b.Conjuncts(
			godementLeafFamilies.At(C, X, P, a, lower, lowerRes, U),
			"a flat tree gives a family of germs",
			"a family of germs has a flat representative")
		flatten := b.Conjuncts(
			godementFlattenSuccessor.At(R, C, X, P, a, F, res, n, U),
			"a valid successor tree flattens to a degree-zero tree of classes",
			"all valid flat roots can be realized")
		germs := b.TermAs[Fun[germTree, subtreeFamily]]("«subtreeGerms»(U)")
		trees := b.TermAs[Set[germTree]]("«nextTrees»(U)")
		b.Show(
			"the successor trees represent the full module of families of subtree germs",
			Simp(Fwd(set_basic.Extension)),
			Derive(func(c *Argument) {
				s := c.FixAs[subtreeFamily]("s")
				c.Iff()
				c.Forward(
					"a family coming from a successor tree is in the target carrier",
					func(d *Argument, in Fact) {
						t, rep := d.ObtainAs[germTree](
							"choose the representative successor tree",
							"∃t:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). s=«subtreeGerms»(U,t) ∧ t∈«nextTrees»(U)",
							By(in, set_basic.InImage.At(germs, trees, s)))
						d.Show(
							"its flattened tree contributes the same family",
							By(rep, flatten[0].At(t), leaves[0].At(d.TermAs[classTree]("«flatten»(t)"))))
					})
				c.Backward(
					"every target family comes from a successor tree",
					func(d *Argument, in Fact) {
						r, rep := d.ObtainAs[classTree](
							"choose a flat tree for the family",
							"∃r:(prod(num,num→prod(I,Z))→prod(A,prod(Z,set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D))))))). "+
								"    r∈godement_trees(C,X,P,«lowerModule»,0,U) ∧ «classLeafFamily»(U,r)=s",
							By(in, leaves[1].At(s)))
						t, chosen := d.ObtainAs[germTree](
							"choose a successor tree with those flat leaves",
							"∃t:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). "+
								"    t∈«nextTrees»(U) ∧ "+
								"    (∀q:prod(I,Z). q∈godement_lifts(X,P,U) ⇒ «flatten»(t,«singlePath»(q))=r(«singlePath»(q)))",
							By(rep, flatten[1].At(r)))
						equal := d.Have(
							"equal first representatives give the same germ family",
							"«subtreeGerms»(U,t)=«classLeafFamily»(U,r)",
							Funext(),
							Derive(func(e *Argument) {
								e.FixAs[pointLift]("q")
								value := e.Have(
									"at an active lift the two families read the same representative",
									"q∈godement_lifts(X,P,U) ⇒ «flatten»(t,«singlePath»(q))=r(«singlePath»(q))",
									By(chosen))
								e.Show(
									"compare the active germs and the inactive zero",
									By(value))
							}))
						d.Show(
							"the chosen successor tree maps to the requested family",
							By(chosen, rep, equal, set_image.FunInImage.At(germs, trees, t)))
					})
			}))
	}),
})}

// godementSuccessorCombinationValues — over the classes of degree n with their
// restrictions and combination law, a combination of trees of degree n + 1 is
// the combination of their families of subtree germs.
var godementSuccessorCombinationValues = godementSuccessorCombinationValuesThm{family.Add(registry.ProofEntry{
	Name: "godementSuccessorCombinationValues",
	Key:  "prop_1d94d2868d6995a0",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A,M). " +
			"∀J:(A→set(set(M))). " +
			"∀X:set(I). " +
			"∀P:(I→A→set(Z)). " +
			"∀a:(I→M→Z→Z). " +
			"∀F:(A→module_ops(B,D)). " +
			"∀res:(M→D→D). " +
			"∀n:num. " +
			"∀U:A. " +
			"∀u v:B. " +
			"∀σ τ ρ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))).",
		Hypotheses: []string{
			"category(C)",
			"«sitePoints»",
			"module_site_presheaf(R,C,«lowerModule»,«lowerRes»)",
			"∀f:M. ∀t:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"    f∈C.morphisms ∧ t∈godement_trees(C,X,P,F,n,C.target(f)) ⇒ " +
				"    «lowerRes»(f,«lowerClass»(C.target(f),t))=«lowerClass»(C.source(f),godement_tree_pull(a,f,t))",
			"∀V:A. ∀u' v':B. ∀s' t' r':(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"    V∈C.objects ∧ " +
				"    u'∈R.carrier ∧ " +
				"    v'∈R.carrier ∧ " +
				"    s'∈godement_trees(C,X,P,F,n,V) ∧ " +
				"    t'∈godement_trees(C,X,P,F,n,V) ∧ " +
				"    r'∈godement_trees(C,X,P,F,n,V) ⇒ " +
				"    (godement_combination(C,X,P,a,F,res,n,V,u',s',v',t',r') ⇔ " +
				"        «lowerClass»(V,r')=«lowerModule»(V).add( " +
				"            «lowerModule»(V).smul(u',«lowerClass»(V,s')),«lowerModule»(V).smul(v',«lowerClass»( " +
				"                    V,t'))))",
			"u∈R.carrier",
			"v∈R.carrier",
			"σ∈godement_trees(C,X,P,F,n+1,U)",
			"τ∈godement_trees(C,X,P,F,n+1,U)",
			"ρ∈godement_trees(C,X,P,F,n+1,U)",
		},
		Conclusion: "godement_combination(C,X,P,a,F,res,n+1,U,u,σ,v,τ,ρ) ⇔ " +
			"«value»(ρ)=«moduleAt».add(«moduleAt».smul(u,«value»(σ)),«moduleAt».smul(v,«value»(τ)))",
		Abbrev: Abbrev{
			{Name: "leafObject", Text: "λw:prod(A,prod(Z,prod(M,prod(M,M)))). fst(w)"},
			{Name: "leafLift", Text: "λw:prod(A,prod(Z,prod(M,prod(M,M)))). fst(snd(w))"},
			{Name: "leftArrow", Text: "λw:prod(A,prod(Z,prod(M,prod(M,M)))). fst(snd(snd(w)))"},
			{Name: "rightArrow", Text: "λw:prod(A,prod(Z,prod(M,prod(M,M)))). fst(snd(snd(snd(w))))"},
			{Name: "resultArrow", Text: "λw:prod(A,prod(Z,prod(M,prod(M,M)))). snd(snd(snd(snd(w))))"},
			{Name: "rootRefines", Text: "λq:prod(I,Z). λw:prod(A,prod(Z,prod(M,prod(M,M)))). " +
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
				"    a(fst(q),«resultArrow»(w),«leafLift»(w))=fst(snd(ρ(«singlePath»(q))))"},
			{Name: "lowerModule", Text: "godement_module(R,C,X,P,a,F,res,n)"},
			{Name: "lowerClass", Text: "godement_class(R,C,X,P,a,F,res,n)"},
			{Name: "lowerRes", Text: "godement_restriction(R,C,X,P,a,F,res,n)"},
			{Name: "classOfSubtree", Text: "λt:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). λq:prod(I,Z). " +
				"    «lowerClass»(fst(t(«singlePath»(q))),«subtree»(t,q))"},
			{Name: "pulledSubtree", Text: "λt:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"λq:prod(I,Z). " +
				"λf:M. " +
				"    godement_tree_pull(a,f,«subtree»(t,q))"},
			{Name: "tailCombination", Text: "λq:prod(I,Z). λw:prod(A,prod(Z,prod(M,prod(M,M)))). " +
				"    godement_combination(C,X,P,a,F,res,n,«leafObject»(w),u,«pulledSubtree»(σ,q,«leftArrow»(w)), " +
				"        v,«pulledSubtree»(τ,q,«rightArrow»(w)),«pulledSubtree»(ρ,q,«resultArrow»(w)))"},
			{Name: "lowerEquation", Text: "λq:prod(I,Z). λw:prod(A,prod(Z,prod(M,prod(M,M)))). " +
				"    «lowerRes»(«resultArrow»(w),«classOfSubtree»(ρ,q)) = " +
				"    «lowerModule»(«leafObject»(w)).add(«lowerModule»(«leafObject»(w)).smul(u,«lowerRes»( " +
				"                «leftArrow»(w),«classOfSubtree»(σ,q))), " +
				"        «lowerModule»(«leafObject»(w)).smul(v,«lowerRes»(«rightArrow»(w),«classOfSubtree»(τ,q))))"},
			{Name: "moduleAt", Text: "godement_sheaf(C,X,P,a,«lowerModule»,«lowerRes»,U)"},
			{Name: "value", Text: "λt:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). λq:prod(I,Z). " +
				"    COND( " +
				"        q∈godement_lifts(X,P,U),site_germ(C,P(fst(q)),a(fst(q)),λW:A. «lowerModule»(W).carrier,«lowerRes»,fst(t(«singlePath»(q))),fst(snd(t(«singlePath»(q)))),«classOfSubtree»(t,q)),site_stalk( " +
				"            C,P(fst(q)),a(fst(q)),«lowerModule»,«lowerRes»).zero)"},
			{Name: "flatValue", Text: "λr:(prod(num,num→prod(I,Z))→prod(A,prod(Z,set( " +
				"                    (prod(num,num→prod(I,Z))→prod(A,prod(Z,D))))))). " +
				"λq:prod(I,Z). " +
				"    COND( " +
				"        q∈godement_lifts(X,P,U),site_germ(C,P(fst(q)),a(fst(q)),λW:A. «lowerModule»(W).carrier,«lowerRes»,fst(r(«singlePath»(q))),fst(snd(r(«singlePath»(q)))),snd(snd(r(«singlePath»(q))))),site_stalk( " +
				"            C,P(fst(q)),a(fst(q)),«lowerModule»,«lowerRes»).zero)"},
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
		n *Expr[Nat],
		U *Expr[A],
		u, v *Expr[B],
		σ, τ, ρ *Expr[germTree],
		given Fact,
	) {
		h := b.Conjuncts(
			given,
			"the category",
			"each index is a point",
			"the lower module presheaf",
			"lower restriction on representatives",
			"lower combination on classes",
			"the first scalar",
			"the second scalar",
			"the left successor tree",
			"the right successor tree",
			"the output successor tree")
		lower := b.TermAs[Fun[A, ModuleOps[B, treeClass]]]("«lowerModule»")
		lowerRes := b.TermAs[Fun2[M, treeClass, treeClass]]("«lowerRes»")
		flatten := b.Conjuncts(
			godementFlattenSuccessor.At(R, C, X, P, a, F, res, n, U),
			"flattening preserves validity",
			"flattened representatives are realizable")[0]
		flatσ, flatτ, flatρ :=
			b.TermAs[classTree]("«flatten»(σ)"),
			b.TermAs[classTree]("«flatten»(τ)"),
			b.TermAs[classTree]("«flatten»(ρ)")
		flatValid := b.Have(
			"flattening each tree produces a legal degree-zero tree of classes",
			"«flatten»(σ)∈godement_trees(C,X,P,«lowerModule»,0,U) ∧ "+
				"«flatten»(τ)∈godement_trees(C,X,P,«lowerModule»,0,U) ∧ "+
				"«flatten»(ρ)∈godement_trees(C,X,P,«lowerModule»,0,U)",
			By(h[7], h[8], h[9], flatten.At(σ), flatten.At(τ), flatten.At(ρ)))
		successorTrees := At(godement_trees.GodementSuccessorTrees, C, X, P, F, n, U)
		pullTrees := At(godement_trees.GodementPullTrees, C, J, X, P, a, F, n)
		cat := h[0]
		local := b.Have(
			"at every first refinement, the lower combination of pulled subtrees is the equation of classes",
			Statement{
				Binders: "∀q:prod(I, Z). ∀w:prod(A, prod(Z, prod(M, prod(M, M)))).",
				Hypotheses: []string{
					"q ∈ godement_lifts(X, P, U)",
					"«rootRefines»(q, w)",
				},
				Conclusion: "«tailCombination»(q, w) ⇔ «lowerEquation»(q, w)",
			},
			Derive(func(c *Argument) {
				c.FixAs[pointLift]("q")
				c.FixAs[leafRefinement]("w")
				root := c.Assume()
				V := c.TermAs[A]("«leafObject»(w)")
				leftSubtree := c.TermAs[germTree]("«subtree»(σ,q)")
				leftArrow := c.TermAs[M]("«leftArrow»(w)")
				leftValid := c.Have(
					"the subtree of σ is valid over the target of its arrow",
					"«leftArrow»(w)∈C.morphisms ∧ "+
						"C.source(«leftArrow»(w))=«leafObject»(w) ∧ "+
						"«subtree»(σ,q)∈godement_trees(C,X,P,F,n,C.target(«leftArrow»(w)))",
					By(root, h[7], successorTrees.At(σ)))
				leftPulled := c.TermAs[germTree]("godement_tree_pull(a,«leftArrow»(w),«subtree»(σ,q))")
				leftIn := c.Have(
					"the pulled subtree of σ is valid over the common refinement",
					"godement_tree_pull(a,«leftArrow»(w),«subtree»(σ,q))∈godement_trees(C,X,P,F,n,«leafObject»(w))",
					By(cat, h[1], leftValid, pullTrees.At(leftArrow, leftSubtree)))
				leftRead := c.Have(
					"restriction of the subtree class of σ reads its pulled subtree",
					"«lowerRes»(«leftArrow»(w),«classOfSubtree»(σ,q))=«lowerClass»( "+
						"    «leafObject»(w),godement_tree_pull(a,«leftArrow»(w),«subtree»(σ,q)))",
					By(root, leftValid, h[3].At(leftArrow, leftSubtree)))
				rightSubtree := c.TermAs[germTree]("«subtree»(τ,q)")
				rightArrow := c.TermAs[M]("«rightArrow»(w)")
				rightValid := c.Have(
					"the subtree of τ is valid over the target of its arrow",
					"«rightArrow»(w)∈C.morphisms ∧ "+
						"C.source(«rightArrow»(w))=«leafObject»(w) ∧ "+
						"«subtree»(τ,q)∈godement_trees(C,X,P,F,n,C.target(«rightArrow»(w)))",
					By(root, h[8], successorTrees.At(τ)))
				rightPulled := c.TermAs[germTree]("godement_tree_pull(a,«rightArrow»(w),«subtree»(τ,q))")
				rightIn := c.Have(
					"the pulled subtree of τ is valid over the common refinement",
					"godement_tree_pull(a,«rightArrow»(w),«subtree»(τ,q))∈godement_trees(C,X,P,F,n,«leafObject»(w))",
					By(cat, h[1], rightValid, pullTrees.At(rightArrow, rightSubtree)))
				rightRead := c.Have(
					"restriction of the subtree class of τ reads its pulled subtree",
					"«lowerRes»(«rightArrow»(w),«classOfSubtree»(τ,q))=«lowerClass»( "+
						"    «leafObject»(w),godement_tree_pull(a,«rightArrow»(w),«subtree»(τ,q)))",
					By(root, rightValid, h[3].At(rightArrow, rightSubtree)))
				resultSubtree := c.TermAs[germTree]("«subtree»(ρ,q)")
				resultArrow := c.TermAs[M]("«resultArrow»(w)")
				resultValid := c.Have(
					"the subtree of ρ is valid over the target of its arrow",
					"«resultArrow»(w)∈C.morphisms ∧ "+
						"C.source(«resultArrow»(w))=«leafObject»(w) ∧ "+
						"«subtree»(ρ,q)∈godement_trees(C,X,P,F,n,C.target(«resultArrow»(w)))",
					By(root, h[9], successorTrees.At(ρ)))
				resultPulled := c.TermAs[germTree]("godement_tree_pull(a,«resultArrow»(w),«subtree»(ρ,q))")
				resultIn := c.Have(
					"the pulled subtree of ρ is valid over the common refinement",
					"godement_tree_pull(a,«resultArrow»(w),«subtree»(ρ,q))∈godement_trees(C,X,P,F,n,«leafObject»(w))",
					By(cat, h[1], resultValid, pullTrees.At(resultArrow, resultSubtree)))
				resultRead := c.Have(
					"restriction of the subtree class of ρ reads its pulled subtree",
					"«lowerRes»(«resultArrow»(w),«classOfSubtree»(ρ,q))=«lowerClass»( "+
						"    «leafObject»(w),godement_tree_pull(a,«resultArrow»(w),«subtree»(ρ,q)))",
					By(root, resultValid, h[3].At(resultArrow, resultSubtree)))
				c.Show(
					"apply the lower linear combination law to the pulled representatives",
					By(
						root,
						h[5],
						h[6],
						h[4].At(V, u, v, leftPulled, rightPulled, resultPulled),
						leftIn,
						leftRead,
						rightIn,
						rightRead,
						resultIn,
						resultRead))
			}))
		flattenCombo := godementSuccessorCombination.At(
			R, C, X, P, a, F, res, n, U, u, v, σ, τ, ρ)
		zeroCombo := godementZeroCombinationValues.At(
			R, C, J, X, P, a, lower, lowerRes, U, u, v, flatσ, flatτ, flatρ)
		first := b.Have(
			"flattening preserves and reflects the tree combination",
			"godement_combination(C,X,P,a,F,res,n+1,U,u,σ,v,τ,ρ) ⇔ "+
				"godement_combination( "+
				"    C,X,P,a,«lowerModule»,«lowerRes»,0,U,u,«flatten»(σ),v,«flatten»(τ),«flatten»(ρ))",
			By(local, flattenCombo))
		flattenReads := b.Have(
			"the germ family of a flattened tree is its subtree germ family: the chain of q has first entry q",
			"∀t:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). «flatValue»(«flatten»(t))=«value»(t)",
			Simp(Fwd(pairs.Fst), Fwd(pairs.Snd), Fwd(carrier.SingleEntry)),
			Basic())
		flatValues := b.Have(
			"the flattened combination computes the product combination of its leaf values",
			"godement_combination( "+
				"    C,X,P,a,«lowerModule»,«lowerRes»,0,U,u,«flatten»(σ),v,«flatten»(τ),«flatten»(ρ)) ⇔ "+
				"«flatValue»(«flatten»(ρ))=«moduleAt».add( "+
				"    «moduleAt».smul(u,«flatValue»(«flatten»(σ))),«moduleAt».smul(v,«flatValue»(«flatten»(τ))))",
			By(h[1], h[2], h[5], h[6], flatValid, zeroCombo))
		second := b.Simplified(flatValues, Fwd(flattenReads))
		b.Show(
			"the two equivalent combinations read the same linear combination of subtree germs",
			By(first, second))
	}),
})}

// GodementSuccessorIdentification — the classes of degree n + 1 over U are
// identified, by reading the families of germs of their subtrees, with the
// families of germs of the classes of degree n over U.
var GodementSuccessorIdentification = godementSuccessorIdentificationThm{family.Add(registry.ProofEntry{
	Name: "GodementSuccessorIdentification",
	Key:  "prop_21e23acafd862d0c",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A,M). " +
			"∀J:(A→set(set(M))). " +
			"∀X:set(I). " +
			"∀P:(I→A→set(Z)). " +
			"∀a:(I→M→Z→Z). " +
			"∀F:(A→module_ops(B,D)). " +
			"∀res:(M→D→D). " +
			"∀n:num. " +
			"∀U:A.",
		Hypotheses: []string{
			"coverage(C,J)",
			"«sitePoints»",
			"module_site_presheaf(R,C,«lowerModule»,«lowerRes»)",
			"∀f:M. ∀t:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"    f∈C.morphisms ∧ t∈godement_trees(C,X,P,F,n,C.target(f)) ⇒ " +
				"    «lowerRes»(f,«lowerClass»(C.target(f),t))=«lowerClass»(C.source(f),godement_tree_pull(a,f,t))",
			"∀V:A. ∀u' v':B. ∀s' t' r':(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"    V∈C.objects ∧ " +
				"    u'∈R.carrier ∧ " +
				"    v'∈R.carrier ∧ " +
				"    s'∈godement_trees(C,X,P,F,n,V) ∧ " +
				"    t'∈godement_trees(C,X,P,F,n,V) ∧ " +
				"    r'∈godement_trees(C,X,P,F,n,V) ⇒ " +
				"    (godement_combination(C,X,P,a,F,res,n,V,u',s',v',t',r') ⇔ " +
				"        «lowerClass»(V,r')=«lowerModule»(V).add( " +
				"            «lowerModule»(V).smul(u',«lowerClass»(V,s')),«lowerModule»(V).smul(v',«lowerClass»( " +
				"                    V,t'))))",
			"U∈C.objects",
		},
		Conclusion: "module_isomorphism(R,«nextModule»,«subtreeGermModule»(U),«readSubtrees»(U)) ∧ " +
			"(∀t:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
			"    t∈«nextTrees»(U) ⇒ " +
			"    «nextClass»(t)=«familyFiber»(«subtreeGerms»(U,t)) ∧ " +
			"    «nextClass»(t)∈«nextModule».carrier ∧ " +
			"    «readSubtrees»(U,«nextClass»(t))=«subtreeGerms»(U,t)) ∧ " +
			"(∀u v:B. ∀σ τ ρ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
			"    u∈R.carrier ∧ v∈R.carrier ∧ σ∈«nextTrees»(U) ∧ τ∈«nextTrees»(U) ∧ ρ∈«nextTrees»(U) ⇒ " +
			"    («nextCombination»(u,σ,v,τ,ρ) ⇔ " +
			"        «nextClass»(ρ)=«nextModule».add(«nextModule».smul(u,«nextClass»(σ)),«nextModule».smul( " +
			"                v,«nextClass»(τ)))))",
		Abbrev: Abbrev{
			{Name: "lowerModule", Text: "godement_module(R,C,X,P,a,F,res,n)"},
			{Name: "lowerClass", Text: "godement_class(R,C,X,P,a,F,res,n)"},
			{Name: "lowerRes", Text: "godement_restriction(R,C,X,P,a,F,res,n)"},
			{Name: "lowerStalk", Text: "λq:prod(I,Z). " +
				"    site_stalk(C,P(fst(q)),a(fst(q)),«lowerModule»,«lowerRes»)"},
			{Name: "classLeafGerm", Text: "λr:(prod(num,num→prod(I,Z))→prod(A,prod(Z,set( " +
				"                    (prod(num,num→prod(I,Z))→prod(A,prod(Z,D))))))). " +
				"λq:prod(I,Z). " +
				"    site_germ( " +
				"        C,P(fst(q)),a(fst(q)),λW:A. «lowerModule»(W).carrier,«lowerRes»,fst(r(«singlePath»(q))),fst(snd(r(«singlePath»(q)))),snd(snd(r(«singlePath»(q)))))"},
			{Name: "classLeafFamily", Text: "λV:A. " +
				"λr:(prod(num,num→prod(I,Z))→prod(A,prod(Z,set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D))))))). " +
				"λq:prod(I,Z). " +
				"    COND(q∈godement_lifts(X,P,V),«classLeafGerm»(r,q),«lowerStalk»(q).zero)"},
			{Name: "subtreeGerms", Text: "λV:A. λt:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"    «classLeafFamily»(V,«flatten»(t))"},
			{Name: "subtreeGermModule", Text: "godement_sheaf(C,X,P,a,«lowerModule»,«lowerRes»)"},
			{Name: "readSubtrees", Text: "λV:A. " +
				"λγ:set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D)))). " +
				"λq:prod(I,Z). " +
				"    COND( " +
				"        q∈godement_lifts(X,P,V),⋃{«classLeafGerm»(«flatten»(t),q):set(prod(A,prod(Z,set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D))))))) | t:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))) | t∈γ},«lowerStalk»( " +
				"            q).zero)"},
			{Name: "nextTrees", Text: "godement_trees(C,X,P,F,n+1)"},
			{Name: "familyFiber", Text: "λs:(prod(I,Z)→set( " +
				"            prod(A,prod(Z,set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D)))))))). " +
				"    {t:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))) | t∈«nextTrees»(U) ∧ «subtreeGerms»(U,t)=s}"},
			{Name: "nextCombination", Text: "godement_combination(C,X,P,a,F,res,n+1,U)"},
			{Name: "nextModule", Text: "godement_module(R,C,X,P,a,F,res,n+1,U)"},
			{Name: "nextClass", Text: "godement_class(R,C,X,P,a,F,res,n+1,U)"},
			{Name: "abstractClass", Text: "λt:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"    {r:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))) | " +
				"        r∈«nextTrees»(U) ∧ «nextCombination»(R.one,t,R.zero,t,r)}"},
			{Name: "abstractAdd", Text: "λγ:set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D)))). " +
				"λδ:set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D)))). " +
				"    {r:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))) | " +
				"        r∈«nextTrees»(U) ∧ " +
				"        (∃s t:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"            s∈γ ∧ t∈δ ∧ «nextCombination»(R.one,s,R.one,t,r))}"},
			{Name: "abstractZero", Text: "{r:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))) | " +
				"    r∈«nextTrees»(U) ∧ «nextCombination»(R.zero,r,R.zero,r,r)}"},
			{Name: "abstractNeg", Text: "λγ:set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D)))). " +
				"    {r:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))) | " +
				"        r∈«nextTrees»(U) ∧ " +
				"        (∃t:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"            t∈γ ∧ «nextCombination»(R.neg(R.one),t,R.zero,t,r))}"},
			{Name: "abstractScale", Text: "λu:B. λγ:set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D)))). " +
				"    {r:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))) | " +
				"        r∈«nextTrees»(U) ∧ " +
				"        (∃t:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"            t∈γ ∧ «nextCombination»(u,t,R.zero,t,r))}"},
			{Name: "abstractModule", Text: "mk_module( " +
				"    «abstractAdd»,«abstractZero»,«abstractNeg»,«abstractScale»,{ " +
				"        «abstractClass»(t):set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D)))) | " +
				"        t:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))) | " +
				"        t∈«nextTrees»(U)})"},
			{Name: "subtreeRestriction", Text: "godement_sheaf_restriction(C,X,P,a,«lowerModule»,«lowerRes»)"},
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
		n *Expr[Nat],
		U *Expr[A],
		given Fact,
	) {
		h := b.Conjuncts(
			given,
			"the coverage",
			"each index is a point",
			"the lower module presheaf",
			"the lower restriction law",
			"the lower combination law",
			"the object")
		lower := b.TermAs[Fun[A, ModuleOps[B, treeClass]]]("«lowerModule»")
		lowerRes := b.TermAs[Fun2[M, treeClass, treeClass]]("«lowerRes»")
		presheaf := b.Have(
			"the families of germs of lower classes form a module presheaf",
			"module_site_presheaf(R,C,«subtreeGermModule»,«subtreeRestriction»)",
			By(
				h[0],
				h[1],
				h[2],
				site.CoverageCategory.At(C, J),
				godement_germ_families.GodementFamiliesPresheaf.At(R, C, J, X, P, a, lower, lowerRes)))
		targetOn := b.Have(
			"the families over the object form a module",
			"module_on(R,«subtreeGermModule»(U))",
			By(
				h[5],
				presheaf,
				site.ModuleSitePresheafDef.At(
					R,
					C,
					b.TermAs[Fun[A, ModuleOps[B, subtreeFamily]]]("«subtreeGermModule»"),
					b.TermAs[Fun2[M, subtreeFamily, subtreeFamily]]("«subtreeRestriction»"))))
		image := godementSubtreeFamilies.At(R, C, X, P, a, F, res, n, U)
		combination := b.Have(
			"the successor combination records the linear combination of subtree germ families",
			Statement{
				Binders: "∀u v:B. ∀σ τ ρ:(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))).",
				Hypotheses: []string{
					"u ∈ R.carrier",
					"v ∈ R.carrier",
					"σ ∈ «nextTrees»(U)",
					"τ ∈ «nextTrees»(U)",
					"ρ ∈ «nextTrees»(U)",
				},
				Conclusion: "«nextCombination»(u, σ, v, τ, ρ) ⇔ " +
					"«subtreeGerms»(U, ρ) = " +
					"«subtreeGermModule»(U).add(«subtreeGermModule»(U).smul(u, «subtreeGerms»(U, σ)), " +
					"    «subtreeGermModule»(U).smul(v, «subtreeGerms»(U, τ)))",
			},
			Simp(Fwd(pairs.Fst), Fwd(pairs.Snd), Fwd(carrier.SingleEntry)),
			Derive(func(c *Argument) {
				u, v := c.FixAs[B]("u"), c.FixAs[B]("v")
				sigma, tau, rho := c.FixAs[germTree]("σ"), c.FixAs[germTree]("τ"), c.FixAs[germTree]("ρ")
				c.Show(
					"apply the successor combination law to the three families",
					By(
						h[0],
						h[1],
						h[2],
						h[3],
						h[4],
						c.Assume(),
						site.CoverageCategory.At(C, J),
						godementSuccessorCombinationValues.At(
							R, C, J, X, P, a, F, res, n, U, u, v, sigma, tau, rho)))
			}))
		readFiber := b.Have(
			"the map of classes reads the common germ family of its nonempty fiber",
			Statement{
				Binders: "∀t:(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))).",
				Hypotheses: []string{
					"t ∈ «nextTrees»(U)",
				},
				Conclusion: "«readSubtrees»(U, «familyFiber»(«subtreeGerms»(U, t))) = «subtreeGerms»(U, t)",
			},
			Derive(func(c *Argument) {
				t := c.FixAs[germTree]("t")
				valid := c.Assume()
				fiber := c.TermAs[treeClass]("«familyFiber»(«subtreeGerms»(U,t))")
				value := c.TermAs[subtreeFamily]("«subtreeGerms»(U,t)")
				nonempty := c.Have(
					"the value fiber contains the given tree",
					"∃r:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). r∈«familyFiber»(«subtreeGerms»(U,t))",
					Derive(func(d *Argument) {
						d.Take(t)
						d.Show(
							"the tree realizes its own value",
							BySets(valid))
					}))
				on := c.Have(
					"each tree in the fiber has the same germ at an active lift",
					"∀r:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). "+
						"    r∈«familyFiber»(«subtreeGerms»(U,t)) ⇒ "+
						"    (∀q:prod(I,Z). "+
						"        q∈godement_lifts(X,P,U) ⇒ «classLeafGerm»(«flatten»(r),q)=«subtreeGerms»(U,t,q))",
					Derive(func(d *Argument) {
						d.FixAs[germTree]("r")
						in := d.Assume()
						equal := d.Have(
							"members of the fiber have its family",
							"«subtreeGerms»(U,r)=«subtreeGerms»(U,t)",
							BySets(in))
						d.FixAs[pointLift]("q")
						active := d.Assume()
						at := d.Have(
							"the families agree at the specified lift",
							"«subtreeGerms»(U,r,q)=«subtreeGerms»(U,t,q)",
							equal.CongrArg(d.Term(
								"λw:(prod(I,Z)→set(prod(A,prod(Z,set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D)))))))). w(q)")),
							Basic())
						d.Show(
							"the source family reads the germ at an active lift",
							By(active, at))
					}))
				off := c.Have(
					"every inactive value is zero",
					"∀q:prod(I,Z). q∉godement_lifts(X,P,U) ⇒ «subtreeGerms»(U,t,q)=«lowerStalk»(q).zero",
					StripQuant(),
					StripImp(),
					Basic())
				c.Show(
					"taking unions at active coordinates reads the common family",
					By(
						nonempty,
						on,
						off,
						set_algebra.UnionsOfAgreeingFamilies.At(
							c.TermAs[Set[pointLift]](
								"godement_lifts(X,P,U)"), fiber, c.TermAs[Fun2[germTree, pointLift, subtreeGerm]](
								"λr:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). «classLeafGerm»(«flatten»(r))"),
							c.TermAs[subtreeFamily]("λq:prod(I,Z). «lowerStalk»(q).zero"), value)))
			}))
		values := b.TermAs[ModuleOps[B, subtreeFamily]]("«subtreeGermModule»(U)")
		trees := b.TermAs[Set[germTree]]("«nextTrees»(U)")
		value := b.TermAs[Fun[germTree, subtreeFamily]]("«subtreeGerms»(U)")
		read := b.TermAs[Fun[treeClass, subtreeFamily]]("«readSubtrees»(U)")
		combine := b.TermAs[treeCombination]("«nextCombination»")
		class := b.TermAs[Fun[germTree, treeClass]]("«nextClass»")
		moduleForm := b.Have(
			"the successor module uses the abstract class operations",
			"«nextModule»=«abstractModule»",
			Simp(Fwd(godement_trees.GodementModuleDef), Fwd(godement_trees.GodementClassDef)),
			Basic())
		abstractIso := b.Have(
			"the abstract class module is the module of subtree germ families",
			"module_isomorphism(R,«abstractModule»,«subtreeGermModule»(U),«readSubtrees»(U))",
			By(
				targetOn,
				image,
				combination,
				readFiber,
				module_homomorphism.CombinationClassModule.At(
					R,
					values,
					trees,
					value,
					combine,
					read)))
		isomorphic := b.Have(
			"the union of subtree germs reads an isomorphism of modules",
			"module_isomorphism(R,«nextModule»,«subtreeGermModule»(U),«readSubtrees»(U))",
			Simp(Fwd(moduleForm)),
			By(abstractIso))
		allValues := b.Have(
			"every representative has a value in the module of families",
			Statement{
				Binders: "∀t:(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))).",
				Hypotheses: []string{
					"t ∈ «nextTrees»(U)",
				},
				Conclusion: "«subtreeGerms»(U, t) ∈ «subtreeGermModule»(U).carrier",
			},
			Derive(func(c *Argument) {
				t := c.FixAs[germTree]("t")
				c.Show(
					"the image of the representatives is the carrier",
					By(c.Assume(), image, set_image.FunInImage.At(value, trees, t)))
			}))
		abstractFiber := b.Have(
			"the abstract classes are the fibers of the representative values",
			Statement{
				Binders: "∀t:(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))).",
				Hypotheses: []string{
					"t ∈ «nextTrees»(U)",
				},
				Conclusion: "«abstractClass»(t) = «familyFiber»(«subtreeGerms»(U, t))",
			},
			By(
				targetOn,
				allValues,
				combination,
				module_homomorphism.CombinationClassValueFiber.Inst(
					TypeBinder.BindB[B](),
					TypeBinder.BindD[subtreeFamily](),
					TypeBinder.BindE[germTree]()).At(
					R, values, trees, value, combine)))
		classFiber := b.Have(
			"successor classes are exactly the fibers of the representative values",
			Statement{
				Binders: "∀t:(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))).",
				Hypotheses: []string{
					"t ∈ «nextTrees»(U)",
				},
				Conclusion: "«nextClass»(t) = «familyFiber»(«subtreeGerms»(U, t))",
			},
			Derive(func(c *Argument) {
				t := c.FixAs[germTree]("t")
				in := c.Assume()
				classEq := c.Have(
					"the actual class uses the abstract class predicate",
					"«nextClass»(t)=«abstractClass»(t)",
					By(godement_trees.GodementClassDef.At(R, C, X, P, a, F, res, c.TermAs[Nat]("n+1"), U, t)))
				c.Show(
					"the abstract class is the required fiber",
					Simp(Fwd(classEq)),
					By(in, abstractFiber.At(t)))
			}))
		carriers := At(godement_trees.GodementClassCarrier, R, C, X, P, a, F, res, b.TermAs[Nat]("n+1"), U)
		classData := b.Have(
			"a representative supplies a carrier class, its fiber and its value",
			Statement{
				Binders: "∀t:(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))).",
				Hypotheses: []string{
					"t ∈ «nextTrees»(U)",
				},
				Conclusion: "«nextClass»(t) = «familyFiber»(«subtreeGerms»(U, t)) ∧ " +
					"«nextClass»(t) ∈ «nextModule».carrier ∧ " +
					"«readSubtrees»(U, «nextClass»(t)) = «subtreeGerms»(U, t)",
			},
			Derive(func(c *Argument) {
				t := c.FixAs[germTree]("t")
				in := c.Assume()
				fiber := c.Have(
					"the representative determines its class fiber",
					"«nextClass»(t)=«familyFiber»(«subtreeGerms»(U,t))",
					By(in, classFiber.At(t)))
				exists := c.Have(
					"the class has the chosen valid representative",
					"∃r:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). r∈«nextTrees»(U) ∧ «nextClass»(r)=«nextClass»(t)",
					Derive(func(d *Argument) {
						d.Take(t)
						d.Show(
							"the tree belongs to the representing set",
							By(in))
					}))
				inCarrier := c.Have(
					"the class lies in the carrier",
					"«nextClass»(t)∈«nextModule».carrier",
					By(exists, carriers.At(c.TermAs[treeClass]("«nextClass»(t)"))))
				c.Show(
					"read the three properties",
					SplitConjAll(Case(
						"the fiber",
						By(fiber)), Case(
						"the class is in the carrier",
						By(inCarrier)),
						Case(
							"the map reads the chosen family",
							Simp(Fwd(fiber)),
							By(in, readFiber.At(t)))))
			}))
		classComb := b.Have(
			"the representative combination is equivalent to addition and scalar multiplication of classes",
			Statement{
				Binders: "∀u v:B. ∀σ τ ρ:(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))).",
				Hypotheses: []string{
					"u ∈ R.carrier",
					"v ∈ R.carrier",
					"σ ∈ «nextTrees»(U)",
					"τ ∈ «nextTrees»(U)",
					"ρ ∈ «nextTrees»(U)",
				},
				Conclusion: "«nextCombination»(u, σ, v, τ, ρ) ⇔ " +
					"«nextClass»(ρ) = " +
					"«nextModule».add(«nextModule».smul(u, «nextClass»(σ)), «nextModule».smul(v, «nextClass»(τ)))",
			},
			Derive(func(c *Argument) {
				u, v := c.FixAs[B]("u"), c.FixAs[B]("v")
				sigma, tau, rho := c.FixAs[germTree]("σ"), c.FixAs[germTree]("τ"), c.FixAs[germTree]("ρ")
				in := c.Assume()
				reads := c.Have(
					"the class map reads each representative",
					Statement{
						Binders: "∀t:(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))).",
						Hypotheses: []string{
							"t ∈ «nextTrees»(U)",
						},
						Conclusion: "«nextClass»(t) ∈ «nextModule».carrier ∧ " +
							"«readSubtrees»(U, «nextClass»(t)) = «subtreeGerms»(U, t)",
					},
					By(classData))
				c.Show(
					"linearity and injectivity reflect the combination equation",
					By(
						isomorphic,
						reads,
						in,
						combination.At(u, v, sigma, tau, rho),
						module_homomorphism.CombinationThroughClasses.At(
							R,
							c.TermAs[ModuleOps[B, treeClass]]("«nextModule»"),
							values,
							trees,
							class,
							value,
							read,
							combine,
							u,
							v,
							sigma,
							tau,
							rho)))
			}))
		b.Show(
			"the successor class identification and its laws",
			By(isomorphic, classData, classComb))
	}),
})}

// godementSuccessorNaturality — the identification of the classes of degree n
// + 1 with families of germs of degree n commutes with restriction along an
// arrow.
var godementSuccessorNaturality = godementSuccessorNaturalityThm{family.Add(registry.ProofEntry{
	Name: "godementSuccessorNaturality",
	Key:  "prop_f292f94c01a4359c",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A,M). " +
			"∀J:(A→set(set(M))). " +
			"∀X:set(I). " +
			"∀P:(I→A→set(Z)). " +
			"∀a:(I→M→Z→Z). " +
			"∀F:(A→module_ops(B,D)). " +
			"∀res:(M→D→D). " +
			"∀n:num. " +
			"∀f:M.",
		Hypotheses: []string{
			"coverage(C,J)",
			"«sitePoints»",
			"module_site_presheaf(R,C,«lowerModule»,«lowerRes»)",
			"∀f:M. ∀t:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"    f∈C.morphisms ∧ t∈godement_trees(C,X,P,F,n,C.target(f)) ⇒ " +
				"    «lowerRes»(f,«lowerClass»(C.target(f),t))=«lowerClass»(C.source(f),godement_tree_pull(a,f,t))",
			"∀V:A. ∀u' v':B. ∀s' t' r':(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"    V∈C.objects ∧ " +
				"    u'∈R.carrier ∧ " +
				"    v'∈R.carrier ∧ " +
				"    s'∈godement_trees(C,X,P,F,n,V) ∧ " +
				"    t'∈godement_trees(C,X,P,F,n,V) ∧ " +
				"    r'∈godement_trees(C,X,P,F,n,V) ⇒ " +
				"    (godement_combination(C,X,P,a,F,res,n,V,u',s',v',t',r') ⇔ " +
				"        «lowerClass»(V,r')=«lowerModule»(V).add( " +
				"            «lowerModule»(V).smul(u',«lowerClass»(V,s')),«lowerModule»(V).smul(v',«lowerClass»( " +
				"                    V,t'))))",
			"f∈C.morphisms",
		},
		Conclusion: "(∀t:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
			"    t∈«nextTrees»(C.target(f)) ⇒ " +
			"    «nextRes»(f,«nextClassAt»(C.target(f),t))=«nextClassAt»(C.source(f),godement_tree_pull( " +
			"            a,f,t))) ∧ " +
			"(∀γ:set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D)))). " +
			"    γ∈«nextLevel»(C.target(f)).carrier ⇒ " +
			"    «nextRes»(f,γ)∈«nextLevel»(C.source(f)).carrier ∧ " +
			"    «readSubtrees»(C.source(f),«nextRes»(f,γ))=«subtreeRestriction»(f,«readSubtrees»( " +
			"            C.target(f),γ)))",
		Abbrev: Abbrev{
			{Name: "lowerModule", Text: "godement_module(R,C,X,P,a,F,res,n)"},
			{Name: "lowerClass", Text: "godement_class(R,C,X,P,a,F,res,n)"},
			{Name: "lowerRes", Text: "godement_restriction(R,C,X,P,a,F,res,n)"},
			{Name: "lowerStalk", Text: "λq:prod(I,Z). " +
				"    site_stalk(C,P(fst(q)),a(fst(q)),«lowerModule»,«lowerRes»)"},
			{Name: "classLeafGerm", Text: "λr:(prod(num,num→prod(I,Z))→prod(A,prod(Z,set( " +
				"                    (prod(num,num→prod(I,Z))→prod(A,prod(Z,D))))))). " +
				"λq:prod(I,Z). " +
				"    site_germ( " +
				"        C,P(fst(q)),a(fst(q)),λW:A. «lowerModule»(W).carrier,«lowerRes»,fst(r(«singlePath»(q))),fst(snd(r(«singlePath»(q)))),snd(snd(r(«singlePath»(q)))))"},
			{Name: "classLeafFamily", Text: "λV:A. " +
				"λr:(prod(num,num→prod(I,Z))→prod(A,prod(Z,set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D))))))). " +
				"λq:prod(I,Z). " +
				"    COND(q∈godement_lifts(X,P,V),«classLeafGerm»(r,q),«lowerStalk»(q).zero)"},
			{Name: "subtreeGerms", Text: "λV:A. λt:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"    «classLeafFamily»(V,«flatten»(t))"},
			{Name: "readSubtrees", Text: "λV:A. " +
				"λγ:set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D)))). " +
				"λq:prod(I,Z). " +
				"    COND( " +
				"        q∈godement_lifts(X,P,V),⋃{«classLeafGerm»(«flatten»(t),q):set(prod(A,prod(Z,set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D))))))) | t:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))) | t∈γ},«lowerStalk»( " +
				"            q).zero)"},
			{Name: "nextTrees", Text: "godement_trees(C,X,P,F,n+1)"},
			{Name: "familyFiberAt", Text: "λV:A. " +
				"λs:(prod(I,Z)→set(prod(A,prod(Z,set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D)))))))). " +
				"    {t:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))) | t∈«nextTrees»(V) ∧ «subtreeGerms»(V,t)=s}"},
			{Name: "nextClassAt", Text: "godement_class(R,C,X,P,a,F,res,n+1)"},
			{Name: "nextLevel", Text: "godement_module(R,C,X,P,a,F,res,n+1)"},
			{Name: "nextRes", Text: "godement_restriction(R,C,X,P,a,F,res,n+1)"},
			{Name: "subtreeRestriction", Text: "godement_sheaf_restriction(C,X,P,a,«lowerModule»,«lowerRes»)"},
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
		n *Expr[Nat],
		f *Expr[M],
		given Fact,
	) {
		h := b.Conjuncts(
			given,
			"the coverage",
			"each index is a point",
			"the lower module presheaf",
			"lower representative restriction",
			"lower class combination",
			"the morphism")
		cat := b.Have(
			"the coverage gives the category",
			"category(C)",
			By(h[0], site.CoverageCategory.At(C, J)))
		ends := b.Have(
			"the morphism has object endpoints",
			"C.source(f)∈C.objects ∧ C.target(f)∈C.objects",
			By(h[5], category.MorphismEnds.Read(cat).AsFact().At(f)))
		src, dst := b.TermAs[A]("C.source(f)"), b.TermAs[A]("C.target(f)")
		classes := At(GodementSuccessorIdentification, R, C, J, X, P, a, F, res, n)
		atSource := b.Have(
			"representative values and fibers over the source",
			Statement{
				Binders: "∀t:(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))).",
				Hypotheses: []string{
					"t ∈ «nextTrees»(C.source(f))",
				},
				Conclusion: "«nextClassAt»(C.source(f), t) = " +
					"«familyFiberAt»(C.source(f), «subtreeGerms»(C.source(f), t)) ∧ " +
					"«nextClassAt»(C.source(f), t) ∈ «nextLevel»(C.source(f)).carrier ∧ " +
					"«readSubtrees»(C.source(f), «nextClassAt»(C.source(f), t)) = «subtreeGerms»(C.source(f), t)",
			},
			By(h[0], h[1], h[2], h[3], h[4], ends, classes.At(src)))
		atTarget := b.Have(
			"representative values and fibers over the target",
			Statement{
				Binders: "∀t:(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))).",
				Hypotheses: []string{
					"t ∈ «nextTrees»(C.target(f))",
				},
				Conclusion: "«nextClassAt»(C.target(f), t) = " +
					"«familyFiberAt»(C.target(f), «subtreeGerms»(C.target(f), t)) ∧ " +
					"«nextClassAt»(C.target(f), t) ∈ «nextLevel»(C.target(f)).carrier ∧ " +
					"«readSubtrees»(C.target(f), «nextClassAt»(C.target(f), t)) = «subtreeGerms»(C.target(f), t)",
			},
			By(h[0], h[1], h[2], h[3], h[4], ends, classes.At(dst)))
		pull := b.Have(
			"a valid tree pulls back to a valid tree whose family is the restricted family",
			Statement{
				Binders: "∀t:(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))).",
				Hypotheses: []string{
					"t ∈ «nextTrees»(C.target(f))",
				},
				Conclusion: "godement_tree_pull(a, f, t) ∈ «nextTrees»(C.source(f)) ∧ " +
					"«subtreeGerms»(C.source(f), godement_tree_pull(a, f, t)) = " +
					"«subtreeRestriction»(f, «subtreeGerms»(C.target(f), t))",
			},
			Derive(func(c *Argument) {
				t := c.FixAs[germTree]("t")
				c.Show(
					"take the valid pulled tree and evaluate its subtree germs",
					By(
						h[0],
						h[1],
						h[5],
						c.Assume(),
						site.CoverageCategory.At(C, J),
						godement_trees.GodementPullTrees.At(C, J, X, P, a, F, c.TermAs[Nat]("n+1"), f, t),
						godementPullSubtreeGerms.At(R, C, J, X, P, a, F, res, n, f, t)))
			}))
		degree := b.TermAs[Nat]("n+1")
		exact := b.Have(
			"restriction of the representative's class is the class of the pulled tree",
			Statement{
				Binders: "∀t:(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))).",
				Hypotheses: []string{
					"t ∈ «nextTrees»(C.target(f))",
				},
				Conclusion: "«nextRes»(f, «nextClassAt»(C.target(f), t)) = " +
					"«nextClassAt»(C.source(f), godement_tree_pull(a, f, t))",
			},
			By(
				atSource,
				atTarget,
				pull,
				godementRestrictionFibers.Inst(
					TypeBinder.BindB[B](),
					TypeBinder.BindA[A](),
					TypeBinder.BindM[M](),
					TypeBinder.BindI[I](),
					TypeBinder.BindZ[Z](),
					TypeBinder.BindD[D](),
					TypeBinder.BindE[subtreeFamily]()).At(
					R,
					C,
					X,
					P,
					a,
					F,
					res,
					degree,
					f,
					b.TermAs[Fun2[A, germTree, subtreeFamily]]("«subtreeGerms»"),
					b.TermAs[Fun[subtreeFamily, subtreeFamily]]("«subtreeRestriction»(f)"))))
		b.Show(
			"the representative restriction and the identification commute with pullback",
			SplitConj(
				Case(
					"the representative restriction formula",
					By(exact)),
				Case(
					"the class of a pulled tree is a valid section with the expected germ family",
					Derive(func(c *Argument) {
						gamma := c.FixAs[treeClass]("γ")
						in := c.Assume()
						t, rep := c.ObtainAs[germTree](
							"choose a tree representing the input class",
							"∃t:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). "+
								"    t∈«nextTrees»(C.target(f)) ∧ «nextClassAt»(C.target(f),t)=γ",
							By(in, godement_trees.GodementClassCarrier.At(R, C, X, P, a, F, res, degree, dst, gamma)))
						pulled := c.TermAs[germTree]("godement_tree_pull(a,f,t)")
						validPulled := c.Have(
							"the representative pulls back to a valid tree",
							"godement_tree_pull(a,f,t)∈«nextTrees»(C.source(f))",
							By(rep, pull.At(t)))
						restr := c.Have(
							"the restriction is the class of the chosen pulled tree",
							"«nextRes»(f,γ)=«nextClassAt»(C.source(f),godement_tree_pull(a,f,t))",
							By(rep, exact.At(t)))
						readOld := c.Have(
							"the input class reads the germ family of the chosen tree",
							"«readSubtrees»(C.target(f),γ)=«subtreeGerms»(C.target(f),t)",
							By(rep, atTarget.At(t)))
						readNew := c.Have(
							"the pulled class lies in the carrier and reads the pulled tree's family",
							"«nextClassAt»(C.source(f),godement_tree_pull(a,f,t))∈«nextLevel»(C.source(f)).carrier ∧ "+
								"«readSubtrees»(C.source(f),«nextClassAt»(C.source(f),godement_tree_pull(a,f,t)))=«subtreeGerms»( "+
								"    C.source(f),godement_tree_pull(a,f,t))",
							By(validPulled, atSource.At(pulled)))
						c.Show(
							"the restriction is a section with the restricted subtree germ family",
							Simp(Fwd(restr), Fwd(readOld)),
							By(rep, readNew, pull.At(t)))
					})),
			))
	}),
})}

// GodementPullFlattenedLeaf — flattening a tree pulled back along an arrow
// reads, at the chain of a lift, the flattening of the tree at the pushed
// lift.
var GodementPullFlattenedLeaf = godementPullFlattenedLeafThm{family.Add(registry.ProofEntry{
	Name: "GodementPullFlattenedLeaf",
	Key:  "prop_7c284ec34061ab5e",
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
			"∀τ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
			"∀q:prod(I,Z).",
		Conclusion: "«flatten»(godement_tree_pull(a,f,τ),«singlePath»(q))=«flatten»(τ,«singlePath»( " +
			"        «pushLift»(f,q)))",
		Abbrev: Abbrev{},
	}, func(
		b *Argument,
		_ *Expr[RingOps[B]],
		_ *Expr[CategoryOps[A, M]],
		_ *Expr[Set[I]],
		_ *Expr[Fun3[I, A, Z, Bool]],
		a *Expr[Fun3[I, M, Z, Z]],
		_ *Arrow[A, ModuleOps[B, D]],
		_ *Arrow2[M, D, D],
		_ *Expr[Nat],
		f *Expr[M],
		τ *Expr[germTree],
		q *Expr[pointLift],
	) {
		root := b.Have(
			"the root is read at the pushed lift",
			"godement_tree_pull(a,f,τ,«singlePath»(q))=τ(«singlePath»(«pushLift»(f,q)))",
			By(godement_trees.GodementPullSingleton.At(a, f, τ, q)))
		tail := b.Have(
			"the subtree over the lift is the old subtree over its push-forward",
			"«subtree»(godement_tree_pull(a,f,τ),q)=«subtree»(τ,«pushLift»(f,q))",
			Funext(),
			Derive(func(c *Argument) {
				path := c.FixAs[liftPath]("c")
				c.Show(
					"read the pulled tree on each prefixed path",
					By(godement_trees.GodementPullPrepended.At(a, f, τ, q, path)))
			}))
		b.Show(
			"flattening reads the same pointed neighbourhood and the same subtree class",
			Simp(Fwd(pairs.Snd), Fwd(carrier.SingleEntry), Fwd(root), Fwd(tail)),
			Basic())
	}),
})}

// godementPullSubtreeGerms — the family of subtree germs of a tree pulled back
// along an arrow is the restriction of the tree's family of subtree germs.
var godementPullSubtreeGerms = godementPullSubtreeGermsThm{family.Add(registry.ProofEntry{
	Name: "godementPullSubtreeGerms",
	Key:  "prop_d6e89241e6ffeed2",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A,M). " +
			"∀J:(A→set(set(M))). " +
			"∀X:set(I). " +
			"∀P:(I→A→set(Z)). " +
			"∀a:(I→M→Z→Z). " +
			"∀F:(A→module_ops(B,D)). " +
			"∀res:(M→D→D). " +
			"∀n:num. " +
			"∀f:M. " +
			"∀t:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))).",
		Hypotheses: []string{
			"category(C)",
			"«sitePoints»",
			"f∈C.morphisms",
		},
		Conclusion: "«subtreeGerms»(C.source(f),godement_tree_pull(a,f,t))=«subtreeRestriction»( " +
			"    f,«subtreeGerms»(C.target(f),t))",
		Abbrev: Abbrev{
			{Name: "lowerModule", Text: "godement_module(R,C,X,P,a,F,res,n)"},
			{Name: "lowerRes", Text: "godement_restriction(R,C,X,P,a,F,res,n)"},
			{Name: "lowerStalk", Text: "λq:prod(I,Z). " +
				"    site_stalk(C,P(fst(q)),a(fst(q)),«lowerModule»,«lowerRes»)"},
			{Name: "classLeafGerm", Text: "λr:(prod(num,num→prod(I,Z))→prod(A,prod(Z,set( " +
				"                    (prod(num,num→prod(I,Z))→prod(A,prod(Z,D))))))). " +
				"λq:prod(I,Z). " +
				"    site_germ( " +
				"        C,P(fst(q)),a(fst(q)),λW:A. «lowerModule»(W).carrier,«lowerRes»,fst(r(«singlePath»(q))),fst(snd(r(«singlePath»(q)))),snd(snd(r(«singlePath»(q)))))"},
			{Name: "classLeafFamily", Text: "λV:A. " +
				"λr:(prod(num,num→prod(I,Z))→prod(A,prod(Z,set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D))))))). " +
				"λq:prod(I,Z). " +
				"    COND(q∈godement_lifts(X,P,V),«classLeafGerm»(r,q),«lowerStalk»(q).zero)"},
			{Name: "subtreeGerms", Text: "λV:A. λt:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"    «classLeafFamily»(V,«flatten»(t))"},
			{Name: "subtreeRestriction", Text: "godement_sheaf_restriction(C,X,P,a,«lowerModule»,«lowerRes»)"},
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
		n *Expr[Nat],
		f *Expr[M],
		t *Expr[germTree],
		given Fact,
	) {
		h := b.Conjuncts(
			given,
			"the category",
			"each index is a point",
			"the morphism")
		cat := h[0]
		points := h[1]
		lifts := b.Have(
			"the lifts form a covariant functor of sets",
			"site_copresheaf(C,godement_lifts(X,P),«pushLift»)",
			By(cat, points, godement_trees.GodementLiftsCopresheaf.At(C, J, X, P, a)))
		carries := b.Have(
			"an active lift is pushed to a lift of the target",
			Statement{
				Binders: "∀f:M. ∀q:prod(I, Z).",
				Hypotheses: []string{
					"f ∈ C.morphisms",
					"q ∈ godement_lifts(X, P, C.source(f))",
				},
				Conclusion: "«pushLift»(f, q) ∈ godement_lifts(X, P, C.target(f))",
			},
			By(
				lifts,
				site_points.SiteCopresheafDef.At(
					C,
					b.TermAs[Fun[A, Set[pointLift]]]("godement_lifts(X,P)"),
					b.TermAs[Fun2[M, pointLift, pointLift]]("«pushLift»"))))
		b.Do(Funext())
		q := b.FixAs[pointLift]("q")
		b.Cases(b.Term("q∈godement_lifts(X,P,C.source(f))"))
		b.When(
			"read the active germ at the pushed lift",
			func(c *Argument, active Fact) {
				pushed := c.Have(
					"the pushed lift is active over the target",
					"«pushLift»(f,q)∈godement_lifts(X,P,C.target(f))",
					By(h[2], active, carries.At(f, q)))
				read := c.Have(
					"the flattened representatives agree under pushing the lift",
					"«flatten»(godement_tree_pull(a,f,t),«singlePath»(q))=«flatten»(t,«singlePath»(«pushLift»(f,q)))",
					By(GodementPullFlattenedLeaf.At(R, C, X, P, a, F, res, n, f, t, q)))
				c.Show(
					"pushing the lift keeps the point and reads the same subtree germ",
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
			"the inactive coordinate is zero",
			func(c *Argument, inactive Fact) {
				c.Show(
					"both families use the same prescribed zero off the lifts",
					Simp(
						Fwd(godement_germ_families.GodementSheafRestrictionDef),
						Fwd(pointed_presheaf.CopresheafPullbackDef),
						Fwd(inactive)),
					Basic())
			})
	}),
})}
