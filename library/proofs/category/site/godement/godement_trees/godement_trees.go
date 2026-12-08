// Trees of germ representatives: the trees of degree 0 are choices at the
// chains of the lifts, a tree of degree n + 1 is a tree of degree n below
// each lift, a tree pulls back along an arrow, a tree lies in its own class,
// the cofaces of a tree are trees, two trees agreeing on the chains a tree
// reads are trees and combine alike together, and the refinement data of a
// combination are chosen as one function.

package godement_trees

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/cartesian/carrier"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/category/category"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/category/site/site_points"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_monus"
	"github.com/euc-ai/xugo/library/registry"
)

// GodementDegreeZeroTrees — a tree of degree 0 over U is a choice, at the
// chain of every lift q to U, of a neighbourhood of the point of q, a lift of
// that point to it and a section over it: the paths of length one are the
// chains of the lifts to U (GodementSinglePath).
var GodementDegreeZeroTrees = godementDegreeZeroTreesThm{family.Add(registry.ProofEntry{
	Name: "GodementDegreeZeroTrees",
	Key:  "prop_fd1cfe06a1f976d",
	Build: family.Theorem(Statement{
		Binders: "∀C:category_ops(A, M). " +
			"∀X:set(I). " +
			"∀P:(I → A → set(Z)). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀U:A. " +
			"∀τ:(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))).",
		Conclusion: "τ ∈ godement_trees(C, X, P, F, 0, U) ⇔ " +
			"∀q:prod(I, Z). " +
			"    q ∈ godement_lifts(X, P, U) ⇒ " +
			"    fst(τ(«singlePath»(q))) ∈ C.objects ∧ " +
			"    fst(snd(τ(«singlePath»(q)))) ∈ P(fst(q), fst(τ(«singlePath»(q)))) ∧ " +
			"    snd(snd(τ(«singlePath»(q)))) ∈ F(fst(τ(«singlePath»(q)))).carrier",
	}, func(a *Argument, C *Expr[CategoryOps[A, M]], X *Expr[Set[I]], P *Expr[Fun3[I, A, Z, Bool]],
		F *Arrow[A, ModuleOps[B, D]], U *Expr[A], τ *Arrow[liftPath, germRepresentative]) {
		one := a.TermAs[Nat]("1")
		choices := a.TermAs[Fun[liftPath, A]]("λe:prod(num, num → prod(I, Z)). fst(τ(e))")
		trees := GodementTreeMembership.At(C, X, P, F, a.TermAs[Nat]("0"), U, τ)
		a.Iff()
		a.Forward(
			"a tree of degree 0 gives each lift a neighbourhood, a lift to it and a section",
			func(b *Argument, tree Fact) {
				atPaths := b.Have(
					"the tree's conditions at the paths of length at most one",
					Statement{
						Binders: "∀c:prod(num, num → prod(I, Z)). ∀L:num.",
						Hypotheses: []string{
							"0 < L",
							"L ≤ 0 + 1",
							"c ∈ godement_paths(X, P, U, λe:prod(num, num → prod(I, Z)). fst(τ(e)), L)",
						},
						Conclusion: "fst(τ(c)) ∈ C.objects ∧ " +
							"fst(snd(τ(c))) ∈ P(fst(snd(c, L - 1)), fst(τ(c))) ∧ " +
							"(L = 0 + 1 ⇒ snd(snd(τ(c))) ∈ F(fst(τ(c))).carrier)",
					},
					By(Normalized, tree, trees))
				b.FixAs[pointLift]("q")
				lift := b.Assume()
				single := b.TermAs[liftPath]("«singlePath»(q)")
				path := b.Have(
					"the chain of q is a path of length one",
					"«singlePath»(q) ∈ godement_paths(X, P, U, λe:prod(num, num → prod(I, Z)). fst(τ(e)), 1)",
					By(lift, GodementSinglePath.At(X, P, U, choices, single)))
				lengths := b.Have(
					"one is the full length of degree 0",
					"0 < 1 ∧ 1 ≤ 0 + 1 ∧ 1 = 0 + 1 ∧ 1 - 1 = 0",
					ByArith(Normalized))
				b.Show(
					"so the conditions hold at the chain of q",
					By(
						atPaths.At(single, one),
						path,
						lengths,
						pairs.Snd.At(one, b.TermAs[Fun[Nat, pointLift]]("tuple_single(q)")),
						carrier.SingleEntry.At(b.TermAs[pointLift]("q"))))
			})
		a.Backward(
			"a choice at the chains of the lifts is a tree of degree 0",
			func(b *Argument, leaves Fact) {
				atPaths := b.Have(
					"the conditions hold at the paths of length at most one",
					Statement{
						Binders: "∀c:prod(num, num → prod(I, Z)). ∀L:num.",
						Hypotheses: []string{
							"0 < L",
							"L ≤ 0 + 1",
							"c ∈ godement_paths(X, P, U, λe:prod(num, num → prod(I, Z)). fst(τ(e)), L)",
						},
						Conclusion: "fst(τ(c)) ∈ C.objects ∧ " +
							"fst(snd(τ(c))) ∈ P(fst(snd(c, L - 1)), fst(τ(c))) ∧ " +
							"(L = 0 + 1 ⇒ snd(snd(τ(c))) ∈ F(fst(τ(c))).carrier)",
					},
					Derive(func(d *Argument) {
						c := d.FixAs[liftPath]("c")
						d.FixAs[Nat]("L")
						given := d.Assume()
						length := d.Have(
							"the length is one",
							"L = 1 ∧ L = 0 + 1 ∧ L - 1 = 0",
							ByArith(Normalized, given))
						q, single := d.ObtainAs[pointLift](
							"the path is the chain of a lift q to U",
							"∃q:prod(I, Z). q ∈ godement_lifts(X, P, U) ∧ c = «singlePath»(q)",
							By(given, length, GodementSinglePath.At(X, P, U, choices, c)))
						d.Show(
							"so the conditions are those at the chain of q",
							By(
								Normalized,
								leaves.At(q),
								single,
								length,
								pairs.Snd.At(one, d.TermAs[Fun[Nat, pointLift]]("tuple_single(q)")),
								carrier.SingleEntry.At(q)))
					}))
				b.Show(
					"so τ is a tree of degree 0",
					By(atPaths, trees))
			})
	}),
})}

// GodementSuccessorTrees — a tree of degree n + 1 gives every lift a
// neighbourhood, a lift to it and, below the lift, a tree of degree n over the
// neighbourhood.
var GodementSuccessorTrees = godementSuccessorTreesThm{family.Add(registry.ProofEntry{
	Name: "GodementSuccessorTrees",
	Key:  "prop_e1e51cbba2d13e8c",
	Reading: "A tree at the successor degree chooses a pointed neighbourhood of " +
		"each first lift and a tree of the previous degree over that neighbourhood.",
	Build: family.Theorem(Statement{
		Binders: "∀C:category_ops(A,M). " +
			"∀X:set(I). " +
			"∀P:(I→A→set(Z)). " +
			"∀F:(A→module_ops(B,D)). " +
			"∀n:num. " +
			"∀U:A. " +
			"∀τ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))).",
		Conclusion: "τ∈godement_trees(C,X,P,F,n+1,U) ⇔ " +
			"∀q:prod(I,Z). " +
			"    q∈godement_lifts(X,P,U) ⇒ " +
			"    «objectAt»(q)∈C.objects ∧ " +
			"    fst(snd(τ(«singlePath»(q))))∈P(fst(q),«objectAt»(q)) ∧ " +
			"    «subtree»(τ,q)∈godement_trees(C,X,P,F,n,«objectAt»(q))",
		Abbrev: Abbrev{
			{Name: "objectAt", Text: "λp:prod(I,Z). fst(τ(«singlePath»(p)))"},
			{Name: "objects", Text: "λe:prod(num,num→prod(I,Z)). fst(τ(e))"},
			{Name: "subObjects", Text: "λp:prod(I,Z). λe:prod(num,num→prod(I,Z)). fst(«subtree»(τ,p,e))"},
		},
	}, func(b *Argument, C *Expr[CategoryOps[A, M]], X *Expr[Set[I]], P *Expr[Fun3[I, A, Z, Bool]],
		F *Arrow[A, ModuleOps[B, D]], n *Expr[Nat], U *Expr[A], τ *Expr[germTree],
	) {
		next := b.TermAs[Nat]("n+1")
		objects := b.TermAs[Fun[liftPath, A]]("«objects»")
		wholeMembership := GodementTreeMembership.At(C, X, P, F, next, U, τ)
		one := b.TermAs[Nat]("1")
		unit := b.Have(
			"the initial path is within the successor tree and is not full length",
			"0<1 ∧ 1≤n+1+1 ∧ 1≠n+1+1 ∧ 1-1=0",
			ByArith())
		pairSnd := pairs.Snd.Inst(TypeBinder.BindA[Nat](), TypeBinder.BindB[Fun[Nat, pointLift]]())
		last := b.Have(
			"the final entry of a positive tail agrees with the final entry after prepending",
			"∀q:prod(I,Z). ∀c:prod(num,num→prod(I,Z)). ∀L:num. 0<L ⇒ snd(«prependLift»(q,c),L+1-1)=snd(c,L-1)",
			Derive(func(c *Argument) {
				c.FixAs[pointLift]("q")
				c.FixAs[liftPath]("c")
				c.FixAs[Nat]("L")
				positive := c.Assume()
				index := c.Have(
					"subtracting the added entry recovers the original position",
					"L+1-1=L ∧ L≠0",
					ByArith(positive))
				c.Show(
					"at a positive position the prepended path reads its tail",
					Simp(Fwd(pairSnd), Fwd(carrier.PrependEntries), Fwd(nat_monus.AddSubCancel)),
					By(index))
			}))
		b.Iff()
		b.Forward(
			"read the first neighbourhood and the tree over it",
			func(c *Argument, tree Fact) {
				read := c.Have(
					"the tree choices satisfy the full path laws",
					Statement{
						Binders: "∀c:prod(num, num → prod(I, Z)). ∀L:num.",
						Hypotheses: []string{
							"0 < L",
							"L ≤ n + 1 + 1",
							"c ∈ godement_paths(X, P, U, «objects», L)",
						},
						Conclusion: "fst(τ(c)) ∈ C.objects ∧ " +
							"fst(snd(τ(c))) ∈ P(fst(snd(c, L - 1)), fst(τ(c))) ∧ " +
							"(L = n + 1 + 1 ⇒ snd(snd(τ(c))) ∈ F(fst(τ(c))).carrier)",
					},
					By(tree, wholeMembership))
				q := c.FixAs[pointLift]("q")
				active := c.Assume()
				single := c.TermAs[liftPath]("«singlePath»(q)")
				singlePath := c.Have(
					"the first lift gives an initial path",
					"«singlePath»(q)∈godement_paths(X,P,U,«objects»,1)",
					By(active, GodementSinglePath.At(X, P, U, objects, single)))
				c.Show(
					"the initial choice is valid and the tail is a tree",
					SplitConjAll(
						Case(
							"the first neighbourhood is an object",
							By(unit, singlePath, read.At(single, one))),
						Case(
							"the first neighbourhood has a lift of the correct point",
							By(unit, singlePath, read.At(single, one), pairSnd, carrier.SingleEntry.At(q))),
						Case(
							"the shifted choices are a tree over the first neighbourhood",
							Derive(func(d *Argument) {
								object := d.TermAs[A]("«objectAt»(q)")
								subtree := d.TermAs[germTree]("«subtree»(τ,q)")
								tail := d.Have(
									"the shifted tree satisfies the path laws on its own paths",
									Statement{
										Binders: "∀d:prod(num, num → prod(I, Z)). ∀L:num.",
										Hypotheses: []string{
											"0 < L",
											"L ≤ n + 1",
											"d ∈ godement_paths(X, P, «objectAt»(q), «subObjects»(q), L)",
										},
										Conclusion: "fst(«subtree»(τ, q, d)) ∈ C.objects ∧ " +
											"fst(snd(«subtree»(τ, q, d))) ∈ P(fst(snd(d, L - 1)), fst(«subtree»(τ, q, d))) ∧ " +
											"(L = n + 1 ⇒ snd(snd(«subtree»(τ, q, d))) ∈ F(fst(«subtree»(τ, q, d))).carrier)",
									},
									Derive(func(e *Argument) {
										c := e.FixAs[liftPath]("d")
										L := e.FixAs[Nat]("L")
										bounds := e.Assume()
										whole := e.TermAs[liftPath]("«prependLift»(q,d)")
										length := e.TermAs[Nat]("L+1")
										onWhole := e.Have(
											"prepending the active lift gives a path of the full tree",
											"«prependLift»(q,d)∈godement_paths(X,P,U,«objects»,L+1)",
											By(active, bounds, GodementPrependPaths.At(X, P, U, objects, q, c, L)))
										rangeWhole := e.Have(
											"the shifted path lies in range, and full length is preserved",
											"0<L+1 ∧ L+1≤n+1+1 ∧ (L=n+1 ⇒ L+1=n+1+1)",
											ByArith(bounds))
										e.Show(
											"read the neighbourhood and its section at the corresponding full path",
											By(bounds, onWhole, rangeWhole, read.At(whole, length), last.At(q, c, L)))
									}))
								d.Show(
									"the restricted choices satisfy the definition of a tree",
									By(tail, GodementTreeMembership.At(C, X, P, F, n, object, subtree)))
							})),
					))
			})
		b.Backward(
			"the initial choices and the shifted trees determine a tree",
			func(c *Argument, firstAndTail Fact) {
				read := c.Have(
					"the choices satisfy the tree conditions",
					Statement{
						Binders: "∀c:prod(num, num → prod(I, Z)). ∀L:num.",
						Hypotheses: []string{
							"0 < L",
							"L ≤ n + 1 + 1",
							"c ∈ godement_paths(X, P, U, «objects», L)",
						},
						Conclusion: "fst(τ(c)) ∈ C.objects ∧ " +
							"fst(snd(τ(c))) ∈ P(fst(snd(c, L - 1)), fst(τ(c))) ∧ " +
							"(L = n + 1 + 1 ⇒ snd(snd(τ(c))) ∈ F(fst(τ(c))).carrier)",
					},
					Derive(func(d *Argument) {
						full := d.FixAs[liftPath]("c")
						L := d.FixAs[Nat]("L")
						path := d.Assume()
						d.Cases(d.Term("L=1"))
						d.When(
							"check the chosen neighbourhood at the first lift",
							func(e *Argument, lengthOne Fact) {
								q, root := e.ObtainAs[pointLift](
									"write the length-one path as a single lift",
									"∃q:prod(I,Z). q∈godement_lifts(X,P,U) ∧ c=«singlePath»(q)",
									By(path, lengthOne, GodementSinglePath.At(X, P, U, objects, full)))
								e.Show(
									"the initial neighbourhood fits the first lift and is above the leaves",
									By(Normalized, unit, lengthOne, root, firstAndTail.At(q), pairSnd, carrier.SingleEntry.At(q)))
							})
						d.Otherwise(
							"read each longer path in the shifted tree",
							func(e *Argument, lengthOther Fact) {
								q := e.TermAs[pointLift]("snd(c,0)")
								tail := e.TermAs[liftPath]("«pathTail»(c)")
								lenTail := e.TermAs[Nat]("L-1")
								bounds := e.Have(
									"the tail is positive, in range, and preserves full length",
									"0<L-1 ∧ L-1≤n+1 ∧ L-1+1=L ∧ (L=n+1+1 ⇒ L-1=n+1)",
									ByArith(path, lengthOther))
								positive := e.Have(
									"the full path has positive tuple length",
									"0<fst(c)",
									By(path, GodementPathMembership.At(X, P, U, objects, L, full)))
								rebuild := e.Have(
									"the chain comes from prepending its first lift to its tail",
									"«prependLift»(snd(c,0),«pathTail»(c))=c",
									By(positive, GodementRebuildPath.At(full)))
								rootedTail := e.Have(
									"the original path yields a lift and an admissible tail",
									"snd(c,0)∈godement_lifts(X,P,U) ∧ "+
										"«pathTail»(c)∈godement_paths(X,P,«objectAt»(snd(c,0)),«subObjects»(snd(c,0)),L-1)",
									By(Normalized, path, bounds, rebuild, GodementPrependPaths.At(X, P, U, objects, q, tail, lenTail)))
								subtree := e.TermAs[germTree]("«subtree»(τ,snd(c,0))")
								object := e.TermAs[A]("«objectAt»(snd(c,0))")
								subTreeMember := e.Have(
									"the shifted tree belongs to the previous degree",
									"«subtree»(τ,snd(c,0))∈godement_trees(C,X,P,F,n,«objectAt»(snd(c,0)))",
									By(rootedTail, firstAndTail.At(q)))
								tailRead := e.Have(
									"read the path laws of the shifted tree",
									Statement{
										Binders: "∀d:prod(num, num → prod(I, Z)). ∀l:num.",
										Hypotheses: []string{
											"0 < l",
											"l ≤ n + 1",
											"d ∈ godement_paths(X, P, «objectAt»(snd(c, 0)), «subObjects»(snd(c, 0)), l)",
										},
										Conclusion: "fst(«subtree»(τ,snd(c, 0), d)) ∈ C.objects ∧ " +
											"fst(snd(«subtree»(τ,snd(c, 0), d))) ∈ P(fst(snd(d, l - 1)), fst(«subtree»(τ,snd(c, 0), d))) ∧ " +
											"(l = n + 1 ⇒ snd(snd(«subtree»(τ,snd(c, 0), d))) ∈ F(fst(«subtree»(τ,snd(c, 0), d))).carrier)",
									},
									By(subTreeMember, GodementTreeMembership.At(C, X, P, F, n, object, subtree)))
								e.Show(
									"the shifted choices give the required neighbourhood and section",
									By(Normalized, bounds, rebuild, rootedTail, tailRead.At(tail, lenTail), last.At(q, tail, lenTail)))
							})
					}))
				c.Show(
					"all paths through the choices satisfy the definition",
					By(read, wholeMembership))
			})
	}),
})}

// GodementPullSingleton — a tree pulled back along f reads, at the chain of
// one lift q, the original tree at the chain of the pushed lift.
var GodementPullSingleton = godementPullSingletonThm{family.Add(registry.ProofEntry{
	Name: "GodementPullSingleton",
	Key:  "prop_af0f443016a279c4",
	Build: family.Theorem(Statement{
		Binders: "∀a:(I → M → Z → Z). " +
			"∀f:M. " +
			"∀τ:(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). " +
			"∀q:prod(I, Z).",
		Conclusion: "godement_tree_pull(a, f, τ, «singlePath»(q)) = τ(«singlePath»(«pushLift»(f, q)))",
	},
		func(
			arg *Argument,
			a *Expr[Fun3[I, M, Z, Z]],
			f *Expr[M],
			τ *Arrow[liftPath, germRepresentative],
			q *Expr[pointLift],
		) {
			arg.Show(
				"the pull pushes the first entry, which is the only one",
				Unfold(GodementTreePullDef),
				Simp(Fwd(pairs.Fst), Fwd(pairs.Snd)),
				Congr(),
				Funext(),
				Derive(func(b *Argument) {
					b.FixAs[Nat]("m")
					positive := b.Have(
						"the chain is not empty",
						"0 < 1",
						ByArith())
					b.Show(
						"both entries are the pushed lift at zero and junk elsewhere",
						Simp(Fwd(carrier.TupleSingleDef)),
						By(positive))
				}))
		}),
})}

// GodementPullPrepended — a tree pulled back along f reads, at a chain with q
// in front, the original tree at the chain with the pushed lift in front.
var GodementPullPrepended = godementPullPrependedThm{family.Add(registry.ProofEntry{
	Name: "GodementPullPrepended",
	Key:  "prop_120897fab2d86e43",
	Build: family.Theorem(Statement{
		Binders: "∀a:(I → M → Z → Z). " +
			"∀f:M. " +
			"∀τ:(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). " +
			"∀q:prod(I, Z). " +
			"∀c:prod(num, num → prod(I, Z)).",
		Conclusion: "godement_tree_pull(a, f, τ, «prependLift»(q, c)) = " +
			"τ(«prependLift»(«pushLift»(f, q), c))",
	},
		func(arg *Argument, a *Expr[Fun3[I, M, Z, Z]], f *Expr[M], τ *Arrow[liftPath, germRepresentative],
			q *Expr[pointLift], c *Expr[liftPath]) {
			arg.Show(
				"the pull pushes the first entry q and keeps the entries of c after it",
				Unfold(GodementTreePullDef),
				Simp(Fwd(pairs.Fst), Fwd(pairs.Snd)),
				Congr(),
				Funext(),
				Derive(func(b *Argument) {
					b.FixAs[Nat]("m")
					positive := b.Have(
						"the chain is not empty",
						"0 < fst(c) + 1",
						ByArith())
					b.Show(
						"both entries are the pushed lift at zero and those of c after it",
						Simp(Fwd(carrier.PrependEntries)),
						By(positive))
				}))
		}),
})}

// GodementPullTrees — a tree over the target of an arrow, read at the pushed
// lifts, is a tree over its source.
var GodementPullTrees = godementPullTreesThm{family.Add(registry.ProofEntry{
	Name: "GodementPullTrees",
	Key:  "prop_d1973e4995eab412",
	Reading: "Reading a tree on the pushed first lift preserves the " +
		"validity of the root neighbourhood and of the whole subtree over it.",
	Build: family.Theorem(Statement{
		Binders: "∀C:category_ops(A,M). " +
			"∀J:(A→set(set(M))). " +
			"∀X:set(I). " +
			"∀P:(I→A→set(Z)). " +
			"∀a:(I→M→Z→Z). " +
			"∀F:(A→module_ops(B,D)). " +
			"∀n:num. " +
			"∀f:M. " +
			"∀τ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))).",
		Hypotheses: []string{
			"category(C)", "«sitePoints»", "f∈C.morphisms",
			"τ∈godement_trees(C,X,P,F,n,C.target(f))",
		},
		Conclusion: "godement_tree_pull(a,f,τ)∈godement_trees(C,X,P,F,n,C.source(f))",
		Abbrev: Abbrev{
			{Name: "rootRepresentative", Text: "λt:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"λq:prod(I,Z). " +
				"    t(«singlePath»(q))"},
			{Name: "subTreeAt", Text: "λt:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"λq:prod(I,Z). " +
				"λc:prod(num,num→prod(I,Z)). " +
				"    t(«prependLift»(q,c))"},
			{Name: "rootValid", Text: "λq:prod(I,Z). λr:prod(A,prod(Z,D)). " +
				"    fst(r)∈C.objects ∧ fst(snd(r))∈P(fst(q),fst(r))"},
		},
	}, func(b *Argument, C *Expr[CategoryOps[A, M]], J *Arrow2[A, Set[M], Bool], X *Expr[Set[I]],
		P *Expr[Fun3[I, A, Z, Bool]], a *Expr[Fun3[I, M, Z, Z]], F *Arrow[A, ModuleOps[B, D]],
		_ *Expr[Nat], f *Expr[M], τ *Expr[germTree], given Fact,
	) {
		h := b.Conjuncts(
			given,
			"the category",
			"each member of the family is a point",
			"the morphism",
			"the tree over the target")
		target, source := b.TermAs[A]("C.target(f)"), b.TermAs[A]("C.source(f)")
		pulled := b.TermAs[germTree]("godement_tree_pull(a,f,τ)")
		category := h[0]
		points := h[1]
		lifts := b.Have(
			"the indexed lifts are a copresheaf",
			"site_copresheaf(C,godement_lifts(X,P),«pushLift»)",
			By(category, points, GodementLiftsCopresheaf.At(C, J, X, P, a)))
		carries := b.Have(
			"the morphism pushes each source lift to the target",
			Statement{
				Binders: "∀q:prod(I, Z).",
				Hypotheses: []string{
					"q ∈ godement_lifts(X, P, C.source(f))",
				},
				Conclusion: "«pushLift»(f, q) ∈ godement_lifts(X, P, C.target(f))",
			},
			Derive(func(c *Argument) {
				all := c.Have(
					"read the push-forward of the lift copresheaf",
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
						site_points.SiteCopresheafDef.At(C, c.TermAs[Fun[A, Set[pointLift]]]("godement_lifts(X,P)"),
							c.TermAs[Fun2[M, pointLift, pointLift]]("«pushLift»"))))
				q := c.FixAs[pointLift]("q")
				c.Show(
					"use the push-forward of the given morphism",
					By(h[2], c.Assume(), all.At(f, q)))
			}))
		sameIndex := b.Have(
			"the pushed lift retains its point index",
			"∀q:prod(I,Z). fst(«pushLift»(f,q))=fst(q)",
			Simp(Fwd(pairs.Fst)),
			Basic())
		b.Cases(b.Term("n=0"))
		b.When(
			"in degree zero it suffices to check the lifted leaves",
			func(c *Argument, degree Fact) {
				original := c.Have(
					"the original leaves give valid germ representatives",
					Statement{
						Binders: "∀q:prod(I, Z).",
						Hypotheses: []string{
							"q ∈ godement_lifts(X, P, C.target(f))",
						},
						Conclusion: "«rootValid»(q, «rootRepresentative»(τ, q)) ∧ " +
							"snd(snd(«rootRepresentative»(τ, q))) ∈ F(fst(«rootRepresentative»(τ, q))).carrier",
					},
					By(degree, h[3], GodementDegreeZeroTrees.At(C, X, P, F, target, τ)))
				new := c.Have(
					"each pulled leaf is a valid germ representative",
					Statement{
						Binders: "∀q:prod(I, Z).",
						Hypotheses: []string{
							"q ∈ godement_lifts(X, P, C.source(f))",
						},
						Conclusion: "«rootValid»(q, «rootRepresentative»(godement_tree_pull(a, f, τ), q)) ∧ " +
							"snd(snd(«rootRepresentative»(godement_tree_pull(a, f, τ), q))) ∈ " +
							"F(fst(«rootRepresentative»(godement_tree_pull(a, f, τ), q))).carrier",
					},
					Derive(func(d *Argument) {
						q := d.FixAs[pointLift]("q")
						push := d.TermAs[pointLift]("«pushLift»(f,q)")
						d.Show(
							"the pulled leaf reads the representative at the pushed lift",
							By(
								d.Assume(),
								carries.At(q),
								sameIndex.At(q),
								original.At(push),
								GodementPullSingleton.At(a, f, τ, q)))
					}))
				c.Show(
					"the pulled leaves form the desired degree-zero tree",
					By(degree, new, GodementDegreeZeroTrees.At(C, X, P, F, source, pulled)))
			})
		b.Otherwise(
			"at a successor degree the pulled subtree is the original at the pushed lift",
			func(c *Argument, nonzero Fact) {
				m := c.TermAs[Nat]("n-1")
				degree := c.Have(
					"the degree is the successor of its predecessor",
					"n-1+1=n",
					ByArith(nonzero))
				original := c.Have(
					"the original tree has valid root representatives and subtrees",
					Statement{
						Binders: "∀q:prod(I, Z).",
						Hypotheses: []string{
							"q ∈ godement_lifts(X, P, C.target(f))",
						},
						Conclusion: "«rootValid»(q, «rootRepresentative»(τ, q)) ∧ " +
							"«subTreeAt»(τ, q) ∈ godement_trees(C, X, P, F, n - 1, fst(«rootRepresentative»(τ, q)))",
					},
					By(degree, h[3], GodementSuccessorTrees.At(C, X, P, F, m, target, τ)))
				new := c.Have(
					"the pulled root representatives and subtrees satisfy the successor conditions",
					Statement{
						Binders: "∀q:prod(I, Z).",
						Hypotheses: []string{
							"q ∈ godement_lifts(X, P, C.source(f))",
						},
						Conclusion: "«rootValid»(q, «rootRepresentative»(godement_tree_pull(a, f, τ), q)) ∧ " +
							"«subTreeAt»(godement_tree_pull(a, f, τ), q) ∈ " +
							"godement_trees(C, X, P, F, n - 1, fst(«rootRepresentative»(godement_tree_pull(a, f, τ), q)))",
					},
					Derive(func(d *Argument) {
						q := d.FixAs[pointLift]("q")
						active := d.Assume()
						push := d.TermAs[pointLift]("«pushLift»(f,q)")
						sameSubtree := d.Have(
							"the subtree at q is the original subtree at the pushed lift",
							"«subTreeAt»(godement_tree_pull(a,f,τ),q)=«subTreeAt»(τ,«pushLift»(f,q))",
							Funext(),
							Derive(func(e *Argument) {
								path := e.FixAs[liftPath]("c")
								e.Show(
									"restriction changes the first entry and leaves the tail",
									By(GodementPullPrepended.At(a, f, τ, q, path)))
							}))
						d.Show(
							"the same subtree lies over the same root object",
							By(
								active,
								carries.At(q),
								sameIndex.At(q),
								original.At(push),
								GodementPullSingleton.At(a, f, τ, q),
								sameSubtree))
					}))
				c.Show(
					"these are the defining conditions for a successor tree",
					By(degree, new, GodementSuccessorTrees.At(C, X, P, F, m, source, pulled)))
			})
	}),
})}

// GodementTreeOwnClass realizes the unit combination of a tree with itself along identity morphisms.
var GodementTreeOwnClass = godementTreeOwnClassThm{family.Add(registry.ProofEntry{
	Name: "GodementTreeOwnClass",
	Key:  "prop_e466a6788628c027",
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
			"∀τ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))).",
		Hypotheses: []string{
			"«sitePoints»",
			"module_site_presheaf(R,C,F,res)",
			"τ∈godement_trees(C,X,P,F,n,U)",
		},
		Conclusion: "τ∈godement_class(R,C,X,P,a,F,res,n,U,τ)",
		Abbrev: Abbrev{
			{Name: "treeObjects", Text: "λc:prod(num,num→prod(I,Z)). fst(τ(c))"},
			{Name: "treeLifts", Text: "λc:prod(num,num→prod(I,Z)). fst(snd(τ(c)))"},
			{Name: "treeIdentities", Text: "λc:prod(num,num→prod(I,Z)). C.identity(fst(τ(c)))"},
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
		τ *Expr[germTree],
		h Fact,
	) {
		hs := b.Conjuncts(
			h,
			"each member of the family is a point",
			"the coefficient presheaf",
			"the tree is valid")
		carriers := b.TermAs[Fun[A, Set[D]]]("λW:A. F(W).carrier")
		presheaf := site.ModulePresheafSets.Read(hs[1])
		cat := b.Have(
			"the underlying category is defined",
			"category(C)",
			By(presheaf, site.SitePresheafDef.At(C, carriers, res)))
		points := b.Have(
			"the lift actions are copresheaves",
			"∀i:I. i∈X ⇒ site_copresheaf(C,P(i),a(i))",
			Derive(func(c *Argument) {
				c.FixAs[I]("i")
				c.Show(
					"each active index is a point",
					By(
						c.Assume(),
						hs[0],
						site_points.SitePointDef.At(
							C, J, c.TermAs[Fun[A, Set[Z]]]("P(i)"), c.TermAs[Fun2[M, Z, Z]]("a(i)")),
						site_points.FilteringCopresheaf.At(
							C, c.TermAs[Fun[A, Set[Z]]]("P(i)"), c.TermAs[Fun2[M, Z, Z]]("a(i)"))))
			}))
		o := b.TermAs[Fun[liftPath, A]]("«treeObjects»")
		z := b.TermAs[Fun[liftPath, Z]]("«treeLifts»")
		g := b.TermAs[Fun[liftPath, M]]("«treeIdentities»")
		combination := b.Have(
			"the identity refinement gives the unit combination",
			"godement_combination(C,X,P,a,F,res,n,U,R.one,τ,R.zero,τ,τ)",
			Unfold(GodementCombinationDef),
			Derive(func(c *Argument) {
				c.Take(o)
				c.Take(z)
				c.Take(g)
				c.Take(g)
				c.Take(g)
				path := c.FixAs[liftPath]("c")
				ell := c.FixAs[Nat]("L")
				given := c.Assume()
				neighbourhood := c.Have(
					"the tree chooses an object and a lift and a section on a full path",
					"fst(τ(c))∈C.objects ∧ "+
						"fst(snd(τ(c)))∈P(fst(snd(c,L-1)),fst(τ(c))) ∧ "+
						"(L=n+1 ⇒ snd(snd(τ(c)))∈F(fst(τ(c))).carrier)",
					By(given, hs[2], GodementTreeMembership.At(C, X, P, F, n, U, τ)))
				local := c.Conjuncts(
					neighbourhood,
					"the neighbourhood is an object",
					"the point lifts there",
					"the full path has a section")
				valid := c.Have(
					"all nonempty strict prefixes choose objects",
					"∀m:num. m<L ∧ m≠0 ⇒ fst(τ(godement_chain_prefix(c,m)))∈C.objects",
					Derive(func(d *Argument) {
						m := d.FixAs[Nat]("m")
						within := d.Assume()
						bounds := d.Have(
							"the prefix is nonempty and no longer than the tree",
							"0<m ∧ m≤L ∧ m≤n+1",
							ByArith(within, given))
						prefix := d.Have(
							"the prefix is a valid path",
							"godement_chain_prefix(c,m)∈godement_paths(X,P,U,«treeObjects»,m)",
							By(given, bounds, GodementPrefixIsPath.At(X, P, U, o, ell, path, m)))
						d.Show(
							"tree validity applies at the prefix",
							By(bounds, prefix, hs[2], GodementTreeMembership.At(C, X, P, F, n, U, τ)))
					}))
				unchanged := c.Have(
					"the identity arrows preserve the path",
					"godement_chain_push(a,«treeIdentities»,c)=c",
					By(given, points, valid, GodementIdentityPush.At(C, X, P, a, U, o, ell, path)))
				V := c.TermAs[A]("fst(τ(c))")
				s := c.TermAs[D]("snd(snd(τ(c)))")
				idx := c.TermAs[I]("fst(snd(c,L-1))")
				last := c.Have(
					"the last index belongs to the family of points",
					"fst(snd(c,L-1))∈X",
					Derive(func(d *Argument) {
						before := d.Have(
							"the last entry is inside the path",
							"L-1<L",
							ByArith(given))
						d.Show(
							"apply the lift membership at the last entry",
							By(before, given, GodementPathMembership.At(X, P, U, o, ell, path)))
					}))
				identityOnLift := c.Have(
					"the identity arrow fixes this lift",
					"a(fst(snd(c,L-1)),C.identity(fst(τ(c))),fst(snd(τ(c))))=fst(snd(τ(c)))",
					By(
						last,
						local[0],
						local[1],
						points.At(idx),
						site_points.SiteCopresheafDef.At(C, c.TermAs[Fun[A, Set[Z]]]("P(fst(snd(c,L-1)))"),
							c.TermAs[Fun2[M, Z, Z]]("a(fst(snd(c,L-1)))"))))
				identityOnSection := c.Have(
					"at full length the identity arrow fixes the section and the combination is trivial",
					Statement{
						Hypotheses: []string{
							"L = n + 1",
						},
						Conclusion: "res(C.identity(fst(τ(c))), snd(snd(τ(c)))) = " +
							"F(fst(τ(c))).add(F(fst(τ(c))).smul(R.one, res(C.identity(fst(τ(c))), snd(snd(τ(c))))), " +
							"    F(fst(τ(c))).smul(R.zero, res(C.identity(fst(τ(c))), snd(snd(τ(c))))))",
					},
					Derive(func(d *Argument) {
						full := d.Assume()
						section := d.Have(
							"the leaf section lies in the carrier",
							"snd(snd(τ(c)))∈F(fst(τ(c))).carrier",
							By(full, local[2]))
						fixed := d.Have(
							"restriction along the identity fixes the section",
							"res(C.identity(fst(τ(c))),snd(snd(τ(c))))=snd(snd(τ(c)))",
							By(presheaf, local[0], section, site.SitePresheafDef.At(C, carriers, res)))
						mod := d.Have(
							"the sections at the leaf form a module",
							"module_on(R,F(fst(τ(c))))",
							By(hs[1], local[0], site.ModuleSitePresheafDef.At(R, C, F, res)))
						add := module.AddGroupOn.Read(mod)
						d.Show(
							"the unit coefficient adds the original section and zero",
							By(
								fixed,
								section,
								module.SmulOne.Read(mod).AsFact().At(s),
								module.ZeroSmul.Read(mod).AsFact().At(s),
								group.RightIdentityOn.Read(add).AsFact().At(s),
								module_record.ModuleAdditiveGroupFields))
					}))
				c.Show(
					"all three identity refinements have the same object, lift and leaf",
					By(
						local[0],
						local[1],
						unchanged,
						identityOnLift,
						identityOnSection,
						category.IdentityMorphism.Read(cat).AsFact().At(V)))
			}))
		b.Show(
			"the tree belongs to its unit-combination class",
			BySets(hs[2], combination, GodementClassDef.At(R, C, X, P, a, F, res, n, U, τ)))
	}),
})}

// GodementCofaceTrees — the coface at j ≤ n + 1 of a tree of degree n over an
// object is a tree of degree n + 1.
var GodementCofaceTrees = godementCofaceTreesThm{family.Add(registry.ProofEntry{
	Name: "GodementCofaceTrees",
	Key:  "prop_4099257e6c9b1d06",
	Build: family.Theorem(Statement{
		Binders: "∀C:category_ops(A,M). " +
			"∀X:set(I). " +
			"∀P:(I→A→set(Z)). " +
			"∀F:(A→module_ops(B,D)). " +
			"∀U:A. " +
			"∀n j:num. " +
			"∀τ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))).",
		Hypotheses: []string{"U∈C.objects", "j≤n+1", "τ∈godement_trees(C,X,P,F,n,U)"},
		Conclusion: "godement_coface(U,j,τ)∈godement_trees(C,X,P,F,n+1,U)",
		Abbrev: Abbrev{
			{Name: "objects", Text: "λt:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"λc:prod(num,num→prod(I,Z)). " +
				"    fst(t(c))"},
			{Name: "treeChecks", Text: "λt:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"λc:prod(num,num→prod(I,Z)). " +
				"λL:num. " +
				"λn:num. " +
				"    fst(t(c))∈C.objects ∧ " +
				"    fst(snd(t(c)))∈P(fst(snd(c,L-1)),fst(t(c))) ∧ " +
				"    (L=n+1 ⇒ snd(snd(t(c)))∈F(fst(t(c))).carrier)"},
		},
	}, func(
		b *Argument,
		C *Expr[CategoryOps[A, M]],
		X *Expr[Set[I]],
		P *Expr[Fun3[I, A, Z, Bool]],
		F *Arrow[A, ModuleOps[B, D]],
		U *Expr[A],
		n, j *Expr[Nat],
		τ *Expr[germTree],
		given Fact,
	) {
		h := b.Conjuncts(
			given,
			"the base object",
			"the insertion depth is in range",
			"the original tree is valid")
		next := b.TermAs[Fun[liftPath, A]]("«objects»(godement_coface(U,j,τ))")
		read := b.Have(
			"the original tree satisfies every valid positive path check",
			Statement{
				Binders: "∀c:prod(num, num → prod(I, Z)). ∀L:num.",
				Hypotheses: []string{
					"0 < L",
					"L ≤ n + 1",
					"c ∈ godement_paths(X, P, U, «objects»(τ), L)",
				},
				Conclusion: "«treeChecks»(τ, c, L, n)",
			},
			By(h[2], GodementTreeMembership.At(C, X, P, F, n, U, τ)))
		checks := b.Have(
			"the inserted tree satisfies each path check for degree n plus one",
			Statement{
				Binders: "∀c:prod(num, num → prod(I, Z)). ∀L:num.",
				Hypotheses: []string{
					"0 < L",
					"L ≤ n + 1 + 1",
					"c ∈ godement_paths(X, P, U, «objects»(godement_coface(U,j,τ)), L)",
				},
				Conclusion: "«treeChecks»(godement_coface(U,j,τ), c, L, n + 1)",
			},
			Derive(func(c *Argument) {
				path, L := c.FixAs[liftPath]("c"), c.FixAs[Nat]("L")
				guard := c.Assume()
				in := c.Have(
					"the chain is a path in the new tree",
					"c∈godement_paths(X,P,U,«objects»(godement_coface(U,j,τ)),L)",
					By(guard))
				pathData := c.Have(
					"read the full length and the lift condition along this path",
					"fst(c)=L ∧ "+
						"(∀m:num. "+
						"    m<L ⇒ "+
						"    fst(snd(c,m))∈X ∧ "+
						"    snd(snd(c,m))∈P(fst(snd(c,m)),COND(m=0,U,«objects»( "+
						"                godement_coface(U,j,τ),godement_chain_prefix(c,m)))))",
					By(in, GodementPathMembership.At(X, P, U, next, L, path)))
				data := c.Conjuncts(
					pathData,
					"the length stored in the path",
					"the lifts along the path")
				c.Cases(c.Term("L≤j"))
				c.When(
					"the path stops before the insertion",
					func(d *Argument, before Fact) {
						fits := d.Have(
							"the original check is in range and the path is short for the longer tree",
							"L≤n+1 ∧ L≠n+1+1",
							ByArith(before, h[1]))
						oldPath := d.Have(
							"the path is also a path of the original tree",
							"c∈godement_paths(X,P,U,«objects»(τ),L)",
							By(in, before, GodementBeforeCofacePaths.At(X, P, U, τ, j, L)))
						eval := d.Have(
							"the coface evaluates to the original value at this path",
							"godement_coface(U,j,τ)(c)=τ(c)",
							Derive(func(e *Argument) {
								condition := e.Have(
									"the stored length is at most j",
									"fst(c)≤j",
									ByArith(data[0], before))
								e.Show(
									"read the tree at the unchanged path",
									Simp(Fwd(GodementCofaceDef), Fwd(condition)),
									Basic())
							}))
						d.Show(
							"the original value meets the checks for this nonleaf path",
							Simp(Fwd(eval)),
							By(guard, fits, oldPath, read.At(path, L)))
					})
				c.Otherwise(
					"the path reaches or passes the insertion",
					func(d *Argument, past Fact) {
						pass := d.Have(
							"its stored length is greater than j",
							"¬(fst(c)≤j)",
							ByArith(data[0], past))
						d.Cases(d.Term("L=j+1"))
						d.When(
							"the inserted entry is the last entry of the path",
							func(e *Argument, at Fact) {
								guardAt := e.Have(
									"the stored length is exactly the insertion length",
									"fst(c)=j+1",
									ByArith(data[0], at))
								indices := e.Have(
									"the previous prefix is inside the path and j is its last index",
									"j≤L ∧ j<L ∧ L-1=j ∧ j≤j",
									ByArith(at))
								pref := e.TermAs[liftPath]("godement_chain_prefix(c,j)")
								beforePath := e.Have(
									"the preceding prefix is a path of the original tree",
									"godement_chain_prefix(c,j)∈godement_paths(X,P,U,«objects»(τ),j)",
									By(
										indices,
										in,
										GodementPrefixIsPath.At(X, P, U, next, L, path, j),
										GodementBeforeCofacePaths.At(X, P, U, τ, j, j)))
								prefBefore := e.Have(
									"the coface has not changed the preceding prefix value",
									"godement_coface(U,j,τ)(godement_chain_prefix(c,j))=τ(godement_chain_prefix(c,j))",
									Derive(func(k *Argument) {
										len := k.Have(
											"the prefix's stored length is at most j",
											"fst(godement_chain_prefix(c,j))≤j",
											Simp(Fwd(GodementChainPrefixDef), Fwd(pairs.Fst)),
											ByArith())
										k.Show(
											"read the unmodified value",
											Simp(Fwd(GodementCofaceDef), Fwd(len)),
											Basic())
									}))
								lastLift := e.Have(
									"the last lift lies over the chosen predecessor object",
									"snd(snd(c,j))∈P(fst(snd(c,j)),COND(j=0,U,fst(τ(godement_chain_prefix(c,j)))))",
									By(Normalized, indices, data[1].At(j), prefBefore))
								e.Cases(e.Term("j=0"))
								e.When(
									"the inserted neighbourhood is the base object",
									func(k *Argument, zero Fact) {
										notLeaf := k.Have(
											"the first inserted entry is not a leaf of the longer tree",
											"L≠n+1+1",
											ByArith(at, zero))
										k.Show(
											"use the lift at the base and the unused payload",
											Simp(Fwd(GodementCofaceDef), Fwd(pass), Fwd(guardAt), Fwd(pairs.Fst), Fwd(pairs.Snd)),
											By(Normalized, h[0], zero, notLeaf, indices, lastLift))
									})
								e.Otherwise(
									"the inserted neighbourhood is the object of the preceding original prefix",
									func(k *Argument, nonzero Fact) {
										prefGuard := k.Have(
											"the preceding positive prefix is in range and is a leaf if the inserted value is a leaf",
											"0<j ∧ j≤n+1 ∧ (L=n+1+1 ⇒ j=n+1)",
											ByArith(nonzero, h[1], at))
										k.Show(
											"the old prefix supplies the inserted object and any required leaf section",
											Simp(Fwd(GodementCofaceDef), Fwd(pass), Fwd(guardAt), Fwd(pairs.Fst), Fwd(pairs.Snd)),
											By(nonzero, indices, lastLift, beforePath, prefGuard, read.At(pref, j)))
									})
							})
						d.Otherwise(
							"the path has entries after the insertion",
							func(e *Argument, different Fact) {
								long := e.Have(
									"the path goes strictly past the inserted level",
									"j+1<L ∧ fst(c)≠j+1",
									ByArith(data[0], past, different))
								tailLength := e.TermAs[Nat]("L-1")
								deleted := e.TermAs[liftPath]("godement_chain_delete(c,j)")
								oldPath := e.Have(
									"deleting the inserted entry gives a path of the original tree",
									"godement_chain_delete(c,j)∈godement_paths(X,P,U,«objects»(τ),L-1)",
									By(in, long, GodementAfterCofacePaths.At(X, P, U, τ, j, L, path)))
								bound := e.Have(
									"the shorter path is positive and becomes a leaf precisely at a leaf of the longer tree",
									"0<L-1 ∧ L-1≤n+1 ∧ (L=n+1+1 ⇒ L-1=n+1)",
									ByArith(guard, long))
								last := e.Have(
									"the shortened path ends with the same lift",
									"snd(godement_chain_delete(c,j),L-1-1)=snd(c,L-1)",
									Derive(func(k *Argument) {
										positions := k.Have(
											"the shortened final index is in range, and is not before the deletion",
											"L-1-1<fst(c)-1 ∧ ¬(L-1-1<j) ∧ L-1-1+1=L-1",
											ByArith(long, data[0]))
										p := k.Conjuncts(
											positions,
											"the final index is in range",
											"the final entry moves",
											"its successor is the old final index")
										k.Show(
											"read the shifted final entry",
											Simp(
												Fwd(GodementChainDeleteDef),
												Fwd(pairs.Snd),
												Fwd(carrier.TupleTakeDef),
												Fwd(carrier.TupleDeleteDef),
												Fwd(p[0]),
												Fwd(p[1]),
												Fwd(p[2])),
											Basic())
									}))
								e.Show(
									"the original tree supplies the value at the shorter path",
									Simp(Fwd(GodementCofaceDef), Fwd(pass)),
									By(long, bound, last, oldPath, read.At(deleted, tailLength)))
							})
					})
			}))
		b.Show(
			"the inserted tree meets the successor tree criterion",
			By(
				checks,
				GodementTreeMembership.At(
					C, X, P, F, b.TermAs[Nat]("n+1"), U, b.TermAs[germTree]("godement_coface(U,j,τ)"))))
	}),
})}

// GodementPaddedTreeCongruence — two trees that agree at every nonempty chain
// that is junk past its length are trees of the same degree together.
var GodementPaddedTreeCongruence = godementPaddedTreeCongruenceThm{family.Add(registry.ProofEntry{
	Name: "GodementPaddedTreeCongruence", Key: "prop_66aa109a946154a7",
	Build: family.Theorem(Statement{
		Binders: "∀C:category_ops(A,M). " +
			"∀X:set(I). " +
			"∀P:(I→A→set(Z)). " +
			"∀F:(A→module_ops(B,D)). " +
			"∀n:num. " +
			"∀U:A. " +
			"∀σ τ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))).",
		Hypotheses: []string{"∀c:prod(num,num→prod(I,Z)). «nonemptyChain»(c) ⇒ σ(c)=τ(c)"},
		Conclusion: "σ∈godement_trees(C,X,P,F,n,U) ⇔ τ∈godement_trees(C,X,P,F,n,U)",
		Abbrev: Abbrev{
			{Name: "treeObjects", Text: "λr:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"λc:prod(num,num→prod(I,Z)). " +
				"    fst(r(c))"},
		},
	}, func(
		b *Argument,
		C *Expr[CategoryOps[A, M]],
		X *Expr[Set[I]],
		P *Expr[Fun3[I, A, Z, Bool]],
		F *Arrow[A, ModuleOps[B, D]],
		n *Expr[Nat],
		U *Expr[A],
		σ, τ *Expr[germTree],
		same Fact,
	) {
		op := b.TermAs[Fun[liftPath, A]]("«treeObjects»(σ)")
		os := b.TermAs[Fun[liftPath, A]]("«treeObjects»(τ)")
		paths := b.Have(
			"the two trees have the same paths",
			"∀L:num. godement_paths(X,P,U,«treeObjects»(σ),L)=godement_paths(X,P,U,«treeObjects»(τ),L)",
			Derive(func(c *Argument) {
				L := c.FixAs[Nat]("L")
				equalObjects := c.Have(
					"the object choices agree on nonempty chains",
					"∀e:prod(num,num→prod(I,Z)). «nonemptyChain»(e) ⇒ «treeObjects»(σ,e)=«treeObjects»(τ,e)",
					Derive(func(d *Argument) {
						e := d.FixAs[liftPath]("e")
						d.Show(
							"read the object from equal tree values",
							By(Normalized, d.Assume(), same.At(e)))
					}))
				c.Show(
					"the positive choices give identical path sets",
					By(equalObjects, GodementPaddedPathCongruence.At(X, P, U, op, os, L)))
			}))
		from := GodementTreeMembership.At(C, X, P, F, n, U, σ)
		to := GodementTreeMembership.At(C, X, P, F, n, U, τ)
		b.Iff()
		b.Forward(
			"validity passes to the second tree",
			func(c *Argument, in Fact) {
				refine := c.Have(
					"the source tree satisfies its path laws",
					Statement{
						Binders: "∀c:prod(num, num → prod(I, Z)). ∀L:num.",
						Hypotheses: []string{
							"0 < L",
							"L ≤ n + 1",
							"c ∈ godement_paths(X, P, U, «treeObjects»(σ), L)",
						},
						Conclusion: "fst(σ(c)) ∈ C.objects ∧ " +
							"fst(snd(σ(c))) ∈ P(fst(snd(c, L - 1)), fst(σ(c))) ∧ " +
							"(L = n + 1 ⇒ snd(snd(σ(c))) ∈ F(fst(σ(c))).carrier)",
					},
					By(in, from))
				check := c.Have(
					"the target tree satisfies the same laws on positive paths",
					Statement{
						Binders: "∀c:prod(num, num → prod(I, Z)). ∀L:num.",
						Hypotheses: []string{
							"0 < L",
							"L ≤ n + 1",
							"c ∈ godement_paths(X, P, U, «treeObjects»(τ), L)",
						},
						Conclusion: "fst(τ(c)) ∈ C.objects ∧ " +
							"fst(snd(τ(c))) ∈ P(fst(snd(c, L - 1)), fst(τ(c))) ∧ " +
							"(L = n + 1 ⇒ snd(snd(τ(c))) ∈ F(fst(τ(c))).carrier)",
					},
					Derive(func(d *Argument) {
						path := d.FixAs[liftPath]("c")
						L := d.FixAs[Nat]("L")
						given := d.Assume()
						pos := d.Have(
							"a path of positive length is a nonempty chain",
							"«nonemptyChain»(c)",
							By(given, paths.At(L), GodementPathMembership.At(X, P, U, op, L, path)))
						d.Show(
							"the two trees have identical values on the nonempty chain",
							By(given, pos, paths.At(L), same.At(path), refine.At(path, L)))
					}))
				c.Show(
					"the target of this transfer is a valid tree",
					By(check, to))
			})
		b.Backward(
			"validity passes to the first tree",
			func(c *Argument, in Fact) {
				refine := c.Have(
					"the source tree satisfies its path laws",
					Statement{
						Binders: "∀c:prod(num, num → prod(I, Z)). ∀L:num.",
						Hypotheses: []string{
							"0 < L",
							"L ≤ n + 1",
							"c ∈ godement_paths(X, P, U, «treeObjects»(τ), L)",
						},
						Conclusion: "fst(τ(c)) ∈ C.objects ∧ " +
							"fst(snd(τ(c))) ∈ P(fst(snd(c, L - 1)), fst(τ(c))) ∧ " +
							"(L = n + 1 ⇒ snd(snd(τ(c))) ∈ F(fst(τ(c))).carrier)",
					},
					By(in, to))
				check := c.Have(
					"the target tree satisfies the same laws on positive paths",
					Statement{
						Binders: "∀c:prod(num, num → prod(I, Z)). ∀L:num.",
						Hypotheses: []string{
							"0 < L",
							"L ≤ n + 1",
							"c ∈ godement_paths(X, P, U, «treeObjects»(σ), L)",
						},
						Conclusion: "fst(σ(c)) ∈ C.objects ∧ " +
							"fst(snd(σ(c))) ∈ P(fst(snd(c, L - 1)), fst(σ(c))) ∧ " +
							"(L = n + 1 ⇒ snd(snd(σ(c))) ∈ F(fst(σ(c))).carrier)",
					},
					Derive(func(d *Argument) {
						path := d.FixAs[liftPath]("c")
						L := d.FixAs[Nat]("L")
						given := d.Assume()
						pos := d.Have(
							"a path of positive length is a nonempty chain",
							"«nonemptyChain»(c)",
							By(given, paths.At(L), GodementPathMembership.At(X, P, U, op, L, path)))
						d.Show(
							"the two trees have identical values on the nonempty chain",
							By(given, pos, paths.At(L), same.At(path), refine.At(path, L)))
					}))
				c.Show(
					"the target of this transfer is a valid tree",
					By(check, from))
			})
	}),
})}

// godementCombinationIgnoresInteriorPayload — a combination of trees reads
// only the objects and lifts a tree chooses and its sections at the chains of
// full length: trees agreeing there combine alike.
var godementCombinationIgnoresInteriorPayload = godementCombinationIgnoresInteriorPayloadThm{family.Add(registry.ProofEntry{
	Name: "godementCombinationIgnoresInteriorPayload",
	Key:  "prop_7125ffe3844407be",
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
			"∀σ τ ρ σ' τ' ρ':(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))).",
		Hypotheses: []string{"«agreeAtDegree»(σ,σ')", "«agreeAtDegree»(τ,τ')", "«agreeAtDegree»(ρ,ρ')"},
		Conclusion: "godement_combination(C,X,P,a,F,res,n,U,u,σ,v,τ,ρ) ⇔ " +
			"godement_combination(C,X,P,a,F,res,n,U,u,σ',v,τ',ρ')",
		Abbrev: Abbrev{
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
		σ, τ, ρ, sp, tp, rp *Expr[germTree],
		same Fact,
	) {
		h := b.Conjuncts(
			same,
			"the two left trees agree in their read components",
			"the two right trees agree in their read components",
			"the two output trees agree in their read components")
		law := At(GodementCombinationWitness, C, X, P, a, F, res, n, U, u, v)
		first, second := law.At(σ, τ, ρ), law.At(sp, tp, rp)
		lengths := b.Have(
			"pushing a path preserves its length, and its entries are a tuple of that length",
			"∀g:(prod(num,num→prod(I,Z))→M). ∀c:prod(num,num→prod(I,Z)). "+
				"    fst(godement_chain_push(a,g,c))=fst(c) ∧ tuple(fst(c), snd(godement_chain_push(a,g,c)))",
			Derive(func(c *Argument) {
				c.FixAs[Fun[liftPath, M]]("g")
				c.FixAs[liftPath]("c")
				c.Show(
					"read the length and padding in the push definition",
					SplitConj(
						Case(
							"the stored length is retained",
							Simp(Fwd(GodementChainPushDef), Fwd(pairs.Fst)),
							Basic()),
						Case(
							"the entries past the length are junk",
							Unfold(carrier.TupleDef),
							Derive(func(d *Argument) {
								d.FixAs[Nat]("i")
								out := d.Assume()
								d.Show(
									"outside the path the definition uses junk",
									Simp(Fwd(GodementChainPushDef), Fwd(pairs.Snd), Fwd(out)),
									Basic())
							})),
					))
			}))
		b.Iff()
		b.Forward(
			"replace the trees without changing their read fields",
			func(c *Argument, in Fact) {
				w, valid := c.ObtainAs[refinementChoice](
					"choose the witnesses for the existing combination",
					"∃w:prod((prod(num,num→prod(I,Z))→A),prod((prod(num,num→prod(I,Z))→Z),prod( "+
						"                (prod(num,num→prod(I,Z))→M),prod((prod(num,num→prod(I,Z))→M),( "+
						"                        prod(num,num→prod(I,Z))→M))))). "+
						"    «validRefinement»(n,U,σ,τ,ρ,w)",
					By(in, first))
				witness := c.Have(
					"the same maps witness the new combination",
					"∃w:prod((prod(num,num→prod(I,Z))→A),prod((prod(num,num→prod(I,Z))→Z),prod( "+
						"                (prod(num,num→prod(I,Z))→M),prod((prod(num,num→prod(I,Z))→M),( "+
						"                        prod(num,num→prod(I,Z))→M))))). "+
						"    «validRefinement»(n,U,σ',τ',ρ',w)",
					Derive(func(d *Argument) {
						d.Take(w)
						path, L := d.FixAs[liftPath]("c"), d.FixAs[Nat]("L")
						guard := d.Assume()
						length := d.Have(
							"a checked path has stored length L",
							"fst(c)=L",
							By(guard, GodementPathMembership.At(X, P, U, d.TermAs[Fun[liftPath, A]]("«wObject»(w)"), L, path)))
						checked := d.Have(
							"the original witness supplies the checks on this path",
							"«refinementChecks»(n,σ,τ,ρ,w,c,L)",
							By(guard, valid.At(path, L)))
						leftArrows := d.TermAs[Fun[liftPath, M]]("«wLeft»(w)")
						leftStored := d.Have(
							"the path pushed by the left arrows keeps the checked length",
							"fst(godement_chain_push(a,«wLeft»(w),c))=L",
							By(length, lengths.At(leftArrows, path)))
						leftChain := d.Have(
							"the path pushed by the left arrows is a nonempty chain",
							"«nonemptyChain»(godement_chain_push(a,«wLeft»(w),c))",
							Simp(Fwd(leftStored)),
							By(guard, lengths.At(leftArrows, path), length))
						leftAgreement := d.Have(
							"read the corresponding components of the left trees",
							"fst(σ(godement_chain_push(a,«wLeft»(w),c)))=fst(σ'(godement_chain_push(a,«wLeft»(w),c))) ∧ "+
								"fst(snd(σ(godement_chain_push(a,«wLeft»(w),c))))=fst( "+
								"    snd(σ'(godement_chain_push(a,«wLeft»(w),c)))) ∧ "+
								"(fst(godement_chain_push(a,«wLeft»(w),c))=n+1 ⇒ "+
								"    snd(snd(σ(godement_chain_push(a,«wLeft»(w),c))))=snd( "+
								"        snd(σ'(godement_chain_push(a,«wLeft»(w),c)))))",
							By(leftChain, h[0].At(d.TermAs[liftPath]("godement_chain_push(a,«wLeft»(w),c)"))))
						leftParts := d.Conjuncts(
							leftAgreement,
							"the neighbourhoods match along the left arrows",
							"the lifts match along the left arrows",
							"the leaf sections match along the left arrows")
						rightArrows := d.TermAs[Fun[liftPath, M]]("«wRight»(w)")
						rightStored := d.Have(
							"the path pushed by the right arrows keeps the checked length",
							"fst(godement_chain_push(a,«wRight»(w),c))=L",
							By(length, lengths.At(rightArrows, path)))
						rightChain := d.Have(
							"the path pushed by the right arrows is a nonempty chain",
							"«nonemptyChain»(godement_chain_push(a,«wRight»(w),c))",
							Simp(Fwd(rightStored)),
							By(guard, lengths.At(rightArrows, path), length))
						rightAgreement := d.Have(
							"read the corresponding components of the right trees",
							"fst(τ(godement_chain_push(a,«wRight»(w),c)))=fst(τ'(godement_chain_push(a,«wRight»(w),c))) ∧ "+
								"fst(snd(τ(godement_chain_push(a,«wRight»(w),c))))=fst( "+
								"    snd(τ'(godement_chain_push(a,«wRight»(w),c)))) ∧ "+
								"(fst(godement_chain_push(a,«wRight»(w),c))=n+1 ⇒ "+
								"    snd(snd(τ(godement_chain_push(a,«wRight»(w),c))))=snd( "+
								"        snd(τ'(godement_chain_push(a,«wRight»(w),c)))))",
							By(rightChain, h[1].At(d.TermAs[liftPath]("godement_chain_push(a,«wRight»(w),c)"))))
						rightParts := d.Conjuncts(
							rightAgreement,
							"the neighbourhoods match along the right arrows",
							"the lifts match along the right arrows",
							"the leaf sections match along the right arrows")
						resultArrows := d.TermAs[Fun[liftPath, M]]("«wResult»(w)")
						resultStored := d.Have(
							"the path pushed by the result arrows keeps the checked length",
							"fst(godement_chain_push(a,«wResult»(w),c))=L",
							By(length, lengths.At(resultArrows, path)))
						resultChain := d.Have(
							"the path pushed by the result arrows is a nonempty chain",
							"«nonemptyChain»(godement_chain_push(a,«wResult»(w),c))",
							Simp(Fwd(resultStored)),
							By(guard, lengths.At(resultArrows, path), length))
						resultAgreement := d.Have(
							"read the corresponding components of the result trees",
							"fst(ρ(godement_chain_push(a,«wResult»(w),c)))=fst(ρ'(godement_chain_push(a,«wResult»(w),c))) ∧ "+
								"fst(snd(ρ(godement_chain_push(a,«wResult»(w),c))))=fst( "+
								"    snd(ρ'(godement_chain_push(a,«wResult»(w),c)))) ∧ "+
								"(fst(godement_chain_push(a,«wResult»(w),c))=n+1 ⇒ "+
								"    snd(snd(ρ(godement_chain_push(a,«wResult»(w),c))))=snd( "+
								"        snd(ρ'(godement_chain_push(a,«wResult»(w),c)))))",
							By(resultChain, h[2].At(d.TermAs[liftPath]("godement_chain_push(a,«wResult»(w),c)"))))
						resultParts := d.Conjuncts(
							resultAgreement,
							"the neighbourhoods match along the result arrows",
							"the lifts match along the result arrows",
							"the leaf sections match along the result arrows")
						d.Cases(d.Term("L=n+1"))
						d.When(
							"a leaf check uses all three matching sections",
							func(e *Argument, full Fact) {
								leftLeaf := e.Have(
									"the leaf sections match along the left arrows",
									"snd(snd(σ(godement_chain_push(a,«wLeft»(w),c))))=snd( "+
										"    snd(σ'(godement_chain_push(a,«wLeft»(w),c))))",
									By(full, leftStored, leftParts[2]))
								rightLeaf := e.Have(
									"the leaf sections match along the right arrows",
									"snd(snd(τ(godement_chain_push(a,«wRight»(w),c))))=snd( "+
										"    snd(τ'(godement_chain_push(a,«wRight»(w),c))))",
									By(full, rightStored, rightParts[2]))
								resultLeaf := e.Have(
									"the leaf sections match along the result arrows",
									"snd(snd(ρ(godement_chain_push(a,«wResult»(w),c))))=snd( "+
										"    snd(ρ'(godement_chain_push(a,«wResult»(w),c))))",
									By(full, resultStored, resultParts[2]))
								e.Show(
									"rewrite the neighbourhoods, lifts and leaf sections",
									Simp(
										Rev(leftParts[0]),
										Rev(leftParts[1]),
										Rev(rightParts[0]),
										Rev(rightParts[1]),
										Rev(resultParts[0]),
										Rev(resultParts[1]),
										Rev(leftLeaf),
										Rev(rightLeaf),
										Rev(resultLeaf)),
									By(checked))
							})
						d.Otherwise(
							"an internal check just uses neighbourhoods and lifts",
							func(e *Argument, internal Fact) {
								e.Show(
									"rewrite the neighbourhoods and lifts",
									Simp(
										Rev(leftParts[0]),
										Rev(leftParts[1]),
										Rev(rightParts[0]),
										Rev(rightParts[1]),
										Rev(resultParts[0]),
										Rev(resultParts[1]),
										Fwd(internal)),
									By(checked))
							})
					}))
				c.Show(
					"the last payloads and all pointed neighbourhoods are unchanged",
					By(witness, second))
			})
		b.Backward(
			"recover the original read fields",
			func(c *Argument, in Fact) {
				w, valid := c.ObtainAs[refinementChoice](
					"choose the witnesses for the existing combination",
					"∃w:prod((prod(num,num→prod(I,Z))→A),prod((prod(num,num→prod(I,Z))→Z),prod( "+
						"                (prod(num,num→prod(I,Z))→M),prod((prod(num,num→prod(I,Z))→M),( "+
						"                        prod(num,num→prod(I,Z))→M))))). "+
						"    «validRefinement»(n,U,σ',τ',ρ',w)",
					By(in, second))
				witness := c.Have(
					"the same maps witness the new combination",
					"∃w:prod((prod(num,num→prod(I,Z))→A),prod((prod(num,num→prod(I,Z))→Z),prod( "+
						"                (prod(num,num→prod(I,Z))→M),prod((prod(num,num→prod(I,Z))→M),( "+
						"                        prod(num,num→prod(I,Z))→M))))). "+
						"    «validRefinement»(n,U,σ,τ,ρ,w)",
					Derive(func(d *Argument) {
						d.Take(w)
						path, L := d.FixAs[liftPath]("c"), d.FixAs[Nat]("L")
						guard := d.Assume()
						length := d.Have(
							"a checked path has stored length L",
							"fst(c)=L",
							By(guard, GodementPathMembership.At(X, P, U, d.TermAs[Fun[liftPath, A]]("«wObject»(w)"), L, path)))
						checked := d.Have(
							"the original witness supplies the checks on this path",
							"«refinementChecks»(n,σ',τ',ρ',w,c,L)",
							By(guard, valid.At(path, L)))
						leftArrows := d.TermAs[Fun[liftPath, M]]("«wLeft»(w)")
						leftStored := d.Have(
							"the path pushed by the left arrows keeps the checked length",
							"fst(godement_chain_push(a,«wLeft»(w),c))=L",
							By(length, lengths.At(leftArrows, path)))
						leftChain := d.Have(
							"the path pushed by the left arrows is a nonempty chain",
							"«nonemptyChain»(godement_chain_push(a,«wLeft»(w),c))",
							Simp(Fwd(leftStored)),
							By(guard, lengths.At(leftArrows, path), length))
						leftAgreement := d.Have(
							"read the corresponding components of the left trees",
							"fst(σ(godement_chain_push(a,«wLeft»(w),c)))=fst(σ'(godement_chain_push(a,«wLeft»(w),c))) ∧ "+
								"fst(snd(σ(godement_chain_push(a,«wLeft»(w),c))))=fst( "+
								"    snd(σ'(godement_chain_push(a,«wLeft»(w),c)))) ∧ "+
								"(fst(godement_chain_push(a,«wLeft»(w),c))=n+1 ⇒ "+
								"    snd(snd(σ(godement_chain_push(a,«wLeft»(w),c))))=snd( "+
								"        snd(σ'(godement_chain_push(a,«wLeft»(w),c)))))",
							By(leftChain, h[0].At(d.TermAs[liftPath]("godement_chain_push(a,«wLeft»(w),c)"))))
						leftParts := d.Conjuncts(
							leftAgreement,
							"the neighbourhoods match along the left arrows",
							"the lifts match along the left arrows",
							"the leaf sections match along the left arrows")
						rightArrows := d.TermAs[Fun[liftPath, M]]("«wRight»(w)")
						rightStored := d.Have(
							"the path pushed by the right arrows keeps the checked length",
							"fst(godement_chain_push(a,«wRight»(w),c))=L",
							By(length, lengths.At(rightArrows, path)))
						rightChain := d.Have(
							"the path pushed by the right arrows is a nonempty chain",
							"«nonemptyChain»(godement_chain_push(a,«wRight»(w),c))",
							Simp(Fwd(rightStored)),
							By(guard, lengths.At(rightArrows, path), length))
						rightAgreement := d.Have(
							"read the corresponding components of the right trees",
							"fst(τ(godement_chain_push(a,«wRight»(w),c)))=fst(τ'(godement_chain_push(a,«wRight»(w),c))) ∧ "+
								"fst(snd(τ(godement_chain_push(a,«wRight»(w),c))))=fst( "+
								"    snd(τ'(godement_chain_push(a,«wRight»(w),c)))) ∧ "+
								"(fst(godement_chain_push(a,«wRight»(w),c))=n+1 ⇒ "+
								"    snd(snd(τ(godement_chain_push(a,«wRight»(w),c))))=snd( "+
								"        snd(τ'(godement_chain_push(a,«wRight»(w),c)))))",
							By(rightChain, h[1].At(d.TermAs[liftPath]("godement_chain_push(a,«wRight»(w),c)"))))
						rightParts := d.Conjuncts(
							rightAgreement,
							"the neighbourhoods match along the right arrows",
							"the lifts match along the right arrows",
							"the leaf sections match along the right arrows")
						resultArrows := d.TermAs[Fun[liftPath, M]]("«wResult»(w)")
						resultStored := d.Have(
							"the path pushed by the result arrows keeps the checked length",
							"fst(godement_chain_push(a,«wResult»(w),c))=L",
							By(length, lengths.At(resultArrows, path)))
						resultChain := d.Have(
							"the path pushed by the result arrows is a nonempty chain",
							"«nonemptyChain»(godement_chain_push(a,«wResult»(w),c))",
							Simp(Fwd(resultStored)),
							By(guard, lengths.At(resultArrows, path), length))
						resultAgreement := d.Have(
							"read the corresponding components of the result trees",
							"fst(ρ(godement_chain_push(a,«wResult»(w),c)))=fst(ρ'(godement_chain_push(a,«wResult»(w),c))) ∧ "+
								"fst(snd(ρ(godement_chain_push(a,«wResult»(w),c))))=fst( "+
								"    snd(ρ'(godement_chain_push(a,«wResult»(w),c)))) ∧ "+
								"(fst(godement_chain_push(a,«wResult»(w),c))=n+1 ⇒ "+
								"    snd(snd(ρ(godement_chain_push(a,«wResult»(w),c))))=snd( "+
								"        snd(ρ'(godement_chain_push(a,«wResult»(w),c)))))",
							By(resultChain, h[2].At(d.TermAs[liftPath]("godement_chain_push(a,«wResult»(w),c)"))))
						resultParts := d.Conjuncts(
							resultAgreement,
							"the neighbourhoods match along the result arrows",
							"the lifts match along the result arrows",
							"the leaf sections match along the result arrows")
						d.Cases(d.Term("L=n+1"))
						d.When(
							"a leaf check uses all three matching sections",
							func(e *Argument, full Fact) {
								leftLeaf := e.Have(
									"the leaf sections match along the left arrows",
									"snd(snd(σ(godement_chain_push(a,«wLeft»(w),c))))=snd( "+
										"    snd(σ'(godement_chain_push(a,«wLeft»(w),c))))",
									By(full, leftStored, leftParts[2]))
								rightLeaf := e.Have(
									"the leaf sections match along the right arrows",
									"snd(snd(τ(godement_chain_push(a,«wRight»(w),c))))=snd( "+
										"    snd(τ'(godement_chain_push(a,«wRight»(w),c))))",
									By(full, rightStored, rightParts[2]))
								resultLeaf := e.Have(
									"the leaf sections match along the result arrows",
									"snd(snd(ρ(godement_chain_push(a,«wResult»(w),c))))=snd( "+
										"    snd(ρ'(godement_chain_push(a,«wResult»(w),c))))",
									By(full, resultStored, resultParts[2]))
								e.Show(
									"rewrite the neighbourhoods, lifts and leaf sections",
									Simp(
										Fwd(leftParts[0]),
										Fwd(leftParts[1]),
										Fwd(rightParts[0]),
										Fwd(rightParts[1]),
										Fwd(resultParts[0]),
										Fwd(resultParts[1]),
										Fwd(leftLeaf),
										Fwd(rightLeaf),
										Fwd(resultLeaf)),
									By(checked))
							})
						d.Otherwise(
							"an internal check just uses neighbourhoods and lifts",
							func(e *Argument, internal Fact) {
								e.Show(
									"rewrite the neighbourhoods and lifts",
									Simp(
										Fwd(leftParts[0]),
										Fwd(leftParts[1]),
										Fwd(rightParts[0]),
										Fwd(rightParts[1]),
										Fwd(resultParts[0]),
										Fwd(resultParts[1]),
										Fwd(internal)),
									By(checked))
							})
					}))
				c.Show(
					"the last payloads and all pointed neighbourhoods are unchanged",
					By(witness, first))
			})
	}),
})}

// GodementClassIgnoresInteriorPayload — two trees agreeing in the objects and
// lifts they choose and in their sections at the chains of full length have
// one class.
var GodementClassIgnoresInteriorPayload = godementClassIgnoresInteriorPayloadThm{family.Add(registry.ProofEntry{
	Name: "GodementClassIgnoresInteriorPayload",
	Key:  "prop_48c710d94cebbf4f",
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
			"∀σ τ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))).",
		Hypotheses: []string{"«agreeAtDegree»(σ,τ)"},
		Conclusion: "godement_class(R,C,X,P,a,F,res,n,U,σ)=godement_class(R,C,X,P,a,F,res,n,U,τ)",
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
		σ, τ *Expr[germTree],
		same Fact,
	) {
		law := At(godementCombinationIgnoresInteriorPayload,
			C, X, P, a, F, res, n, U, b.TermAs[B]("R.one"), b.TermAs[B]("R.zero"))
		equiv := b.Have(
			"the class membership test reads the same components of the two representatives",
			"∀ρ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). "+
				"    godement_combination(C,X,P,a,F,res,n,U,R.one,σ,R.zero,σ,ρ) ⇔ "+
				"    godement_combination(C,X,P,a,F,res,n,U,R.one,τ,R.zero,τ,ρ)",
			Derive(func(c *Argument) {
				rho := c.FixAs[germTree]("ρ")
				self := c.Have(
					"the output tree stays fixed on every path",
					"«agreeAtDegree»(ρ,ρ)",
					StripQuant(),
					StripImp(),
					Basic())
				c.Show(
					"replace each input tree by one with the same read fields",
					By(same, self, law.At(σ, σ, rho, τ, τ, rho)))
			}))
		b.Show(
			"the two classes have the same membership condition",
			Unfold(GodementClassDef),
			BySets(equiv))
	}),
})}

type refinementChoice = Prod[Fun[liftPath, A], Prod[Fun[liftPath, Z], Prod[Fun[liftPath, M], Prod[Fun[liftPath, M], Fun[liftPath, M]]]]]

// GodementCombinationWitness — a combination of trees is the existence of one
// tuple w of the five maps godement_combination asks for (the objects, the
// lifts and the three arrows of the refinements) satisfying the refinement
// "∀c:prod(num,num→prod(I,Z)). ∀L:num. 0<L ∧ L≤n+1 ∧ c∈godement_paths(X,P,U,«treeObjects»(τ),L) ⇒ fst(τ(c))∈C.objects ∧ fst(snd(τ(c)))∈P(fst(snd(c,L-1)),fst(τ(c))) ∧ (L=n+1 ⇒ snd(snd(τ(c)))∈F(fst(τ(c))).carrier)" at every path. The five maps are packed into one tuple so that the
// maps chosen separately at each lift form one function, which
// functions.ChooseOn picks at once.
var GodementCombinationWitness = godementCombinationWitnessThm{family.Add(registry.ProofEntry{
	Name: "GodementCombinationWitness",
	Key:  "prop_96f7e3b542e42fbb",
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
		Conclusion: "godement_combination(C,X,P,a,F,res,n,U,u,σ,v,τ,ρ) ⇔ " +
			"∃w:prod((prod(num,num→prod(I,Z))→A),prod((prod(num,num→prod(I,Z))→Z),prod( " +
			"                (prod(num,num→prod(I,Z))→M),prod((prod(num,num→prod(I,Z))→M),( " +
			"                        prod(num,num→prod(I,Z))→M))))). " +
			"    «validRefinement»(n,U,σ,τ,ρ,w)",
		Abbrev: Abbrev{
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
		},
	}, func(
		b *Argument,
		_ *Expr[CategoryOps[A, M]],
		_ *Expr[Set[I]],
		_ *Expr[Fun3[I, A, Z, Bool]],
		_ *Expr[Fun3[I, M, Z, Z]],
		_ *Arrow[A, ModuleOps[B, D]],
		_ *Arrow2[M, D, D],
		_ *Expr[Nat],
		_ *Expr[A],
		_, _ *Expr[B],
		_, _, _ *Expr[germTree],
	) {
		b.Iff()
		b.Forward(
			"pack the refinement maps into one witness",
			func(c *Argument, combo Fact) {
				_, _, _, _, _, refinement := c.Unpack5(
					c.Unfolded(combo, GodementCombinationDef), "o", "z", "g", "h", "k")
				c.Take(c.TermAs[refinementChoice]("(o,z,g,h,k)"))
				c.Show(
					"the projections of the tuple give the chosen maps",
					Simp(Fwd(pairs.Fst), Fwd(pairs.Snd)),
					By(refinement))
			})
		b.Backward(
			"unpack the five maps witnessing the refinement",
			func(c *Argument, exists Fact) {
				_, valid := c.UnpackAs[refinementChoice](exists, "w")
				c.Do(Unfold(GodementCombinationDef))
				c.Take(c.Term("«wObject»(w)"))
				c.Take(c.Term("«wLift»(w)"))
				c.Take(c.Term("«wLeft»(w)"))
				c.Take(c.Term("«wRight»(w)"))
				c.Take(c.Term("«wResult»(w)"))
				c.Show(
					"the component maps satisfy the refinement condition",
					By(valid))
			})
	}),
})}

// godementPaddedCombinationCongruence — replacing the three trees of a
// combination by trees agreeing with them at every nonempty chain that is junk
// past its length keeps the combination.
var godementPaddedCombinationCongruence = godementPaddedCombinationCongruenceThm{family.Add(registry.ProofEntry{
	Name: "godementPaddedCombinationCongruence", Key: "prop_80d6c8b37cb66f9f",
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
			"∀σ τ ρ σ' τ' ρ':(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))).",
		Hypotheses: []string{
			"∀c:prod(num,num→prod(I,Z)). «nonemptyChain»(c) ⇒ σ(c)=σ'(c)",
			"∀c:prod(num,num→prod(I,Z)). «nonemptyChain»(c) ⇒ τ(c)=τ'(c)",
			"∀c:prod(num,num→prod(I,Z)). «nonemptyChain»(c) ⇒ ρ(c)=ρ'(c)",
		},
		Conclusion: "godement_combination(C,X,P,a,F,res,n,U,u,σ,v,τ,ρ) ⇔ " +
			"godement_combination(C,X,P,a,F,res,n,U,u,σ',v,τ',ρ')",
		Abbrev: Abbrev{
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
		σ, τ, ρ, sp, tp, rp *Expr[germTree],
		same Fact,
	) {
		h := b.Conjuncts(
			same,
			"the two left trees agree",
			"the two right trees agree",
			"the two output trees agree")
		law := At(GodementCombinationWitness, C, X, P, a, F, res, n, U, u, v)
		first, second := law.At(σ, τ, ρ), law.At(sp, tp, rp)
		lengths := b.Have(
			"pushing a path preserves its length",
			"∀g:(prod(num,num→prod(I,Z))→M). ∀c:prod(num,num→prod(I,Z)). "+
				"    fst(godement_chain_push(a,g,c))=fst(c)",
			Simp(Fwd(GodementChainPushDef), Fwd(pairs.Fst)),
			Basic())
		entries := b.Have(
			"the entries of a pushed path are a tuple of its length",
			"∀g:(prod(num,num→prod(I,Z))→M). ∀c:prod(num,num→prod(I,Z)). "+
				"    tuple(fst(c), snd(godement_chain_push(a,g,c)))",
			Unfold(carrier.TupleDef),
			Derive(func(c *Argument) {
				c.FixAs[Fun[liftPath, M]]("g")
				c.FixAs[liftPath]("c")
				c.FixAs[Nat]("i")
				out := c.Assume()
				c.Show(
					"outside the path the definition uses junk",
					Simp(Fwd(GodementChainPushDef), Fwd(pairs.Snd), Fwd(out)),
					Basic())
			}))
		b.Iff()
		b.Forward(
			"replace each tree along its nonempty chains",
			func(c *Argument, in Fact) {
				w, valid := c.ObtainAs[refinementChoice](
					"choose the witnesses for the existing combination",
					"∃w:prod((prod(num,num→prod(I,Z))→A),prod((prod(num,num→prod(I,Z))→Z),prod( "+
						"                (prod(num,num→prod(I,Z))→M),prod((prod(num,num→prod(I,Z))→M),( "+
						"                        prod(num,num→prod(I,Z))→M))))). "+
						"    «validRefinement»(n,U,σ,τ,ρ,w)",
					By(in, first))
				witness := c.Have(
					"the same maps witness the replacement combination",
					"∃w:prod((prod(num,num→prod(I,Z))→A),prod((prod(num,num→prod(I,Z))→Z),prod( "+
						"                (prod(num,num→prod(I,Z))→M),prod((prod(num,num→prod(I,Z))→M),( "+
						"                        prod(num,num→prod(I,Z))→M))))). "+
						"    «validRefinement»(n,U,σ',τ',ρ',w)",
					Derive(func(d *Argument) {
						d.Take(w)
						path, L := d.FixAs[liftPath]("c"), d.FixAs[Nat]("L")
						guard := d.Assume()
						positive := d.Have(
							"a path in the witness check has positive length",
							"0<fst(c)",
							By(guard, GodementPathMembership.At(X, P, U, d.TermAs[Fun[liftPath, A]]("«wObject»(w)"), L, path)))
						leftArrows := d.TermAs[Fun[liftPath, M]]("«wLeft»(w)")
						leftChain := d.Have(
							"the path pushed by the left arrows is a nonempty chain",
							"«nonemptyChain»(godement_chain_push(a,«wLeft»(w),c))",
							By(positive, lengths.At(leftArrows, path), entries.At(leftArrows, path)))
						leftEqual := d.Have(
							"the left trees agree at the path pushed by the left arrows",
							"σ(godement_chain_push(a,«wLeft»(w),c))=σ'(godement_chain_push(a,«wLeft»(w),c))",
							By(leftChain, h[0].At(d.TermAs[liftPath]("godement_chain_push(a,«wLeft»(w),c)"))))
						rightArrows := d.TermAs[Fun[liftPath, M]]("«wRight»(w)")
						rightChain := d.Have(
							"the path pushed by the right arrows is a nonempty chain",
							"«nonemptyChain»(godement_chain_push(a,«wRight»(w),c))",
							By(positive, lengths.At(rightArrows, path), entries.At(rightArrows, path)))
						rightEqual := d.Have(
							"the right trees agree at the path pushed by the right arrows",
							"τ(godement_chain_push(a,«wRight»(w),c))=τ'(godement_chain_push(a,«wRight»(w),c))",
							By(rightChain, h[1].At(d.TermAs[liftPath]("godement_chain_push(a,«wRight»(w),c)"))))
						resultArrows := d.TermAs[Fun[liftPath, M]]("«wResult»(w)")
						resultChain := d.Have(
							"the path pushed by the result arrows is a nonempty chain",
							"«nonemptyChain»(godement_chain_push(a,«wResult»(w),c))",
							By(positive, lengths.At(resultArrows, path), entries.At(resultArrows, path)))
						resultEqual := d.Have(
							"the result trees agree at the path pushed by the result arrows",
							"ρ(godement_chain_push(a,«wResult»(w),c))=ρ'(godement_chain_push(a,«wResult»(w),c))",
							By(resultChain, h[2].At(d.TermAs[liftPath]("godement_chain_push(a,«wResult»(w),c)"))))
						d.Show(
							"all three trees agree along the nonempty chains being compared",
							leftEqual.RwRev(),
							rightEqual.RwRev(),
							resultEqual.RwRev(),
							By(guard, valid.At(path, L)))
					}))
				c.Show(
					"the same refinement witnesses the new combination",
					By(witness, second))
			})
		b.Backward(
			"return to the original trees along their nonempty chains",
			func(c *Argument, in Fact) {
				w, valid := c.ObtainAs[refinementChoice](
					"choose the witnesses for the existing combination",
					"∃w:prod((prod(num,num→prod(I,Z))→A),prod((prod(num,num→prod(I,Z))→Z),prod( "+
						"                (prod(num,num→prod(I,Z))→M),prod((prod(num,num→prod(I,Z))→M),( "+
						"                        prod(num,num→prod(I,Z))→M))))). "+
						"    «validRefinement»(n,U,σ',τ',ρ',w)",
					By(in, second))
				witness := c.Have(
					"the same maps witness the replacement combination",
					"∃w:prod((prod(num,num→prod(I,Z))→A),prod((prod(num,num→prod(I,Z))→Z),prod( "+
						"                (prod(num,num→prod(I,Z))→M),prod((prod(num,num→prod(I,Z))→M),( "+
						"                        prod(num,num→prod(I,Z))→M))))). "+
						"    «validRefinement»(n,U,σ,τ,ρ,w)",
					Derive(func(d *Argument) {
						d.Take(w)
						path, L := d.FixAs[liftPath]("c"), d.FixAs[Nat]("L")
						guard := d.Assume()
						positive := d.Have(
							"a path in the witness check has positive length",
							"0<fst(c)",
							By(guard, GodementPathMembership.At(X, P, U, d.TermAs[Fun[liftPath, A]]("«wObject»(w)"), L, path)))
						leftArrows := d.TermAs[Fun[liftPath, M]]("«wLeft»(w)")
						leftChain := d.Have(
							"the path pushed by the left arrows is a nonempty chain",
							"«nonemptyChain»(godement_chain_push(a,«wLeft»(w),c))",
							By(positive, lengths.At(leftArrows, path), entries.At(leftArrows, path)))
						leftEqual := d.Have(
							"the left trees agree at the path pushed by the left arrows",
							"σ(godement_chain_push(a,«wLeft»(w),c))=σ'(godement_chain_push(a,«wLeft»(w),c))",
							By(leftChain, h[0].At(d.TermAs[liftPath]("godement_chain_push(a,«wLeft»(w),c)"))))
						rightArrows := d.TermAs[Fun[liftPath, M]]("«wRight»(w)")
						rightChain := d.Have(
							"the path pushed by the right arrows is a nonempty chain",
							"«nonemptyChain»(godement_chain_push(a,«wRight»(w),c))",
							By(positive, lengths.At(rightArrows, path), entries.At(rightArrows, path)))
						rightEqual := d.Have(
							"the right trees agree at the path pushed by the right arrows",
							"τ(godement_chain_push(a,«wRight»(w),c))=τ'(godement_chain_push(a,«wRight»(w),c))",
							By(rightChain, h[1].At(d.TermAs[liftPath]("godement_chain_push(a,«wRight»(w),c)"))))
						resultArrows := d.TermAs[Fun[liftPath, M]]("«wResult»(w)")
						resultChain := d.Have(
							"the path pushed by the result arrows is a nonempty chain",
							"«nonemptyChain»(godement_chain_push(a,«wResult»(w),c))",
							By(positive, lengths.At(resultArrows, path), entries.At(resultArrows, path)))
						resultEqual := d.Have(
							"the result trees agree at the path pushed by the result arrows",
							"ρ(godement_chain_push(a,«wResult»(w),c))=ρ'(godement_chain_push(a,«wResult»(w),c))",
							By(resultChain, h[2].At(d.TermAs[liftPath]("godement_chain_push(a,«wResult»(w),c)"))))
						d.Show(
							"all three trees agree along the nonempty chains being compared",
							leftEqual.Rw(),
							rightEqual.Rw(),
							resultEqual.Rw(),
							By(guard, valid.At(path, L)))
					}))
				c.Show(
					"the same refinement witnesses the new combination",
					By(witness, first))
			})
	}),
})}
