package simple_graph

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/iterate/monoidal"
	"github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/nat_num/peano"
	"github.com/euc-ai/xugo/library/proofs/relations/equivalence"
	"github.com/euc-ai/xugo/library/proofs/relations/well_founded"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// ReachableComponent — a vertex w reached from a vertex u of V lies in V,
// reaches u back and has u's component, when adjacency is symmetric on V:
// a walk from a vertex of V stays in V, and reachability is an equivalence
// on V.
var ReachableComponent = reachableComponentThm{family.Add(registry.ProofEntry{
	Name: "ReachableComponent",
	Key:  "prop_7f5d379a207e3bd0",
	Build: family.Theorem(Statement{
		Binders: "∀V:set(A). ∀R:(A → A → bool). ∀u w:A.",
		Hypotheses: []string{
			"symmetric_on(V, R)",
			"u ∈ V",
			"graph_reachable(V, R, u, w)",
		},
		Conclusion: "w ∈ V ∧ " +
			"graph_reachable(V, R, w, u) ∧ " +
			"graph_component(V, R, w) = graph_component(V, R, u)",
	}, func(
		a *Argument,
		V *Expr[Set[A]],
		R *Arrow2[A, A, Bool],
		u, w *Expr[A],
		symmetric, uIn, reached Fact,
	) {
		wIn := a.Have(
			"a walk from a vertex of V stays in V",
			"w ∈ V",
			By(uIn, reached, ReachablePreserves.At(V, R, a.TermAs[Set[A]]("λx:A. x ∈ V"), u, w)))
		equivalent := a.Have(
			"reachability is an equivalence on V",
			"equivalence_on(V, graph_reachable(V, R))",
			By(symmetric, ReachableEquivalence.At(V, R)))
		back := a.Have(
			"so w reaches u",
			"graph_reachable(V, R, w, u)",
			By(uIn, wIn, reached, At(equivalence.SymmetricOn.Read(equivalent), u, w)))
		a.Show(
			"and u and w reach the same vertices",
			BySets(uIn, wIn, reached, back, ReachableTransitive, InComponent))
	}),
})}

// ConnectedFromRoot — a graph whose adjacency is symmetric on V, and in which one vertex r reaches
// every vertex, is connected: a vertex reaches r back (ReachableComponent), and r reaches any
// other.
var ConnectedFromRoot = connectedFromRootThm{family.Add(registry.ProofEntry{
	Name: "ConnectedFromRoot",
	Key:  "prop_adad2e27abcd6043",
	Build: family.Theorem(Statement{
		Binders: "∀V:set(A). ∀R:(A → A → bool). ∀r:A.",
		Hypotheses: []string{
			"symmetric_on(V, R)",
			"r ∈ V",
			"∀u:A. u ∈ V ⇒ graph_reachable(V, R, r, u)",
		},
		Conclusion: "graph_connected(V, R)",
	}, func(
		a *Argument,
		V *Expr[Set[A]],
		R *Arrow2[A, A, Bool],
		r *Expr[A],
		symmetric, root, reaches Fact,
	) {
		back := a.Have(
			"every vertex reaches r back, the adjacency being symmetric",
			"∀u:A. u ∈ V ⇒ graph_reachable(V, R, u, r)",
			By(symmetric, root, reaches, ReachableComponent))
		a.Show(
			"so any two vertices are joined through r",
			By(back, reaches, ConnectedDef.At(V, R), ReachableTransitive))
	}),
})}

// BreadthFirstDistance — the vertices a vertex s of V reaches carry a
// breadth-first distance: s is at distance 0, an edge out of a reached vertex
// raises the distance by at most one, and every other reached vertex has a
// reached neighbour one closer. The balls W(n) around s grow by one layer of
// neighbours at a time, and the distance of u is the least radius of a ball
// holding it.
var BreadthFirstDistance = breadthFirstDistanceThm{family.Add(registry.ProofEntry{
	Name: "BreadthFirstDistance",
	Key:  "prop_d8362894981e67b0",
	Build: family.Theorem(Statement{
		Binders: "∀V:set(A). ∀R:(A → A → bool). ∀s:A.",
		Hypotheses: []string{
			"s ∈ V",
		},
		Conclusion: "∃D:(A → num). " +
			"    D(s) = 0 ∧ " +
			"    (∀u v:A. graph_reachable(V, R, s, u) ∧ v ∈ V ∧ R(u, v) ⇒ D(v) ≤ D(u) + 1) ∧ " +
			"    (∀u:A. " +
			"        graph_reachable(V, R, s, u) ∧ u ≠ s ⇒ " +
			"        ∃w:A. graph_reachable(V, R, s, w) ∧ R(w, u) ∧ D(w) + 1 = D(u))",
	}, func(a *Argument, V *Expr[Set[A]], R *Arrow2[A, A, Bool], s *Expr[A], sIn Fact) {
		_, balls := a.Obtain(
			"the balls around s, each adding to the last the vertices one edge beyond it",
			"∃W:(num → set(A)). "+
				"    W(0) = {s} ∧ (∀n:num. W(suc(n)) = W(n) ∪ {v:A | v ∈ V ∧ (∃x:A. x ∈ W(n) ∧ R(x, v))})",
			By(peano.Recursion.At(
				a.TermAs[Fun2[Set[A], Nat, Set[A]]](
					"λX:set(A). λn:num. X ∪ {v:A | v ∈ V ∧ (∃x:A. x ∈ X ∧ R(x, v))}"),
				a.TermAs[Set[A]]("{s}"))))
		parts := a.Conjuncts(
			balls,
			"the ball of radius 0 is {s}",
			"each ball adds the neighbours of the one before")
		start, grow := parts[0], parts[1]
		inside := a.Have(
			"every ball lies in V and is reached from s",
			"∀n:num. ∀x:A. x ∈ W(n) ⇒ x ∈ V ∧ graph_reachable(V, R, s, x)",
			Derive(func(b *Argument) {
				b.Induct("n")
				b.Base(
					"the ball of radius 0 is s itself",
					BySets(start, sIn, ReachableReflexive.At(V, R, s)))
				b.Step(
					"a vertex of V one edge beyond a reached vertex is reached",
					func(c *Argument, ih Fact) {
						n := c.StepArgs("n")[0]
						c.Show(
							"by the walk to the vertex before it",
							BySets(ih, grow.At(n), AdjacentReachable, ReachableTransitive))
					})
			}))
		step := a.Have(
			"an edge out of a vertex in some ball lands in the next ball",
			"∀x y:A. x ∈ V ∧ y ∈ V ∧ R(x, y) ∧ (∃n:num. x ∈ W(n)) ⇒ (∃n:num. y ∈ W(n))",
			BySets(grow))
		least := a.Have(
			"every vertex s reaches lies in a least ball",
			"∀u:A. graph_reachable(V, R, s, u) ⇒ (∃n:num. u ∈ W(n) ∧ (∀m:num. u ∈ W(m) ⇒ n ≤ m))",
			Derive(func(b *Argument) {
				u := b.FixAs[A]("u")
				reached := b.Assume()
				covered := b.Have(
					"lying in some ball is carried along the walk from s to u",
					"∃n:num. u ∈ W(n)",
					BySets(
						step,
						start,
						reached,
						ReachablePreserves.At(
							V,
							R,
							b.TermAs[Set[A]]("λx:A. ∃n:num. x ∈ W(n)"),
							s,
							u)))
				b.Show(
					"and the radii of the balls holding u have a least element",
					By(
						covered,
						nat_order.WellOrdering.At(b.TermAs[Set[Nat]]("λn:num. u ∈ W(n)")),
						nat_order.NotLessThan))
			}))
		D, depth := a.Obtain(
			"the distance of a reached vertex is the least radius of a ball holding it",
			"∃D:(A → num). ∀u:A. graph_reachable(V, R, s, u) ⇒ u ∈ W(D(u)) ∧ (∀m:num. u ∈ W(m) ⇒ D(u) ≤ m)",
			By(least))
		lipschitz := a.Have(
			"an edge out of a reached vertex raises the distance by at most one",
			"∀u v:A. graph_reachable(V, R, s, u) ∧ v ∈ V ∧ R(u, v) ⇒ D(v) ≤ D(u) + 1",
			Derive(func(b *Argument) {
				u := b.FixAs[A]("u")
				v := b.FixAs[A]("v")
				edge := b.Assume()
				own := b.Have(
					"u lies in V and in the ball of its own radius",
					"u ∈ W(D(u)) ∧ u ∈ V",
					By(depth.At(u), inside, edge))
				next := b.Have(
					"so v lies in the next ball",
					"v ∈ W(suc(D(u)))",
					BySets(grow.At(b.TermAs[Nat]("D(u)")), own, edge))
				b.Show(
					"and the least radius of a ball holding v is at most that one",
					ByArith(inside.At(b.TermAs[Nat]("suc(D(u))"), v), depth.At(v), next))
			}))
		a.Take(D)
		a.Show(
			"D is a breadth-first distance from s",
			SplitConjAll(
				Case(
					"s is at distance 0",
					Derive(func(b *Argument) {
						atMost := b.Have(
							"s lies in the ball of radius 0",
							"D(s) ≤ 0",
							BySets(depth.At(s), start, ReachableReflexive.At(V, R, s)))
						b.Show(
							"so its distance is 0",
							ByArith(atMost))
					})),
				Case(
					"an edge raises the distance by at most one",
					By(lipschitz)),
				Case(
					"every other reached vertex has a reached neighbour one closer",
					Derive(func(b *Argument) {
						u := b.FixAs[A]("u")
						other := b.Assume()
						k, positive := b.Obtain(
							"u is not in the ball {s} of radius 0, so its distance is a successor",
							"∃k:num. D(u) = suc(k)",
							BySets(depth.At(u), start, other, peano.Cases.At(b.TermAs[Nat]("D(u)"))))
						entered := b.Have(
							"u entered the balls at radius suc(k) and not before",
							"u ∈ W(suc(k)) ∧ u ∉ W(k)",
							ByArith(depth.At(u), positive, other))
						x, before := b.Obtain(
							"so u is one edge beyond a vertex x of the ball of radius k",
							"∃x:A. x ∈ W(k) ∧ R(x, u)",
							BySets(grow.At(k), entered))
						b.Take(x)
						b.Show(
							"x is reached and lies within k of s, and u at most one further",
							ByArith(
								inside.At(k, x),
								inside.At(b.TermAs[Nat]("suc(k)"), u),
								depth.At(x),
								lipschitz.At(x, u),
								positive,
								entered,
								before))
					}))))
	}),
})}

// SubtreeTotals — a finite tree given by parent pointers f, each lowering a
// depth D by one, carries subtree totals: s(u) is one more than the totals of
// the children of u. Summing that equation over the tree counts every vertex
// but the root once on each side, so the root's total is the number of
// vertices; a child's total is below its parent's, so no total exceeds the
// root's. The totals are built level by level from the deepest one up.
var SubtreeTotals = subtreeTotalsThm{family.Add(registry.ProofEntry{
	Name: "SubtreeTotals",
	Key:  "prop_d1d19027478f7e0d",
	Build: family.Sections(Statement{
		Binders: "∀C:set(A). ∀r:A. ∀f:(A → A). ∀D:(A → num).",
		Hypotheses: []string{
			"finite(C)",
			"r ∈ C",
			"∀w:A. w ∈ C ∧ w ≠ r ⇒ f(w) ∈ C ∧ D(f(w)) + 1 = D(w)",
		},
		Conclusion: "∃s:(A → num). " +
			"    (∀u:A. u ∈ C ⇒ s(u) = 1 + sum(«children»(u), s)) ∧ " +
			"    s(r) = card(C) ∧ " +
			"    (∀u:A. u ∈ C ⇒ s(u) ≤ card(C))",
		Abbrev: Abbrev{
			{Name: "children", Text: "λu:A. {w:A | w ∈ C ∧ w ≠ r ∧ f(w) = u}"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		// Any totals obeying the recursion give the root the number of vertices.
		count := ctx.Lemma(Statement{
			Binders: "∀C:set(A). ∀r:A. ∀f:(A → A). ∀s:(A → num).",
			Hypotheses: []string{
				"finite(C)",
				"r ∈ C",
				"∀w:A. w ∈ C ∧ w ≠ r ⇒ f(w) ∈ C",
				"∀u:A. u ∈ C ⇒ s(u) = 1 + sum(«children»(u), s)",
			},
			Conclusion: "s(r) = card(C)",
		}, func(a *Argument, C *Expr[Set[A]], r *Expr[A], f *Arrow[A, A], s *Arrow[A, Nat], h Fact) {
			parts := a.Conjuncts(
				h,
				"C is finite",
				"r lies in C",
				"the parent of a vertex other than r lies in C",
				"each total is one more than its children's")
			finite, rIn, parent, recursion := parts[0], parts[1], parts[2], parts[3]
			nonRoot := a.TermAs[Set[A]]("{w:A | w ∈ C ∧ w ≠ r}")
			finiteNonRoot := finite_set.FiniteRestrict.At(C, a.TermAs[Set[A]]("λw:A. w ≠ r"))
			ones := a.Have(
				"summing the recursion over C counts its vertices once",
				"sum(C, s) = card(C) + Σ_{u∈C} sum(«children»(u), s)",
				By(
					finite,
					recursion,
					nat_sum.Congruence.At(C, s, a.TermAs[Fun[A, Nat]]("λu:A. 1 + sum(«children»(u), s)")),
					nat_sum.Add.At(
						a.TermAs[Fun[A, Nat]]("λu:A. 1"),
						a.TermAs[Fun[A, Nat]]("λu:A. sum(«children»(u), s)"),
						C),
					nat_sum.SumOfOnes.At(C)))
			delta := a.Have(
				"summed over the possible parents, the total of a "+
					"non-root vertex is counted at its own parent alone",
				"∀w:A. w ∈ C ∧ w ≠ r ⇒ Σ_{u∈C} COND(f(w) = u, s(w), 0) = s(w)",
				Derive(func(b *Argument) {
					w := b.FixAs[A]("w")
					nonRootW := b.Assume()
					b.Show(
						"f(w) lies in C",
						By(
							nonRootW,
							parent.At(w),
							monoidal.Delta.Read(nat_sum.MonoidalNatAdd).At(C, b.TermAs[Fun[A, Nat]]("λx:A. s(w)"), f.Apply(w)),
							nat_sum.NatSumDef,
							nat_sum.NeutralNatAdd))
				}))
			byParent := a.Have(
				"the children's totals of u are the non-root totals whose parent is u",
				"∀u:A. sum(«children»(u), s) = Σ_{w∈{w:A | w ∈ C ∧ w ≠ r}} COND(f(w) = u, s(w), 0)",
				Derive(func(b *Argument) {
					b.FixAs[A]("u")
					b.Show(
						"restrict the sum over the non-root vertices",
						By(nat_sum.Restrict.At(nonRoot, b.TermAs[Set[A]]("λw:A. f(w) = u"), s)))
				}))
			everyChild := a.Have(
				"each non-root vertex is the child of exactly one vertex, "+
					"so the children's totals add up to the non-root totals",
				"Σ_{u∈C} sum(«children»(u), s) = sum({w:A | w ∈ C ∧ w ≠ r}, s)",
				By(
					finite,
					byParent,
					delta,
					finiteNonRoot,
					nat_sum.Swap.At(C, nonRoot, a.TermAs[Fun2[A, A, Nat]]("λu:A. λw:A. COND(f(w) = u, s(w), 0)")),
					nat_sum.Congruence.At(
						C,
						a.TermAs[Fun[A, Nat]]("λu:A. sum(«children»(u), s)"),
						a.TermAs[Fun[A, Nat]]("λu:A. Σ_{w∈{w:A | w ∈ C ∧ w ≠ r}} COND(f(w) = u, s(w), 0)")),
					nat_sum.Congruence.At(
						nonRoot,
						a.TermAs[Fun[A, Nat]]("λw:A. Σ_{u∈C} COND(f(w) = u, s(w), 0)"),
						s)))
			rootAndRest := a.Have(
				"C is the root and the non-root vertices",
				"sum(C, s) = s(r) + sum({w:A | w ∈ C ∧ w ≠ r}, s)",
				By(
					finite,
					a.Have(
						"C is r inserted into the non-root vertices",
						"insert(r, {w:A | w ∈ C ∧ w ≠ r}) = C",
						BySets(rIn)),
					finiteNonRoot,
					nat_sum.Clauses))
			a.Show(
				"so the root's total is the number of vertices",
				ByArith(rootAndRest, ones, everyChild))
		})
		// The totals exist: they are built level by level, from the deepest
		// level up, a level's totals reading only those one level deeper.
		totals := ctx.Lemma(Statement{
			Binders: "∀C:set(A). ∀r:A. ∀f:(A → A). ∀D:(A → num).",
			Hypotheses: []string{
				"finite(C)",
				"∀w:A. w ∈ C ∧ w ≠ r ⇒ D(f(w)) + 1 = D(w)",
			},
			Conclusion: "∃s:(A → num). ∀u:A. u ∈ C ⇒ s(u) = 1 + sum(«children»(u), s)",
		}, func(a *Argument, C *Expr[Set[A]], r *Expr[A], f *Arrow[A, A], D *Arrow[A, Nat], h Fact) {
			parts := a.Conjuncts(
				h,
				"C is finite",
				"a child is one level below its parent")
			finite, deeper := parts[0], parts[1]
			_, bounded := a.Obtain(
				"the depths of the finitely many vertices are bounded",
				"∃n:num. image(D, C) ⊆ 0 .. n",
				By(
					finite,
					finite_set.FiniteImage.At(D, C),
					num_segment.FiniteIffBounded.At(a.TermAs[Set[Nat]]("image(D, C)"))))
			depthBound := a.Have(
				"every depth is at most n",
				"∀u:A. u ∈ C ⇒ D(u) ≤ n",
				Derive(func(b *Argument) {
					b.FixAs[A]("u")
					uIn := b.Assume()
					depth := b.TermAs[Nat]("D(u)")
					b.Show(
						"D(u) lies in the image",
						By(
							uIn,
							bounded,
							set_basic.SubsetDef.At(b.TermAs[Set[Nat]]("image(D, C)"), b.TermAs[Set[Nat]]("0 .. n")),
							set_basic.InImage.At(D, C, depth),
							num_segment.Membership.At(depth, b.TermAs[Nat]("0"), b.TermAs[Nat]("n"))))
				}))
			levels := a.Have(
				"for each m, some totals obey the recursion at every depth from n + 1 − m on",
				"∀m:num. ∃g:(A → num). ∀u:A. u ∈ C ∧ n + 1 ≤ D(u) + m ⇒ g(u) = 1 + sum(«children»(u), g)",
				Derive(func(b *Argument) {
					b.Induct("m")
					b.Base(
						"no depth reaches n + 1, so any totals will do",
						func(c *Argument) {
							c.Take(c.TermAs[Fun[A, Nat]]("λu:A. 0"))
							c.Show(
								"the condition is never met",
								ByArith(depthBound))
						})
					b.Step(
						"keep the totals already right and set the next level up by the recursion",
						func(c *Argument, ih Fact) {
							_, deep := c.Unpack(ih, "g")
							next, nextDef := c.LetAs[Fun[A, Nat]](
								"h",
								"λu:A. COND(n + 1 ≤ D(u) + m, g(u), 1 + sum(«children»(u), g))")
							c.Take(next)
							u := c.FixAs[A]("u")
							level := c.Assume()
							agree := c.Have(
								"the children of u are one level deeper, where h is g",
								"∀w:A. w ∈ «children»(u) ⇒ h(w) = g(w)",
								Derive(func(d *Argument) {
									w := d.FixAs[A]("w")
									child := d.Conjuncts(
										d.Assume(),
										"w lies in C",
										"w is not r",
										"f(w) = u")
									d.Show(
										"its depth is one more than that of u",
										ByArith(deeper.At(w), child[0], child[1], child[2], nextDef, level))
								}))
							c.Show(
								"so the children's totals of u are the same under h and g",
								ByArith(
									agree,
									deep.At(u),
									nextDef,
									level,
									nat_sum.Congruence.At(c.TermAs[Set[A]]("«children»(u)"), next, c.TermAs[Fun[A, Nat]]("g"))))
						})
				}))
			a.Show(
				"at m = n + 1 every vertex is covered",
				ByArith(depthBound, levels.At(a.TermAs[Nat]("n + 1"))))
		})
		// A child's total is below its parent's, so no total exceeds the root's.
		belowRoot := ctx.Lemma(Statement{
			Binders: "∀C:set(A). ∀r:A. ∀f:(A → A). ∀D s:(A → num). ∀u:A.",
			Hypotheses: []string{
				"finite(C)",
				"∀w:A. w ∈ C ∧ w ≠ r ⇒ f(w) ∈ C ∧ D(f(w)) + 1 = D(w)",
				"∀u:A. u ∈ C ⇒ s(u) = 1 + sum(«children»(u), s)",
				"u ∈ C",
			},
			Conclusion: "s(u) ≤ s(r)",
		}, func(
			a *Argument,
			C *Expr[Set[A]],
			r *Expr[A],
			f *Arrow[A, A],
			D, s *Arrow[A, Nat],
			u *Expr[A],
			h Fact,
		) {
			parts := a.Conjuncts(
				h,
				"C is finite",
				"a parent lies in C, one level up",
				"each total is one more than its children's",
				"u lies in C")
			finite, parent, recursion, uIn := parts[0], parts[1], parts[2], parts[3]
			belowParent := a.Have(
				"a vertex other than r is a child of its parent, whose total exceeds its own",
				"∀w:A. w ∈ C ∧ w ≠ r ⇒ s(w) < s(f(w))",
				Derive(func(b *Argument) {
					w := b.FixAs[A]("w")
					nonRoot := b.Assume()
					siblings := b.Have(
						"the children of f(w) form a finite set",
						"finite(«children»(f(w)))",
						By(finite, finite_set.FiniteRestrict.At(C, b.TermAs[Set[A]]("λx:A. x ≠ r ∧ f(x) = f(w)"))))
					b.Show(
						"s(w) is one of the terms of the sum in s(f(w))",
						ByArith(
							siblings,
							recursion.At(f.Apply(w)),
							parent.At(w),
							nonRoot,
							nat_sum.TermLeSum.At(s, b.TermAs[Set[A]]("«children»(f(w))"), w)))
				}))
			rootsHold := a.Have(
				"the root's total is its own",
				"∀w:A. w ∈ C ∧ w = r ⇒ s(w) ≤ s(r)",
				Derive(func(b *Argument) {
					b.FixAs[A]("w")
					b.Show(
						"w is r",
						By(b.Assume(), nat_order.LessEqRefl))
				}))
			passesDown := a.Have(
				"a total at most the root's bounds the smaller total of each child",
				"∀w:A. w ∈ C ∧ w ≠ r ∧ s(f(w)) ≤ s(r) ⇒ s(w) ≤ s(r)",
				Derive(func(b *Argument) {
					w := b.FixAs[A]("w")
					child := b.Assume()
					b.Show(
						"the child's total is below its parent's",
						ByArith(child, belowParent.At(w)))
				}))
			a.Show(
				"by induction along the parent pointers, every total is at most the root's",
				By(
					uIn,
					parent,
					rootsHold,
					passesDown,
					well_founded.ParentInduction.At(
						C,
						a.TermAs[Set[A]]("λw:A. w = r"),
						f,
						D,
						a.TermAs[Set[A]]("λv:A. s(v) ≤ s(r)"),
						u)))
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			C *Expr[Set[A]],
			r *Expr[A],
			f *Arrow[A, A],
			D *Arrow[A, Nat],
			h Fact,
		) {
			parts := a.Conjuncts(
				h,
				"C is finite",
				"r lies in C",
				"a parent lies in C, one level up")
			finite, rIn, parent := parts[0], parts[1], parts[2]
			s, recursion := a.Obtain(
				"take totals obeying the recursion",
				"∃s:(A → num). ∀u:A. u ∈ C ⇒ s(u) = 1 + sum(«children»(u), s)",
				By(finite, parent, At(ctx.AtTypeVars(totals, TypeBinder.BindA[A]()), C, r, f, D)))
			a.Take(s)
			root := a.Have(
				"the root's total counts the tree",
				"s(r) = card(C)",
				By(finite, recursion, parent, rIn, At(ctx.AtTypeVars(count, TypeBinder.BindA[A]()), C, r, f, s)))
			bound := a.Have(
				"no total exceeds the root's",
				"∀u:A. u ∈ C ⇒ s(u) ≤ s(r)",
				Derive(func(b *Argument) {
					u := b.FixAs[A]("u")
					b.Show(
						"by the comparison with the root",
						By(
							finite,
							recursion,
							parent,
							b.Assume(),
							At(ctx.AtTypeVars(belowRoot, TypeBinder.BindA[A]()), C, r, f, D, s, u)))
				}))
			a.Show(
				"so the totals are bounded by the number of vertices",
				ByArith(bound, recursion, root))
		})
	}),
})}

// ComponentLeastRoot — names one-to-one on the vertices of a graph whose
// adjacency is symmetric root each component at its vertex of least name:
// a map r picks in the component of each vertex the vertex of least name,
// the same one for every vertex of the component.
var ComponentLeastRoot = componentLeastRootThm{family.Add(registry.ProofEntry{
	Name: "ComponentLeastRoot",
	Key:  "prop_639f187433cbe0e5",
	Build: family.Theorem(Statement{
		Binders: "∀V:set(A). ∀R:(A → A → bool). ∀p:(A → num).",
		Hypotheses: []string{
			"symmetric_on(V, R)",
			"injective_on(V, p)",
		},
		Conclusion: "∃r:(A → A). ∀u:A. " +
			"    u ∈ V ⇒ " +
			"    r(u) ∈ graph_component(V, R, u) ∧ " +
			"    (∀x:A. x ∈ graph_component(V, R, u) ⇒ p(r(u)) ≤ p(x)) ∧ " +
			"    (∀w:A. w ∈ graph_component(V, R, u) ⇒ r(w) = r(u))",
	}, func(
		a *Argument,
		V *Expr[Set[A]],
		R *Arrow2[A, A, Bool],
		p *Arrow[A, Nat],
		symmetric, oneToOne Fact,
	) {
		least := a.Have(
			"each component has a vertex of least name",
			Statement{
				Binders:    "∀u:A.",
				Hypotheses: []string{"u ∈ V"},
				Conclusion: "∃x:A. " +
					"    x ∈ graph_component(V, R, u) ∧ (∀y:A. y ∈ graph_component(V, R, u) ⇒ p(x) ≤ p(y))",
			},
			Derive(func(b *Argument) {
				u := b.FixAs[A]("u")
				uIn := b.Assume()
				own := b.Have(
					"u lies in its own component",
					"u ∈ graph_component(V, R, u)",
					By(uIn, ReachableReflexive.At(V, R, u), InComponent.At(V, R, u, u)))
				b.Show(
					"take the least name the component carries",
					By(
						own,
						nat_order.WellOrdering.At(
							b.TermAs[Set[Nat]]("λn:num. ∃x:A. x ∈ graph_component(V, R, u) ∧ p(x) = n")),
						nat_order.NotLessThan))
			}))
		r, chosen := a.ObtainAs[Fun[A, A]](
			"choose such a vertex in each component",
			"∃r:(A → A). ∀u:A. "+
				"    u ∈ V ⇒ "+
				"    r(u) ∈ graph_component(V, R, u) ∧ (∀y:A. y ∈ graph_component(V, R, u) ⇒ p(r(u)) ≤ p(y))",
			By(least))
		a.Take(r)
		u := a.FixAs[A]("u")
		uIn := a.Assume()
		shared := a.Have(
			"the chosen vertex is the same across the component",
			"∀w:A. w ∈ graph_component(V, R, u) ⇒ r(w) = r(u)",
			Derive(func(b *Argument) {
				w := b.FixAs[A]("w")
				wIn := b.Assume()
				same := b.Have(
					"w has the component of u",
					"w ∈ V ∧ graph_component(V, R, w) = graph_component(V, R, u)",
					By(uIn, wIn, symmetric, InComponent.At(V, R, u, w), ReachableComponent.At(V, R, u, w)))
				names := b.Have(
					"each chosen vertex has the least name of the one component",
					"p(r(w)) = p(r(u))",
					BySets(uIn, same, chosen.At(u), chosen.At(w), nat_order.LessEqAntisym))
				b.Show(
					"and names are one-to-one",
					BySets(
						names,
						oneToOne,
						uIn,
						same,
						chosen.At(u),
						chosen.At(w),
						InComponent,
						functions.InjectiveOnDef))
			}))
		a.Show(
			"r(u) is the least-named vertex of u's component",
			By(uIn, chosen.At(u), shared))
	}),
})}

// RootedDepth — a root chosen in each component of a graph whose adjacency is
// symmetric gives every vertex a depth: 0 exactly at the roots, raised by at
// most one along an edge, and below a root one more than the depth of some
// neighbour in the component. The depth of u is its breadth-first distance
// from its root.
var RootedDepth = rootedDepthThm{family.Add(registry.ProofEntry{
	Name: "RootedDepth",
	Key:  "prop_9e9c9c0640a1dc71",
	Build: family.Theorem(Statement{
		Binders: "∀V:set(A). ∀R:(A → A → bool). ∀r:(A → A).",
		Hypotheses: []string{
			"symmetric_on(V, R)",
			"∀u:A. " +
				"    u ∈ V ⇒ r(u) ∈ graph_component(V, R, u) ∧ (∀w:A. w ∈ graph_component(V, R, u) ⇒ r(w) = r(u))",
		},
		Conclusion: "∃δ:(A → num). " +
			"    (∀u:A. u ∈ V ⇒ (δ(u) = 0 ⇔ r(u) = u)) ∧ " +
			"    (∀u w:A. w ∈ V ∧ u ∈ graph_component(V, R, w) ∧ R(w, u) ⇒ δ(u) ≤ δ(w) + 1) ∧ " +
			"    (∀u:A. u ∈ V ∧ 0 < δ(u) ⇒ ∃w:A. w ∈ graph_component(V, R, u) ∧ R(w, u) ∧ δ(w) + 1 = δ(u))",
	}, func(
		a *Argument,
		V *Expr[Set[A]],
		R *Arrow2[A, A, Bool],
		r *Arrow[A, A],
		symmetric, roots Fact,
	) {
		sources := a.Have(
			"every vertex of V is the source of a breadth-first distance",
			Statement{
				Binders:    "∀s:A.",
				Hypotheses: []string{"s ∈ V"},
				Conclusion: "∃D:(A → num). " +
					"    D(s) = 0 ∧ " +
					"    (∀x y:A. graph_reachable(V, R, s, x) ∧ y ∈ V ∧ R(x, y) ⇒ D(y) ≤ D(x) + 1) ∧ " +
					"    (∀x:A. " +
					"        graph_reachable(V, R, s, x) ∧ x ≠ s ⇒ " +
					"        ∃w:A. graph_reachable(V, R, s, w) ∧ R(w, x) ∧ D(w) + 1 = D(x))",
			},
			Derive(func(b *Argument) {
				s := b.FixAs[A]("s")
				sIn := b.Assume()
				b.Show(
					"by breadth-first search from s",
					By(sIn, BreadthFirstDistance.At(V, R, s)))
			}))
		_, distance := a.ObtainAs[Fun2[A, A, Nat]](
			"choose one for each source",
			"∃D:(A → A → num). ∀s:A. "+
				"    s ∈ V ⇒ "+
				"    D(s, s) = 0 ∧ "+
				"    (∀x y:A. graph_reachable(V, R, s, x) ∧ y ∈ V ∧ R(x, y) ⇒ D(s, y) ≤ D(s, x) + 1) ∧ "+
				"    (∀x:A. "+
				"        graph_reachable(V, R, s, x) ∧ x ≠ s ⇒ "+
				"        ∃w:A. graph_reachable(V, R, s, w) ∧ R(w, x) ∧ D(s, w) + 1 = D(s, x))",
			By(sources))
		back := a.Have(
			"a vertex is reached from its root, whose component it shares",
			Statement{
				Binders:    "∀u:A.",
				Hypotheses: []string{"u ∈ V"},
				Conclusion: "r(u) ∈ V ∧ " +
					"graph_reachable(V, R, r(u), u) ∧ " +
					"graph_component(V, R, r(u)) = graph_component(V, R, u)",
			},
			Derive(func(b *Argument) {
				u := b.FixAs[A]("u")
				uIn := b.Assume()
				root := b.TermAs[A]("r(u)")
				b.Show(
					"r(u) is reached from u",
					By(
						uIn,
						symmetric,
						roots.At(u),
						InComponent.At(V, R, u, root),
						ReachableComponent.At(V, R, u, root)))
			}))
		oneCloser := a.Have(
			"a vertex other than its root has a neighbour one closer to the root",
			Statement{
				Binders: "∀u:A.",
				Hypotheses: []string{
					"u ∈ V",
					"r(u) ≠ u",
				},
				Conclusion: "∃w:A. graph_reachable(V, R, r(u), w) ∧ R(w, u) ∧ D(r(u), w) + 1 = D(r(u), u)",
			},
			Derive(func(b *Argument) {
				u := b.FixAs[A]("u")
				belowRoot := b.Assume()
				b.Show(
					"the root reaches u by a walk whose last step comes one level up",
					By(belowRoot, back.At(u), distance.At(b.TermAs[A]("r(u)"))))
			}))
		a.Take(a.TermAs[Fun[A, Nat]]("λu:A. D(r(u), u)"))
		zero := a.Have(
			"the distance from the root is 0 at the root alone",
			"∀u:A. u ∈ V ⇒ (D(r(u), u) = 0 ⇔ r(u) = u)",
			Derive(func(b *Argument) {
				u := b.FixAs[A]("u")
				uIn := b.Assume()
				b.Cases(b.Term("r(u) = u"))
				b.When(
					"u is its root",
					func(c *Argument, isRoot Fact) {
						c.Show(
							"the root is at distance 0",
							By(Normalized, isRoot, uIn, distance.At(u)))
					})
				b.Otherwise(
					"u is not its root",
					func(c *Argument, notRoot Fact) {
						_, step := c.Unpack(GroupPremises(uIn, notRoot, oneCloser.At(u)), "w")
						c.Show(
							"so u is at positive distance",
							ByArith(notRoot, step))
					})
			}))
		lipschitz := a.Have(
			"an edge raises the distance by at most one",
			"∀u w:A. w ∈ V ∧ u ∈ graph_component(V, R, w) ∧ R(w, u) ⇒ D(r(u), u) ≤ D(r(w), w) + 1",
			Derive(func(b *Argument) {
				u := b.FixAs[A]("u")
				w := b.FixAs[A]("w")
				edge := b.Assume()
				b.Show(
					"u and w have one root, from which w is reached",
					By(edge, roots.At(w), back.At(w), InComponent.At(V, R, w, u), distance.At(b.TermAs[A]("r(w)"))))
			}))
		closer := a.Have(
			"below the root a neighbour is one step closer",
			Statement{
				Binders: "∀u:A.",
				Hypotheses: []string{
					"u ∈ V",
					"0 < D(r(u), u)",
				},
				Conclusion: "∃w:A. w ∈ graph_component(V, R, u) ∧ R(w, u) ∧ D(r(w), w) + 1 = D(r(u), u)",
			},
			Derive(func(b *Argument) {
				u := b.FixAs[A]("u")
				deep := b.Assume()
				notRoot := b.Have(
					"u is not its root",
					"r(u) ≠ u",
					ByArith(deep, distance.At(u)))
				w, step := b.UnpackAs[A](GroupPremises(deep, notRoot, oneCloser.At(u)), "w")
				root := b.TermAs[A]("r(u)")
				inside := b.Have(
					"that neighbour lies in u's component",
					"w ∈ graph_component(V, R, u)",
					By(
						Normalized,
						symmetric,
						deep,
						step,
						back.At(u),
						ReachableComponent.At(V, R, root, w),
						InComponent.At(V, R, root, w)))
				b.Take(w)
				b.Show(
					"and has the root of u",
					By(inside, deep, step, roots.At(u)))
			}))
		a.Show(
			"the distance from the root is a depth",
			By(zero, lipschitz, closer))
	}),
})}
