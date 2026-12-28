package simple_graph

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/relations/equivalence"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/registry"
)

// SpanningForest chooses a simple subgraph with the fewest edges among those preserving reachability.
var SpanningForest = spanningForestThm{family.Add(registry.ProofEntry{
	Name: "SpanningForest",
	Key:  "prop_7c940968e21854ea",
	Reading: "Every finite simple graph has a spanning subgraph preserving " +
		"reachability in which deleting any edge separates its endpoints.",
	Build: family.Sections(Statement{
		Binders:    "∀V:set(A). ∀R:(A → A → bool).",
		Hypotheses: []string{"finite(V)", "simple_graph_on(V, R)"},
		Conclusion: "∃T:(A → A → bool). " +
			"    simple_graph_on(V, T) ∧ " +
			"    graph_edges(V, T) ⊆ graph_edges(V, R) ∧ " +
			"    (∀a b:A. a ∈ V ∧ b ∈ V ⇒ (graph_reachable(V, R, a, b) ⇔ graph_reachable(V, T, a, b))) ∧ " +
			"    (∀a b:A. a ∈ V ∧ b ∈ V ∧ T(a, b) ⇒ ¬graph_reachable(V, graph_delete_edge(T, {a, b}), a, b))",
		Abbrev: Abbrev{
			{Name: "feasible", Text: "λS:(A → A → bool). " +
				"    simple_graph_on(V, S) ∧ " +
				"    graph_edges(V, S) ⊆ graph_edges(V, R) ∧ " +
				"    (∀p q:A. p ∈ V ∧ q ∈ V ⇒ (graph_reachable(V, R, p, q) ⇔ graph_reachable(V, S, p, q)))"},
			{Name: "feasibleCount", Text: "λn:num. ∃S:(A → A → bool). " +
				"    «feasible»(S) ∧ card(graph_edges(V, S)) = n"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		edgesAfterDeletion := ctx.Lemma(
			"∀V:set(A). ∀T:(A → A → bool). ∀f e:set(A). "+
				"    e ∈ graph_edges(V, graph_delete_edge(T, f)) ⇔ e ∈ graph_edges(V, T) ∧ e ≠ f",
			func(a *Argument, V *Expr[Set[A]], T *Arrow2[A, A, Bool], f, e *Expr[Set[A]]) {
				a.Do(Unfold(EdgesDef), Unfold(DeleteEdgeDef))
				a.Iff()
				a.Forward(
					"a surviving edge is an original edge distinct from the deleted pair",
					func(b *Argument, survives Fact) {
						_, _, endpoints := b.Unpack2As[A, A](survives)
						b.Show(
							"the same endpoints witness original edge membership",
							By(Normalized, endpoints))
					})
				a.Backward(
					"an original edge distinct from the deleted pair survives",
					func(b *Argument, kept Fact) {
						parts := b.Conjuncts(
							kept,
							"original edge membership",
							"the pair differs from the deleted edge")
						_, _, endpoints := b.Unpack2As[A, A](parts[0])
						b.Show(
							"the original endpoints still give an adjacency",
							By(parts[1], endpoints))
					})
			})
		replaceDeleted := ctx.Lemma(Statement{
			Binders: "∀V:set(A). ∀R:(A → A → bool). ∀u v:A.",
			Hypotheses: []string{
				"symmetric_on(V, R)",
				"u ∈ V",
				"v ∈ V",
				"graph_reachable(V, «remaining», u, v)",
			},
			Conclusion: "∀a b:A. graph_reachable(V, R, a, b) ⇔ graph_reachable(V, «remaining», a, b)",
		}, func(
			c *Argument,
			V *Expr[Set[A]],
			R *Arrow2[A, A, Bool],
			u, v *Expr[A],
			symmetric, inU, inV, replacement Fact,
		) {
			pair := c.TermAs[Set[A]]("{u, v}")
			remaining := c.TermAs[Fun2[A, A, Bool]]("«remaining»")
			equivalent := c.Have(
				"reachability after deletion is an equivalence on the vertices",
				"equivalence_on(V, graph_reachable(V, «remaining»))",
				By(symmetric, DeleteEdgeSymmetric.At(V, R, pair), ReachableEquivalence.At(V, remaining)))
			reverse := c.Have(
				"the replacement walk can also be traversed in reverse",
				"graph_reachable(V, «remaining», v, u)",
				By(inU, inV, replacement, At(equivalence.SymmetricOn.Read(equivalent), u, v)))
			replaceStep := c.Have(
				"each original adjacency can be traversed after deletion",
				"∀x y:A. x ∈ V ∧ y ∈ V ∧ R(x, y) ⇒ graph_reachable(V, «remaining», x, y)",
				Derive(func(d *Argument) {
					x, y := d.FixAs[A](), d.FixAs[A]()
					adjacent := d.Assume()
					d.Cases(d.Term("{x, y} = {u, v}"))
					d.When(
						"use the replacement walk for an occurrence of the deleted edge",
						func(e *Argument, samePair Fact) {
							orientation := e.Have(
								"the pair determines the endpoints up to reversal",
								"(x = u ∧ y = v) ∨ (x = v ∧ y = u)",
								BySets(samePair))
							e.Show(
								"traverse the replacement walk in the matching direction",
								By(orientation, replacement, reverse))
						})
					d.Otherwise(
						"every other adjacency survives",
						func(e *Argument, otherPair Fact) {
							e.Show(
								"the surviving adjacency gives a walk of one edge",
								By(otherPair, adjacent, DeleteEdgeDef.At(R, pair, x, y), AdjacentReachable.At(V, remaining, x, y)))
						})
				}))
			originalStep := c.Have(
				"each surviving adjacency is also traversable in the original graph",
				"∀x y:A. x ∈ V ∧ y ∈ V ∧ «remaining»(x, y) ⇒ graph_reachable(V, R, x, y)",
				Derive(func(d *Argument) {
					x, y := d.FixAs[A](), d.FixAs[A]()
					survives := d.Assume()
					d.Show(
						"deletion retains only original adjacencies",
						By(survives, DeleteEdgeDef.At(R, pair, x, y), AdjacentReachable.At(V, R, x, y)))
				}))
			a, b := c.FixAs[A](), c.FixAs[A]()
			c.Iff()
			c.Forward(
				"replace each occurrence of the deleted edge along the walk",
				func(d *Argument, walk Fact) {
					d.Show(
						"the replacement walks join the original endpoints",
						By(replaceStep, walk, ReachableLift.At(V, R, remaining, a, b)))
				})
			c.Backward(
				"the surviving walk uses only original edges",
				func(d *Argument, walk Fact) {
					d.Show(
						"the surviving walk also joins the endpoints in the original graph",
						By(originalStep, walk, ReachableLift.At(V, remaining, R, a, b)))
				})
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			V *Expr[Set[A]],
			R *Arrow2[A, A, Bool],
			finiteV, simple Fact,
		) {
			originalEdges := a.TermAs[Set[Set[A]]]("graph_edges(V, R)")
			nonempty := a.Have(
				"the original graph supplies a feasible edge count",
				"∃n:num. «feasibleCount»(n)",
				Witness(a.TermAs[Nat]("card(graph_edges(V, R))")),
				Witness(R),
				By(simple, set_order.SubsetRefl.At(originalEdges)))
			_, minimum := a.ObtainAs[Nat](
				"choose the least feasible edge count",
				"∃k:num. «feasibleCount»(k) ∧ (∀m:num. m < k ⇒ ¬«feasibleCount»(m))",
				By(nonempty, nat_order.WellOrdering.At(a.TermAs[Set[Nat]]("«feasibleCount»"))))
			counts := a.Conjuncts(
				minimum,
				"a graph attains the minimum",
				"every feasible count is at least the minimum")
			T, chosen := a.UnpackAs[Fun2[A, A, Bool]](counts[0], "T")
			a.Take(T)
			a.Do(SplitConj(
				Case(
					"the minimizing graph is a simple spanning subgraph",
					By(chosen)),
				Case(
					"every edge of the minimizing graph separates its endpoints",
					Derive(func(b *Argument) {
						parts := b.Conjuncts(
							chosen,
							"the minimizing graph is simple",
							"its edges are original",
							"it preserves reachability",
							"its edge count is minimal")
						u, v := b.FixAs[A]("u"), b.FixAs[A]("v")
						edge := b.Assume()
						negated := b.SupposeNot()
						replacement := b.Have(
							"suppose a walk joins the endpoints after deletion",
							"graph_reachable(V, graph_delete_edge(T, {u, v}), u, v)",
							By(negated))
						pair := b.TermAs[Set[A]]("{u, v}")
						remaining := b.TermAs[Fun2[A, A, Bool]]("graph_delete_edge(T, {u, v})")
						edges := b.TermAs[Set[Set[A]]]("graph_edges(V, T)")
						remainingEdges := b.TermAs[Set[Set[A]]]("graph_edges(V, graph_delete_edge(T, {u, v}))")
						remainingCount := b.TermAs[Nat]("card(graph_edges(V, graph_delete_edge(T, {u, v})))")
						symmetric := b.Have(
							"the minimizing graph has symmetric adjacency",
							"symmetric_on(V, T)",
							By(parts[0], Symmetric.At(V, T)))
						loopless := b.Have(
							"deletion cannot introduce a loop",
							"∀x:A. x ∈ V ⇒ ¬graph_delete_edge(T, {u, v})(x, x)",
							Derive(func(c *Argument) {
								x := c.FixAs[A]()
								vertex := c.Assume()
								c.Show(
									"a loop after deletion would be an original loop",
									By(parts[0], vertex, Loopless.At(V, T, x), DeleteEdgeDef.At(T, pair, x, x)))
							}))
						simpleAfter := b.Have(
							"deletion preserves simplicity",
							"simple_graph_on(V, graph_delete_edge(T, {u, v}))",
							By(symmetric, loopless, DeleteEdgeSymmetric.At(V, T, pair), SimpleGraphOn.At(V, remaining)))
						subset := b.Have(
							"every surviving edge belongs to the minimizing graph",
							"graph_edges(V, graph_delete_edge(T, {u, v})) ⊆ graph_edges(V, T)",
							Simp(Fwd(set_basic.SubsetDef)),
							Derive(func(c *Argument) {
								e := c.FixAs[Set[A]]("e")
								survives := c.Assume()
								c.Show(
									"the endpoints witnessed an edge before deletion",
									By(survives, At(edgesAfterDeletion, V, T, pair, e)))
							}))
						contained := b.Have(
							"the surviving edges also belong to the original graph",
							"graph_edges(V, graph_delete_edge(T, {u, v})) ⊆ graph_edges(V, R)",
							By(subset, parts[1], set_order.SubsetTrans.At(remainingEdges, edges, originalEdges)))
						reach := b.Have(
							"the replacement walk preserves reachability from the original graph",
							Statement{
								Binders:    "∀p q:A.",
								Hypotheses: []string{"p ∈ V", "q ∈ V"},
								Conclusion: "graph_reachable(V, R, p, q) ⇔ graph_reachable(V, graph_delete_edge(T, {u, v}), p, q)",
							},
							Derive(func(c *Argument) {
								p, q := c.FixAs[A](), c.FixAs[A]()
								vertices := c.Assume()
								c.Show(
									"reachability agrees through the minimizing graph",
									By(vertices, symmetric, edge, replacement, parts[2].At(p, q), At(replaceDeleted, V, T, u, v, p, q)))
							}))
						before := b.Have(
							"the chosen pair is an edge of the minimizing graph",
							"{u, v} ∈ graph_edges(V, T)",
							Simp(Fwd(EdgesDef)),
							BySets(edge))
						removed := b.Have(
							"the chosen pair is absent after deletion",
							"{u, v} ∉ graph_edges(V, graph_delete_edge(T, {u, v}))",
							By(At(edgesAfterDeletion, V, T, pair, pair)))
						proper := b.Have(
							"the deleted edge makes the inclusion proper",
							"graph_edges(V, graph_delete_edge(T, {u, v})) ⊊ graph_edges(V, T)",
							Simp(Fwd(set_basic.ProperSubsetDef.Inst[Set[A]]())),
							By(subset, before, removed))
						finiteEdges := b.Have(
							"finitely many vertices give finitely many edges",
							"finite(graph_edges(V, T))",
							By(finiteV, EdgesFinite.At(V, T)))
						smaller := b.Have(
							"the proper subset of edges has fewer than k edges",
							"card(graph_edges(V, graph_delete_edge(T, {u, v}))) < k",
							By(finiteEdges, proper, parts[3], cardinality.CardPsubset.At(remainingEdges, edges)))
						feasible := b.Have(
							"the graph after deletion realizes that smaller count",
							"«feasibleCount»(card(graph_edges(V, graph_delete_edge(T, {u, v}))))",
							Witness(remaining),
							By(simpleAfter, contained, reach))
						b.Show(
							"the smaller feasible count contradicts minimality",
							By(smaller, feasible, counts[1].At(remainingCount)))
					})),
			))
		})
	}),
})}

// SpanningTreeExists — a finite nonempty connected simple graph has a spanning
// tree: a spanning forest keeps every connection, and in a forest each edge is
// a bridge.
var SpanningTreeExists = spanningTreeExistsThm{family.Add(registry.ProofEntry{
	Name: "SpanningTreeExists",
	Key:  "prop_e6fdfc1588bc1520",
	Build: family.Theorem(Statement{
		Binders: "∀V:set(A). ∀R:(A → A → bool).",
		Hypotheses: []string{
			"finite(V)",
			"V ≠ ∅",
			"simple_graph_on(V, R)",
			"graph_connected(V, R)",
		},
		Conclusion: "∃T:(A → A → bool). graph_tree(V, T) ∧ graph_edges(V, T) ⊆ graph_edges(V, R)",
	}, func(
		a *Argument,
		V *Expr[Set[A]],
		R *Arrow2[A, A, Bool],
		finite, nonempty, simple, connected Fact,
	) {
		T, forest := a.ObtainAs[Fun2[A, A, Bool]](
			"take a spanning forest of the graph",
			"∃T:(A → A → bool). "+
				"    simple_graph_on(V, T) ∧ "+
				"    graph_edges(V, T) ⊆ graph_edges(V, R) ∧ "+
				"    (∀u v:A. u ∈ V ∧ v ∈ V ⇒ (graph_reachable(V, R, u, v) ⇔ graph_reachable(V, T, u, v))) ∧ "+
				"    (∀u v:A. u ∈ V ∧ v ∈ V ∧ T(u, v) ⇒ ¬graph_reachable(V, graph_delete_edge(T, {u, v}), u, v))",
			By(finite, simple, SpanningForest.At(V, R)))
		parts := a.Conjuncts(
			forest,
			"the forest is a simple graph",
			"its edges are edges of the graph",
			"it connects whatever the graph connects",
			"deleting one of its edges separates the ends")
		forestConnected := a.Have(
			"the forest is connected, as the graph is",
			"graph_connected(V, T)",
			By(connected, parts[2], ConnectedDef.At(V, R), ConnectedDef.At(V, T)))
		bridges := a.Have(
			"deleting any edge of the forest disconnects it",
			"∀e:set(A). e ∈ graph_edges(V, T) ⇒ ¬graph_connected(V, graph_delete_edge(T, e))",
			Derive(func(b *Argument) {
				b.FixAs[Set[A]]("e")
				edge := b.Assume()
				u, v, ends := b.Obtain2As[A, A](
					"e joins u to v in the forest",
					"∃u v:A. u ∈ V ∧ v ∈ V ∧ T(u, v) ∧ e = {u, v}",
					BySets(edge, EdgesDef.At(V, T)))
				separated := b.Have(
					"without e, u no longer reaches v",
					"¬graph_reachable(V, graph_delete_edge(T, e), u, v)",
					By(Normalized, ends, parts[3].At(u, v)))
				b.Show(
					"so the forest without e is not connected",
					By(ends, separated, ConnectedDef.At(V, b.TermAs[Fun2[A, A, Bool]]("graph_delete_edge(T, e)"))))
			}))
		a.Take(T)
		a.Show(
			"a connected simple forest is a spanning tree",
			By(nonempty, parts[0], parts[1], forestConnected, bridges, GraphTree.At(V, T)))
	}),
})}

// ConnectedEdgeCount — a finite connected simple graph has at least as many
// edges as vertices less one. A nonempty one has a spanning forest that keeps
// its reachability, so the forest is connected, and deleting any of its edges
// disconnects it: it is a tree, whose edges number one fewer than its
// vertices and are among the graph's.
var ConnectedEdgeCount = connectedEdgeCountThm{family.Add(registry.ProofEntry{
	Name: "ConnectedEdgeCount",
	Key:  "prop_540bf55d41b4ba2c",
	Build: family.Theorem(Statement{
		Binders:    "∀V:set(A). ∀R:(A → A → bool).",
		Hypotheses: []string{"finite(V)", "simple_graph_on(V, R)", "graph_connected(V, R)"},
		Conclusion: "card(V) ≤ card(graph_edges(V, R)) + 1",
	}, func(a *Argument, V *Expr[Set[A]], R *Arrow2[A, A, Bool], finiteV, simple, connected Fact) {
		a.Cases(a.TermAs[Bool]("V = ∅"))
		a.When(
			"the empty graph has zero vertices",
			func(b *Argument, empty Fact) {
				b.Show(
					"zero is at most the edge count plus one",
					ByArith(empty, cardinality.CardClauses.Inst[A]()))
			})
		a.Otherwise(
			"a spanning tree supplies enough edges",
			func(b *Argument, nonempty Fact) {
				T, forest := b.ObtainAs[Fun2[A, A, Bool]](
					"take a spanning forest with the same reachability as the graph",
					"∃T:(A → A → bool). "+
						"    simple_graph_on(V, T) ∧ "+
						"    graph_edges(V, T) ⊆ graph_edges(V, R) ∧ "+
						"    (∀x y:A. x ∈ V ∧ y ∈ V ⇒ (graph_reachable(V, R, x, y) ⇔ graph_reachable(V, T, x, y))) ∧ "+
						"    (∀x y:A. x ∈ V ∧ y ∈ V ∧ T(x, y) ⇒ ¬graph_reachable(V, graph_delete_edge(T, {x, y}), x, y))",
					By(finiteV, simple, SpanningForest.At(V, R)))
				parts := b.Conjuncts(
					forest,
					"the forest is simple",
					"its edges are original edges",
					"the forest preserves reachability",
					"each forest edge separates its endpoints when deleted")
				connectedForest := b.Have(
					"the forest is connected because it preserves reachability",
					"graph_connected(V, T)",
					Simp(Fwd(ConnectedDef.Inst[A]())),
					Derive(func(c *Argument) {
						u, v := c.FixAs[A]("u"), c.FixAs[A]("v")
						vertices := c.Assume()
						c.Show(
							"a source walk gives a forest walk between these vertices",
							By(vertices, connected, parts[2].At(u, v), ConnectedDef.At(V, R)))
					}))
				essentialEdges := b.Have(
					"deleting any forest edge disconnects the forest",
					"∀e:set(A). e ∈ graph_edges(V, T) ⇒ ¬graph_connected(V, graph_delete_edge(T, e))",
					Derive(func(c *Argument) {
						c.FixAs[Set[A]]("e")
						edge := c.Assume()
						u, v, endpoints := c.Obtain2As[A, A](
							"take the endpoints of the deleted edge",
							"∃u v:A. u ∈ V ∧ v ∈ V ∧ T(u, v) ∧ e = {u, v}",
							BySets(edge, EdgesDef.At(V, T)))
						remainder := c.TermAs[Fun2[A, A, Bool]]("graph_delete_edge(T, e)")
						c.Show(
							"the endpoints are no longer reachable from each other",
							By(endpoints, parts[3].At(u, v), ConnectedDef.At(V, remainder)))
					}))
				tree := b.Have(
					"the nonempty spanning forest is a tree",
					"graph_tree(V, T)",
					By(parts[0], nonempty, connectedForest, essentialEdges, GraphTree.At(V, T)))
				subsetCount := b.Have(
					"the tree has at most as many edges as the whole graph",
					"card(graph_edges(V, T)) ≤ card(graph_edges(V, R))",
					By(
						finiteV,
						parts[1],
						EdgesFinite.At(V, R),
						cardinality.CardSubset.At(
							b.TermAs[Set[Set[A]]]("graph_edges(V, T)"), b.TermAs[Set[Set[A]]]("graph_edges(V, R)"))))
				b.Show(
					"the tree has one more vertex than edge",
					ByArith(finiteV, tree, subsetCount, TreeEdgeCount.At(V, T)))
			})
	}),
})}
