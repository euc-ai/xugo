package panel_naming

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/certified_separator/panel_certificate"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/certified_separator/port_tree_label"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/port_map"
	"github.com/euc-ai/xugo/library/proofs/graph/simple_graph"
	"github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/relations/well_founded"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/registry"
)

// MarkedNamesLocal — the naming test reads the rows behind the ports only at the four ports:
// every clause reads the reverse ports, the marks and the labels below 4, the parent port among
// them, so two readings that agree there pass together.
var MarkedNamesLocal = markedNamesLocalThm{family.Add(registry.ProofEntry{
	Name: "MarkedNamesLocal",
	Key:  "prop_b1955299ce14851c",
	Build: family.Theorem(
		"∀M n B:num. port_test_local(port_name_test(M, n, B))",
		func(arg *Argument, M, n, B *Expr[Nat]) {
			arg.Do(Simp(Fwd(panel_certificate.PortTestLocalDef), Fwd(PortNameTestDef)))
			arg.FixAs[Nat]("a")
			x := arg.FixAs[Nat]("x")
			P, _, Z :=
				arg.FixAs[Fun[Nat, Nat]]("P"), arg.FixAs[Fun[Nat, Nat]]("Q"), arg.FixAs[Fun[Nat, Nat]]("Z")
			P2, _, Z2 :=
				arg.FixAs[Fun[Nat, Nat]]("P'"), arg.FixAs[Fun[Nat, Nat]]("Q'"), arg.FixAs[Fun[Nat, Nat]]("Z'")
			given := arg.Conjuncts(
				arg.Assume(),
				"the reverse ports agree at the four ports",
				"the marks agree there",
				"the labels agree there",
				"the mark is at most n",
				"the name is below M",
				"the depth drops by at most one across a port",
				"the vertex of mark 1 has depth 0",
				"port 0",
				"name 0",
				"and counts n",
				"elsewhere the parent port is a port",
				"leading one level up",
				"and no earlier port does",
				"the size adds the children's",
				"the count adds the children's",
				"a child's name follows its parent's",
				"port 0 of a marked vertex leads back to port 0",
				"behind which the vertex's own name is read")
			reverse, labels, test := given[0], given[2], given[3:]
			starts := arg.Have(
				"up to the last port the starts read alike",
				"∀i:num. i ≤ 4 ⇒ «start»(x, P', Z', i) = «start»(x, P, Z, i)",
				Derive(func(b *Argument) {
					b.FixAs[Nat]("i")
					upTo := b.Assume()
					termwise := b.Have(
						"each earlier port contributes alike",
						Statement{
							Binders: "∀j:num.",
							Hypotheses: []string{
								"j ∈ {j:num | j < i}",
							},
							Conclusion: "COND(port_child(B, x, P', Z', j), «total»(Z'(j)), 0) = " +
								"COND(port_child(B, x, P, Z, j), «total»(Z(j)), 0)",
						},
						Derive(func(c *Argument) {
							j := c.FixAs[Nat]("j")
							earlier := c.Assume()
							port := c.Have(
								"an earlier port is a port",
								"j < 4",
								ByArith(earlier, upTo))
							c.Show(
								"the readings agree there",
								Simp(Fwd(port_tree_label.PortChildDef)),
								By(GroupPremises(port, reverse.At(j)), GroupPremises(port, labels.At(j))))
						}))
					b.Show(
						"so do the sums",
						By(
							termwise,
							nat_sum.Congruence.At(
								b.TermAs[Set[Nat]]("{j:num | j < i}"),
								b.TermAs[Fun[Nat, Nat]]("λj:num. COND(port_child(B, x, P', Z', j), «total»(Z'(j)), 0)"),
								b.TermAs[Fun[Nat, Nat]]("λj:num. COND(port_child(B, x, P, Z, j), «total»(Z(j)), 0)"))))
				}))
			counts := arg.Have(
				"the counts of the children read alike",
				"nat_sum({i:num | i < 4}, λi:num. COND(port_child(B, x, P', Z', i), rem(Z'(i), B), 0)) = "+
					"nat_sum({i:num | i < 4}, λi:num. COND(port_child(B, x, P, Z, i), rem(Z(i), B), 0))",
				By(
					arg.Have(
						"each port contributes alike",
						Statement{
							Binders: "∀i:num.",
							Hypotheses: []string{
								"i ∈ {i:num | i < 4}",
							},
							Conclusion: "COND(port_child(B, x, P', Z', i), rem(Z'(i), B), 0) = " +
								"COND(port_child(B, x, P, Z, i), rem(Z(i), B), 0)",
						},
						Derive(func(b *Argument) {
							i := b.FixAs[Nat]("i")
							port := b.Assume()
							b.Show(
								"the readings agree there",
								Simp(Fwd(port_tree_label.PortChildDef)),
								By(port, reverse.At(i), labels.At(i)))
						})),
					nat_sum.Congruence.At(
						arg.TermAs[Set[Nat]]("{i:num | i < 4}"),
						arg.TermAs[Fun[Nat, Nat]]("λi:num. COND(port_child(B, x, P', Z', i), rem(Z'(i), B), 0)"),
						arg.TermAs[Fun[Nat, Nat]]("λi:num. COND(port_child(B, x, P, Z, i), rem(Z(i), B), 0)"))))
			zero := arg.TermAs[Nat]("0")
			zeroPort := arg.Have(
				"0 is a port",
				"0 < 4",
				ByArith())
			arg.Do(SplitConjAll(
				Case(
					"the mark is at most n",
					By(test[0])),
				Case(
					"the name is below M",
					By(test[1])),
				Case(
					"the depth drops by at most one across a port",
					Derive(func(b *Argument) {
						i := b.FixAs[Nat]("i")
						port := b.Assume()
						b.Show(
							"the labels agree at the port",
							By(Normalized, GroupPremises(port, labels.At(i)), GroupPremises(port, test[2].At(i))))
					})),
				Case(
					"the vertex of mark 1 has depth 0",
					By(test[3])),
				Case(
					"port 0",
					By(test[4])),
				Case(
					"name 0",
					By(test[5])),
				Case(
					"and counts n",
					By(test[6])),
				Case(
					"elsewhere the parent port is a port",
					By(test[7])),
				Case(
					"leading one level up, as the labels agree there",
					Derive(func(b *Argument) {
						other := b.Assume()
						up := b.TermAs[Nat]("«port»(x)")
						port := b.Have(
							"the parent port is a port",
							"«port»(x) < 4",
							By(other, test[7]))
						b.Show(
							"the label behind it is as it was",
							By(other, test[8], GroupPremises(port, labels.At(up))))
					})),
				Case(
					"and no earlier port does, the labels agreeing there",
					Derive(func(b *Argument) {
						other := b.Assume()
						i := b.FixAs[Nat]("i")
						before := b.Assume()
						port := b.Have(
							"an earlier port is a port",
							"i < 4",
							ByArith(other, before, test[7]))
						b.Show(
							"and reads alike",
							By(other, before, test[9], GroupPremises(port, labels.At(i))))
					})),
				Case(
					"the size adds the children's",
					By(
						test[10],
						GroupPremises(arg.Have(
							"4 is the last port",
							"4 ≤ 4",
							ByArith()), starts.At(arg.TermAs[Nat]("4"))))),
				Case(
					"the count adds the children's",
					By(test[11], counts)),
				Case(
					"a child's name follows its parent's",
					Derive(func(b *Argument) {
						i := b.FixAs[Nat]("i")
						child := b.Conjuncts(
							b.Assume(),
							"i is a port",
							"under the second reading it leads one level down")
						first := b.Have(
							"so it leads one level down under the first reading",
							"port_child(B, x, P, Z, i)",
							By(
								child[1],
								GroupPremises(child[0], reverse.At(i)),
								GroupPremises(child[0], labels.At(i)),
								port_tree_label.PortChildDef.At(B, x, P, Z, i),
								port_tree_label.PortChildDef.At(B, x, P2, Z2, i)))
						upTo := b.Have(
							"a port is at most the last",
							"i ≤ 4",
							ByArith(child[0]))
						b.Show(
							"its name follows its parent's by the same start",
							By(
								GroupPremises(child[0], labels.At(i)),
								GroupPremises(child[0], first, test[12].At(i)),
								GroupPremises(upTo, starts.At(i))))
					})),
				Case(
					"port 0 of a marked vertex leads back to port 0",
					By(Normalized, test[13], GroupPremises(zeroPort, reverse.At(zero)))),
				Case(
					"behind which the vertex's own name is read",
					By(Normalized, test[14], GroupPremises(zeroPort, labels.At(zero))))))
		}),
})}

// MarkedNamesRooted — on a port map whose labeling passes the naming test at
// every vertex, every vertex reaches a vertex of mark 1. Away from the mark 1 the test names
// a parent port, behind which lies a vertex of V one level up, so a neighbour;
// descending along the parent ports (ParentInduction) carries reachability up
// from a vertex of mark 1.
var MarkedNamesRooted = markedNamesRootedThm{family.Add(registry.ProofEntry{
	Name: "MarkedNamesRooted",
	Key:  "prop_d9fa784c233c7ce0",
	Build: family.Theorem(Statement{
		Binders: "∀M n B:num. " +
			"∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀ρ y:(num → num). " +
			"∀u:num.",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"«named»(y)",
			"u ∈ V",
		},
		Conclusion: "∃r:num. r ∈ V ∧ ρ(r) = 1 ∧ graph_reachable(V, port_simple(σ), u, r)",
	}, func(
		a *Argument,
		M, n, B *Expr[Nat],
		V *Expr[Set[Nat]],
		σ *Arrow[portDart, portDart],
		ρ, y *Arrow[Nat, Nat],
		u *Expr[Nat],
		portMap, namedY, start Fact,
	) {
		named := a.Unfolded(namedY, PortNameTestDef)
		graph := a.TermAs[Fun2[Nat, Nat, Bool]]("port_simple(σ)")
		up := a.Have(
			"away from the mark 1 the parent lies in V, one level up, and is reached",
			Statement{
				Binders: "∀w:num.",
				Hypotheses: []string{
					"w ∈ V",
					"ρ(w) ≠ 1",
				},
				Conclusion: "«far»(w, «port»(y(w))) ∈ V ∧ " +
					"«depth»(y(«far»(w, «port»(y(w))))) + 1 = «depth»(y(w)) ∧ " +
					"graph_reachable(V, port_simple(σ), w, «far»(w, «port»(y(w))))",
			},
			Derive(func(b *Argument) {
				w := b.FixAs[Nat]("w")
				given := b.Assume()
				port := b.TermAs[Nat]("«port»(y(w))")
				parent := b.TermAs[Nat]("«far»(w, «port»(y(w)))")
				parentPort := b.Have(
					"the test names a parent port behind which lies a vertex of V one level up",
					"«port»(y(w)) < 4 ∧ "+
						"«far»(w, «port»(y(w))) ∈ V ∧ "+
						"«depth»(y(«far»(w, «port»(y(w))))) + 1 = «depth»(y(w)) ∧ "+
						"«far»(w, «port»(y(w))) ≠ w",
					ByArith(given, named.At(w), portMap, port_map.PortMapDart.At(V, σ, w, port)))
				b.Show(
					"another vertex behind a port is a neighbour",
					By(
						given,
						parentPort,
						simple_graph.AdjacentReachable.At(V, graph, w, parent),
						port_map.PortSimpleDef.At(σ, w, parent),
						port_map.PortStepDef.At(σ, w, parent)))
			}))
		base := a.Have(
			"a vertex of mark 1 reaches itself",
			"∀w:num. w ∈ V ∧ ρ(w) = 1 ⇒ ∃r:num. r ∈ V ∧ ρ(r) = 1 ∧ graph_reachable(V, port_simple(σ), w, r)",
			Derive(func(b *Argument) {
				w := b.FixAs[Nat]("w")
				given := b.Assume()
				b.Take(w)
				b.Show(
					"reachability is reflexive",
					By(given, simple_graph.ReachableReflexive.At(V, graph, w)))
			}))
		step := a.Have(
			"a vertex of mark 1 the parent reaches is reached from the child",
			Statement{
				Binders: "∀w:num.",
				Hypotheses: []string{
					"w ∈ V",
					"ρ(w) ≠ 1",
					"∃r:num. r ∈ V ∧ ρ(r) = 1 ∧ graph_reachable(V, port_simple(σ), «far»(w, «port»(y(w))), r)",
				},
				Conclusion: "∃r:num. r ∈ V ∧ ρ(r) = 1 ∧ graph_reachable(V, port_simple(σ), w, r)",
			},
			Derive(func(b *Argument) {
				w := b.FixAs[Nat]("w")
				given := b.Conjuncts(
					b.Assume(),
					"w lies in V",
					"w is not of mark 1",
					"its parent reaches a vertex of mark 1")
				r, root := b.UnpackAs[Nat](given[2], "r")
				b.Take(r)
				b.Show(
					"through the parent",
					By(
						root,
						up.At(w),
						given[0],
						given[1],
						simple_graph.ReachableTransitive.At(V, graph, w, b.TermAs[Nat]("«far»(w, «port»(y(w)))"), r)))
			}))
		a.Show(
			"descend along the parent ports",
			By(
				up,
				base,
				step,
				start,
				well_founded.ParentInduction.At(
					V,
					a.TermAs[Set[Nat]]("λw:num. ρ(w) = 1"),
					a.TermAs[Fun[Nat, Nat]]("λw:num. «far»(w, «port»(y(w)))"),
					a.TermAs[Fun[Nat, Nat]]("λw:num. «depth»(y(w))"),
					a.TermAs[Set[Nat]]("λw:num. ∃r:num. r ∈ V ∧ ρ(r) = 1 ∧ graph_reachable(V, port_simple(σ), w, r)"),
					u)))
	}),
})}

// MarkedNamesSound — on a port map with exactly one vertex of mark 1, a
// labeling that passes the naming test at every vertex certifies the panel:
// the map is connected, the names are distinct and below M, every mark is at
// most n, n vertices are marked, and port 0 of each marked vertex is open.
// Every vertex reaches a vertex of mark 1 (MarkedNamesRooted), the one vertex
// r; the parent ports make V a tree under r, so the sizes and the counts of
// marked vertices sum at r over the whole tree (MarkedTreeSums), where the
// size is card(V) and the count is n; the names then number the tree
// (MarkedTreeNumbering), and port 0 of a marked vertex leads to a vertex with
// its name, which is the vertex itself.
var MarkedNamesSound = markedNamesSoundThm{family.Add(registry.ProofEntry{
	Name: "MarkedNamesSound",
	Key:  "prop_d8b4b5663d0df692",
	Build: family.Theorem(Statement{
		Binders: "∀M n B:num. ∀V:set(num). ∀σ:(prod(num, num) → prod(num, num)). ∀ρ y:(num → num).",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"0 < B",
			"card({v:num | v ∈ V ∧ ρ(v) = 1}) = 1",
			"«named»(y)",
		},
		Conclusion: "graph_connected(V, port_simple(σ)) ∧ " +
			"port_names(V, M, λv:num. «root»(y(v))) ∧ " +
			"(∀v:num. v ∈ V ⇒ ρ(v) ≤ n) ∧ " +
			"card({v:num | v ∈ V ∧ ρ(v) ≠ 0}) = n ∧ " +
			"(∀v:num. v ∈ V ∧ ρ(v) ≠ 0 ⇒ σ((v, 0)) = (v, 0))",
	}, func(
		a *Argument,
		M, n, B *Expr[Nat],
		V *Expr[Set[Nat]],
		σ *Arrow[portDart, portDart],
		ρ, y *Arrow[Nat, Nat],
		portMap, positive, single, namedY Fact,
	) {
		named := a.Unfolded(namedY, PortNameTestDef)
		marks := a.TermAs[Set[Nat]]("{v:num | v ∈ V ∧ ρ(v) = 1}")
		name := a.TermAs[Fun[Nat, Nat]]("λv:num. «root»(y(v))")
		graph := a.TermAs[Fun2[Nat, Nat, Bool]]("port_simple(σ)")
		finite := a.Have(
			"V is finite",
			"finite(V)",
			By(portMap, port_map.PortMapOnDef.At(V, σ)))
		finiteMarks := a.Have(
			"so is the set of its vertices of mark 1",
			"finite({v:num | v ∈ V ∧ ρ(v) = 1})",
			By(finite, finite_set.FiniteRestrict.At(V, a.TermAs[Fun[Nat, Bool]]("λv:num. ρ(v) = 1"))))
		some := a.Have(
			"a set of one vertex is not empty",
			"{v:num | v ∈ V ∧ ρ(v) = 1} ≠ ∅",
			ByArith(finiteMarks, single, cardinality.CardEqZero.At(marks)))
		r, rMark := a.ObtainAs[Nat](
			"so some vertex r has mark 1",
			"∃r:num. r ∈ V ∧ ρ(r) = 1",
			BySets(some))
		just := a.Have(
			"a set of one vertex holding r is r alone",
			"{v:num | v ∈ V ∧ ρ(v) = 1} = {r}",
			By(finiteMarks, rMark, single, cardinality.CardOneSingleton.At(marks, r)))
		alone := a.Have(
			"so r is the only vertex of mark 1",
			"∀v:num. v ∈ V ∧ ρ(v) = 1 ⇒ v = r",
			BySets(just))
		bounded := a.Have(
			"the test bounds every mark by n",
			"∀v:num. v ∈ V ⇒ ρ(v) ≤ n",
			Derive(func(b *Argument) {
				v := b.FixAs[Nat]("v")
				b.Show(
					"the first clause of the test at v",
					By(b.Assume(), named.At(v)))
			}))
		belowM := a.Have(
			"and every name by M",
			"∀v:num. v ∈ V ⇒ «root»(y(v)) < M",
			Derive(func(b *Argument) {
				v := b.FixAs[Nat]("v")
				b.Show(
					"the second clause of the test at v",
					By(b.Assume(), named.At(v)))
			}))
		atRoot := a.Have(
			"r, of mark 1, has depth 0, name 0 and count n",
			"«depth»(y(r)) = 0 ∧ «root»(y(r)) = 0 ∧ rem(y(r), B) = n",
			By(rMark, named.At(r)))
		parent := a.Have(
			"every other vertex names a parent port leading one level up",
			"∀w:num. w ∈ V ∧ w ≠ r ⇒ «port»(y(w)) < 4 ∧ «depth»(y(«far»(w, «port»(y(w))))) + 1 = «depth»(y(w))",
			Derive(func(b *Argument) {
				w := b.FixAs[Nat]("w")
				b.Show(
					"its mark is not 1",
					By(b.Assume(), alone.At(w), named.At(w)))
			}))
		totals := a.Have(
			"each total is one more than the totals of the children",
			"∀u:num. u ∈ V ⇒ «total»(y(u)) = «start»(y(u), λi:num. snd(σ((u, i))), λi:num. y(«far»(u, i)), 4)",
			Derive(func(b *Argument) {
				u := b.FixAs[Nat]("u")
				b.Show(
					"the size clause of the test at u",
					By(b.Assume(), named.At(u)))
			}))
		counts := a.Have(
			"each count adds the mark of its vertex to the counts of the children",
			Statement{
				Binders:    "∀u:num.",
				Hypotheses: []string{"u ∈ V"},
				Conclusion: "rem(y(u), B) = " +
					"COND(ρ(u) ≠ 0, 1, 0) + " +
					"nat_sum({i:num | i < 4}, " +
					"    λi:num. " +
					"        COND(port_child(B, y(u), λi:num. snd(σ((u, i))), λi:num. y(«far»(u, i)), i), " +
					"            rem(y(«far»(u, i)), B), " +
					"            0))",
			},
			Derive(func(b *Argument) {
				u := b.FixAs[Nat]("u")
				b.Show(
					"the count clause of the test at u",
					ByArith(b.Assume(), named.At(u)))
			}))
		prefix := a.Have(
			"a child's name follows its parent's by one more than the subtrees at the earlier ports",
			Statement{
				Binders: "∀u i:num.",
				Hypotheses: []string{
					"u ∈ V",
					"i < 4",
					"port_child(B, y(u), λi:num. snd(σ((u, i))), λi:num. y(«far»(u, i)), i)",
				},
				Conclusion: "«root»(y(«far»(u, i))) = " +
					"«root»(y(u)) + «start»(y(u), λi:num. snd(σ((u, i))), λi:num. y(«far»(u, i)), i)",
			},
			Derive(func(b *Argument) {
				u := b.FixAs[Nat]("u")
				b.FixAs[Nat]("i")
				given := b.Assume()
				b.Show(
					"the naming clause of the test at u",
					By(given, named.At(u)))
			}))
		size := a.Have(
			"the subtree of r is all of V",
			"«total»(y(r)) = card(V)",
			By(
				portMap,
				positive,
				rMark,
				atRoot,
				parent,
				totals,
				finite,
				nat_sum.SumOfOnes.At(V),
				At(
					MarkedTreeSums,
					V,
					σ,
					y,
					a.TermAs[Fun[Nat, Nat]]("λv:num. «total»(y(v))"),
					a.TermAs[Fun[Nat, Nat]]("λv:num. 1"),
					B,
					r)))
		counted := a.Have(
			"the count at r is the number of marked vertices, which is n",
			"card({v:num | v ∈ V ∧ ρ(v) ≠ 0}) = n",
			By(
				portMap,
				positive,
				rMark,
				atRoot,
				parent,
				counts,
				finite,
				nat_sum.CountByIndicator.At(V, a.TermAs[Fun[Nat, Bool]]("λv:num. ρ(v) ≠ 0")),
				At(
					MarkedTreeSums,
					V,
					σ,
					y,
					a.TermAs[Fun[Nat, Nat]]("λv:num. rem(y(v), B)"),
					a.TermAs[Fun[Nat, Nat]]("λv:num. COND(ρ(v) ≠ 0, 1, 0)"),
					B,
					r)))
		distinct := a.Have(
			"the names number the vertices from 0 at r, so distinct vertices have distinct names",
			"injective_on(V, λv:num. «root»(y(v)))",
			By(portMap, rMark, atRoot, totals, size, prefix, At(MarkedTreeNumbering, V, σ, y, B, r)))
		reach := a.Have(
			"every vertex reaches r",
			"∀u:num. u ∈ V ⇒ graph_reachable(V, port_simple(σ), u, r)",
			Derive(func(b *Argument) {
				u := b.FixAs[Nat]("u")
				s, rooted := b.UnpackAs[Nat](
					GroupPremises(portMap, namedY, b.Assume(), At(MarkedNamesRooted, M, n, B, V, σ, ρ, y, u)),
					"s")
				b.Show(
					"the vertex of mark 1 it reaches is r",
					By(Normalized, rooted, alone.At(s)))
			}))
		symmetric := port_map.PortSimpleSymmetric.At(V, σ)
		back := a.Have(
			"r reaches every vertex, the graph being symmetric",
			"∀v:num. v ∈ V ⇒ graph_reachable(V, port_simple(σ), r, v)",
			Derive(func(b *Argument) {
				v := b.FixAs[Nat]("v")
				vIn := b.Assume()
				b.Show(
					"turn round the path from v",
					By(vIn, reach.At(v), portMap, symmetric, simple_graph.ReachableComponent.At(V, graph, v, r)))
			}))
		connected := a.Have(
			"so the map is connected through r",
			"graph_connected(V, port_simple(σ))",
			By(portMap, symmetric, rMark, back, simple_graph.ConnectedFromRoot.At(V, graph, r)))
		open := a.Have(
			"port 0 of a marked vertex is open",
			"∀v:num. v ∈ V ∧ ρ(v) ≠ 0 ⇒ σ((v, 0)) = (v, 0)",
			Derive(func(b *Argument) {
				v := b.FixAs[Nat]("v")
				given := b.Conjuncts(
					b.Assume(),
					"v lies in V",
					"v is marked")
				zero := b.TermAs[Nat]("0")
				back := b.Have(
					"port 0 of v leads back to port 0 of a vertex with the name of v",
					"snd(σ((v, 0))) = 0 ∧ «root»(y(«far»(v, 0))) = «root»(y(v)) ∧ «far»(v, 0) ∈ V",
					By(given[0], given[1], named.At(v), portMap, port_map.PortMapDart.At(V, σ, v, zero)))
				itself := b.Have(
					"which is v itself, the names being distinct",
					"«far»(v, 0) = v",
					By(back, given[0], distinct, functions.InjectiveOnDef.At(V, name)))
				b.Show(
					"σ sends (v, 0) to itself",
					By(Normalized, back, itself, pairs.PairEta.At(b.TermAs[portDart]("σ((v, 0))"))))
			}))
		a.Show(
			"so the map is connected, its names are distinct "+
				"names below M, and the marks are as the panel has them",
			By(
				connected,
				distinct,
				belowM,
				port_tree_label.PortNamesDef.At(V, M, name),
				bounded,
				counted,
				open))
	}),
})}

// MarkedNamesUnique — two labelings that pass the naming test at every vertex
// and vanish off V are equal. The depths agree: along one labeling's parent
// ports down to the vertex of mark 1 the other's depth grows by at most one a
// step, so each depth is at most the other (ParentInduction). The parent ports
// agree, both being the first port one level up. The sizes and the counts
// agree, both satisfying one recursion over the children (TreeSumsUnique). The
// names agree top-down from the vertex of mark 1, a child's name being its
// parent's plus the start of its port. A label is its five fields.
var MarkedNamesUnique = markedNamesUniqueThm{family.Add(registry.ProofEntry{
	Name: "MarkedNamesUnique",
	Key:  "prop_9d2e41e4e0fc63d4",
	Build: family.Sections(Statement{
		Binders: "∀M n B:num. ∀V:set(num). ∀σ:(prod(num, num) → prod(num, num)). ∀ρ y z:(num → num).",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"0 < B",
			"«named»(y)",
			"«named»(z)",
			"∀u:num. u ∉ V ⇒ y(u) = 0",
			"∀u:num. u ∉ V ⇒ z(u) = 0",
		},
		Conclusion: "y = z",
		Abbrev: Abbrev{
			// port_child and «start» read at a vertex of a labeling x of the map:
			// the parent of w lies behind its parent port; port j of v leads one
			// level below; and the names behind port j of v start at «start at».
			{Name: "parent at", Text: "λx:(num → num). λw:num. «far»(w, «port»(x(w)))"},
			{Name: "below at", Text: "λx:(num → num). λv j:num. " +
				"    port_child(B, x(v), λi:num. snd(σ((v, i))), λi:num. x(«far»(v, i)), j)"},
			{Name: "start at", Text: "λx:(num → num). λv j:num. " +
				"    «start»(x(v), λi:num. snd(σ((v, i))), λi:num. x(«far»(v, i)), j)"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		// The depth y records is at most the one z records: by induction along
		// z's parent ports, starting at the vertex of mark 1.
		depthsBelow := ctx.Lemma(Statement{
			Binders: "∀M n B:num. " +
				"∀V:set(num). " +
				"∀σ:(prod(num, num) → prod(num, num)). " +
				"∀ρ y z:(num → num). " +
				"∀u:num.",
			Hypotheses: []string{
				"∀w i:num. w ∈ V ∧ i < 4 ⇒ «far»(w, i) ∈ V",
				"«named»(y)",
				"«named»(z)",
				"u ∈ V",
			},
			Conclusion: "«depth»(y(u)) ≤ «depth»(z(u))",
		}, func(
			a *Argument,
			M, n, B *Expr[Nat],
			V *Expr[Set[Nat]],
			σ *Arrow[portDart, portDart],
			ρ, y, z *Arrow[Nat, Nat],
			u *Expr[Nat],
			nbr, namedY, namedZ, uIn Fact,
		) {
			openY, openZ := a.Unfolded(namedY, PortNameTestDef), a.Unfolded(namedZ, PortNameTestDef)
			parentOf := a.Have(
				"away from the mark 1, z's parent port leads one z-level "+
					"up into V, and y's depth drops by at most one across it",
				Statement{
					Binders: "∀w:num.",
					Hypotheses: []string{
						"w ∈ V",
						"ρ(w) ≠ 1",
					},
					Conclusion: "«parent at»(z, w) ∈ V ∧ " +
						"«depth»(z(«parent at»(z, w))) + 1 = «depth»(z(w)) ∧ " +
						"«depth»(y(w)) ≤ «depth»(y(«parent at»(z, w))) + 1",
				},
				Derive(func(b *Argument) {
					w := b.FixAs[Nat]("w")
					given := b.Assume()
					b.Show(
						"read both tests at w",
						By(given, openZ.At(w), openY.At(w), nbr.At(w, b.TermAs[Nat]("«port»(z(w))"))))
				}))
			atMark := a.Have(
				"at the mark 1 the depth under y is 0",
				"∀w:num. w ∈ V ∧ ρ(w) = 1 ⇒ «depth»(y(w)) ≤ «depth»(z(w))",
				Derive(func(b *Argument) {
					w := b.FixAs[Nat]("w")
					b.Show(
						"the test at the mark 1 sets it",
						ByArith(b.Assume(), openY.At(w)))
				}))
			passesUp := a.Have(
				"one level down, y's depth grows by at most one along z's parent port",
				Statement{
					Binders: "∀w:num.",
					Hypotheses: []string{
						"w ∈ V",
						"ρ(w) ≠ 1",
						"«depth»(y(«parent at»(z, w))) ≤ «depth»(z(«parent at»(z, w)))",
					},
					Conclusion: "«depth»(y(w)) ≤ «depth»(z(w))",
				},
				Derive(func(b *Argument) {
					w := b.FixAs[Nat]("w")
					b.Show(
						"at the parent the claim holds one level up",
						ByArith(b.Assume(), parentOf.At(w)))
				}))
			a.Show(
				"by induction along z's parent pointers",
				By(
					uIn,
					parentOf,
					atMark,
					passesUp,
					well_founded.ParentInduction.At(
						V,
						a.TermAs[Set[Nat]]("λw:num. ρ(w) = 1"),
						a.TermAs[Fun[Nat, Nat]]("«parent at»(z)"),
						a.TermAs[Fun[Nat, Nat]]("λw:num. «depth»(z(w))"),
						a.TermAs[Set[Nat]]("λw:num. «depth»(y(w)) ≤ «depth»(z(w))"),
						u)))
		})
		// With depths and ports agreeing, two families of totals that add a
		// weight to the totals behind the ports one level down agree: they are
		// the totals of TreeSumsUnique, the depth under y serving as the names.
		sumsAgree := ctx.Lemma(Statement{
			Binders: "∀B:num. " +
				"∀V:set(num). " +
				"∀σ:(prod(num, num) → prod(num, num)). " +
				"∀y z c S₁ S₂:(num → num). " +
				"∀u:num.",
			Hypotheses: []string{
				"port_map_on(V, σ)",
				"0 < B",
				"∀w:num. w ∈ V ⇒ «depth»(y(w)) = «depth»(z(w)) ∧ «port»(y(w)) = «port»(z(w))",
				"∀x:num. " +
					"    x ∈ V ⇒ " +
					"    S₁(x) = " +
					"    c(x) + nat_sum({i:num | i < 4}, λi:num. COND(«below at»(y, x, i), S₁(«far»(x, i)), 0))",
				"∀x:num. " +
					"    x ∈ V ⇒ " +
					"    S₂(x) = " +
					"    c(x) + nat_sum({i:num | i < 4}, λi:num. COND(«below at»(z, x, i), S₂(«far»(x, i)), 0))",
				"u ∈ V",
			},
			Conclusion: "S₁(u) = S₂(u)",
		}, func(
			a *Argument,
			B *Expr[Nat],
			V *Expr[Set[Nat]],
			σ *Arrow[portDart, portDart],
			y, z, c, S1, S2 *Arrow[Nat, Nat],
			u *Expr[Nat],
			mapOn, positive, agree, recursion1, recursion2, uIn Fact,
		) {
			fours := a.TermAs[Set[Nat]]("{i:num | i < 4}")
			sums1 := a.Have(
				"S₁ adds the totals behind the ports leading to another depth one level down under y",
				Statement{
					Binders: "∀x:num.",
					Hypotheses: []string{
						"x ∈ V",
					},
					Conclusion: "S₁(x) = " +
						"c(x) + " +
						"nat_sum({i:num | i < 4}, " +
						"    λi:num. " +
						"        COND(«depth»(y(«far»(x, i))) ≠ «depth»(y(x)) ∧ " +
						"            «depth»(y(«far»(x, i))) = «depth»(y(x)) + 1 ∧ " +
						"            «port»(y(«far»(x, i))) = snd(σ((x, i))), " +
						"            S₁(«far»(x, i)), " +
						"            0))",
				},
				Derive(func(b *Argument) {
					x := b.FixAs[Nat]("x")
					xIn := b.Assume()
					pointwise := b.Have(
						"a vertex one level down has another depth",
						Statement{
							Binders: "∀i:num.",
							Hypotheses: []string{
								"i ∈ {i:num | i < 4}",
							},
							Conclusion: "COND(«depth»(y(«far»(x, i))) ≠ «depth»(y(x)) ∧ " +
								"    «depth»(y(«far»(x, i))) = «depth»(y(x)) + 1 ∧ " +
								"    «port»(y(«far»(x, i))) = snd(σ((x, i))), " +
								"    S₁(«far»(x, i)), " +
								"    0) = " +
								"COND(«below at»(y, x, i), S₁(«far»(x, i)), 0)",
						},
						Derive(func(d *Argument) {
							d.FixAs[Nat]("i")
							d.Assume()
							d.Show(
								"a number one more than another differs from it",
								Simp(Fwd(port_tree_label.PortChildDef)),
								ByArith())
						}))
					b.Show(
						"so the sums agree",
						By(
							xIn,
							recursion1.At(x),
							pointwise,
							nat_sum.Congruence.At(
								fours,
								b.TermAs[Fun[Nat, Nat]](
									"λi:num. "+
										"    COND(«depth»(y(«far»(x, i))) ≠ «depth»(y(x)) ∧ "+
										"        «depth»(y(«far»(x, i))) = «depth»(y(x)) + 1 ∧ "+
										"        «port»(y(«far»(x, i))) = snd(σ((x, i))), "+
										"        S₁(«far»(x, i)), "+
										"        0)"),
								b.TermAs[Fun[Nat, Nat]]("λi:num. COND(«below at»(y, x, i), S₁(«far»(x, i)), 0)"))))
				}))
			sums2 := a.Have(
				"so does S₂, its ports one level down under z being those under y",
				Statement{
					Binders: "∀x:num.",
					Hypotheses: []string{
						"x ∈ V",
					},
					Conclusion: "S₂(x) = " +
						"c(x) + " +
						"nat_sum({i:num | i < 4}, " +
						"    λi:num. " +
						"        COND(«depth»(y(«far»(x, i))) ≠ «depth»(y(x)) ∧ " +
						"            «depth»(y(«far»(x, i))) = «depth»(y(x)) + 1 ∧ " +
						"            «port»(y(«far»(x, i))) = snd(σ((x, i))), " +
						"            S₂(«far»(x, i)), " +
						"            0))",
				},
				Derive(func(b *Argument) {
					x := b.FixAs[Nat]("x")
					xIn := b.Assume()
					pointwise := b.Have(
						"depths and ports agree at x and behind each of its ports",
						Statement{
							Binders: "∀i:num.",
							Hypotheses: []string{
								"i ∈ {i:num | i < 4}",
							},
							Conclusion: "COND(«depth»(y(«far»(x, i))) ≠ «depth»(y(x)) ∧ " +
								"    «depth»(y(«far»(x, i))) = «depth»(y(x)) + 1 ∧ " +
								"    «port»(y(«far»(x, i))) = snd(σ((x, i))), " +
								"    S₂(«far»(x, i)), " +
								"    0) = " +
								"COND(«below at»(z, x, i), S₂(«far»(x, i)), 0)",
						},
						Derive(func(d *Argument) {
							i := d.FixAs[Nat]("i")
							port := d.Assume()
							d.Show(
								"the vertex behind port i lies in V",
								Simp(Fwd(port_tree_label.PortChildDef)),
								ByArith(
									port,
									xIn,
									mapOn,
									agree.At(x),
									agree.At(d.TermAs[Nat]("«far»(x, i)")),
									port_map.PortMapDart.At(V, σ, x, i)))
						}))
					b.Show(
						"so the sums agree",
						By(
							xIn,
							recursion2.At(x),
							pointwise,
							nat_sum.Congruence.At(
								fours,
								b.TermAs[Fun[Nat, Nat]](
									"λi:num. "+
										"    COND(«depth»(y(«far»(x, i))) ≠ «depth»(y(x)) ∧ "+
										"        «depth»(y(«far»(x, i))) = «depth»(y(x)) + 1 ∧ "+
										"        «port»(y(«far»(x, i))) = snd(σ((x, i))), "+
										"        S₂(«far»(x, i)), "+
										"        0)"),
								b.TermAs[Fun[Nat, Nat]]("λi:num. COND(«below at»(z, x, i), S₂(«far»(x, i)), 0)"))))
				}))
			a.Show(
				"two families of totals over one tree agree",
				By(
					sums1,
					sums2,
					positive,
					mapOn,
					uIn,
					port_tree_label.TreeSumsUnique.At(
						V, σ, a.TermAs[Fun[Nat, Nat]]("λw:num. «depth»(y(w))"), y, c, S1, S2, B, u)))
		})
		// With depths, ports and sizes agreeing, so do the names: by induction
		// along y's parent ports, a child's name being its parent's plus the
		// start of the port that leads to it.
		namesAgree := ctx.Lemma(Statement{
			Binders: "∀M n B:num. " +
				"∀V:set(num). " +
				"∀σ:(prod(num, num) → prod(num, num)). " +
				"∀ρ y z:(num → num). " +
				"∀u:num.",
			Hypotheses: []string{
				"port_map_on(V, σ)",
				"«named»(y)",
				"«named»(z)",
				"∀w:num. " +
					"    w ∈ V ⇒ " +
					"    «depth»(y(w)) = «depth»(z(w)) ∧ «port»(y(w)) = «port»(z(w)) ∧ «total»(y(w)) = «total»(z(w))",
				"u ∈ V",
			},
			Conclusion: "«root»(y(u)) = «root»(z(u))",
		}, func(
			a *Argument,
			M, n, B *Expr[Nat],
			V *Expr[Set[Nat]],
			σ *Arrow[portDart, portDart],
			ρ, y, z *Arrow[Nat, Nat],
			u *Expr[Nat],
			mapOn, namedY, namedZ, agree, uIn Fact,
		) {
			openY, openZ := a.Unfolded(namedY, PortNameTestDef), a.Unfolded(namedZ, PortNameTestDef)
			starts := a.Have(
				"the start of a port is the same under y and under z",
				"∀x j:num. x ∈ V ∧ j < 4 ⇒ «start at»(y, x, j) = «start at»(z, x, j)",
				Derive(func(b *Argument) {
					x := b.FixAs[Nat]("x")
					b.FixAs[Nat]("j")
					given := b.Assume()
					pointwise := b.Have(
						"each earlier port contributes alike",
						Statement{
							Binders: "∀k:num.",
							Hypotheses: []string{
								"k ∈ {k:num | k < j}",
							},
							Conclusion: "COND(«below at»(y, x, k), «total»(y(«far»(x, k))), 0) = " +
								"COND(«below at»(z, x, k), «total»(z(«far»(x, k))), 0)",
						},
						Derive(func(d *Argument) {
							k := d.FixAs[Nat]("k")
							earlier := d.Assume()
							port := d.Have(
								"an earlier port is a port",
								"k < 4",
								ByArith(earlier, given))
							d.Show(
								"depths, ports and sizes agree at x and behind port k",
								Simp(Fwd(port_tree_label.PortChildDef)),
								By(
									port,
									given,
									mapOn,
									agree.At(x),
									agree.At(d.TermAs[Nat]("«far»(x, k)")),
									port_map.PortMapDart.At(V, σ, x, k)))
						}))
					b.Show(
						"so do the sums",
						By(
							pointwise,
							nat_sum.Congruence.At(
								b.TermAs[Set[Nat]]("{k:num | k < j}"),
								b.TermAs[Fun[Nat, Nat]]("λk:num. COND(«below at»(y, x, k), «total»(y(«far»(x, k))), 0)"),
								b.TermAs[Fun[Nat, Nat]]("λk:num. COND(«below at»(z, x, k), «total»(z(«far»(x, k))), 0)"))))
				}))
			parent := a.Have(
				"away from the mark 1, y's parent port leads one level up into V",
				Statement{
					Binders: "∀w:num.",
					Hypotheses: []string{
						"w ∈ V",
						"ρ(w) ≠ 1",
					},
					Conclusion: "«port»(y(w)) < 4 ∧ " +
						"«parent at»(y, w) ∈ V ∧ " +
						"«depth»(y(«parent at»(y, w))) + 1 = «depth»(y(w))",
				},
				Derive(func(b *Argument) {
					w := b.FixAs[Nat]("w")
					given := b.Assume()
					b.Show(
						"the test names a parent port",
						By(given, mapOn, openY.At(w), port_map.PortMapDart.At(V, σ, w, b.TermAs[Nat]("«port»(y(w))"))))
				}))
			atMark := a.Have(
				"both name the vertex of mark 1 by 0",
				"∀w:num. w ∈ V ∧ ρ(w) = 1 ⇒ «root»(y(w)) = «root»(z(w))",
				Derive(func(b *Argument) {
					w := b.FixAs[Nat]("w")
					b.Show(
						"the tests at the mark 1 set it",
						By(b.Assume(), openY.At(w), openZ.At(w)))
				}))
			child := a.Have(
				"the name behind a port leading one level below is this "+
					"name plus the start of the port, under y and under z",
				Statement{
					Binders: "∀v j:num.",
					Hypotheses: []string{
						"v ∈ V",
						"j < 4",
						"«below at»(y, v, j)",
					},
					Conclusion: "«root»(y(«far»(v, j))) = «root»(y(v)) + «start at»(y, v, j) ∧ " +
						"«root»(z(«far»(v, j))) = «root»(z(v)) + «start at»(z, v, j)",
				},
				Derive(func(b *Argument) {
					v := b.FixAs[Nat]("v")
					j := b.FixAs[Nat]("j")
					given := b.Assume()
					b.Show(
						"read the tests at the parent",
						SplitConjAll(
							Case(
								"under y port j leads to a child",
								By(given, openY.At(v))),
							Case(
								"and under z too, depths and ports agreeing",
								Derive(func(d *Argument) {
									belowY := d.Unfolded(given, port_tree_label.PortChildDef)
									belowZ := d.Have(
										"the vertex behind port j is a child of v under z",
										"«below at»(z, v, j)",
										Simp(Fwd(port_tree_label.PortChildDef)),
										By(
											belowY,
											mapOn,
											agree.At(v),
											agree.At(d.TermAs[Nat]("«far»(v, j)")),
											port_map.PortMapDart.At(V, σ, v, j)))
									d.Show(
										"so z's test names it",
										By(belowZ, given, openZ.At(v)))
								}))))
				}))
			step := a.Have(
				"a vertex away from the mark 1 is a child of its parent, so the names pass down",
				Statement{
					Binders: "∀w:num.",
					Hypotheses: []string{
						"w ∈ V",
						"ρ(w) ≠ 1",
						"«root»(y(«parent at»(y, w))) = «root»(z(«parent at»(y, w)))",
					},
					Conclusion: "«root»(y(w)) = «root»(z(w))",
				},
				Derive(func(b *Argument) {
					w := b.FixAs[Nat]("w")
					given := b.Assume()
					up := b.TermAs[Nat]("«parent at»(y, w)")
					back := b.TermAs[Nat]("snd(σ((w, «port»(y(w)))))")
					reverse := b.Have(
						"σ pairs the parent port with a port of the parent leading back to w",
						"snd(σ((w, «port»(y(w))))) < 4 ∧ "+
							"«far»(«parent at»(y, w), snd(σ((w, «port»(y(w)))))) = w ∧ "+
							"snd(σ((«parent at»(y, w), snd(σ((w, «port»(y(w)))))))) = «port»(y(w))",
						By(
							given,
							mapOn,
							parent.At(w),
							port_map.PortMapDart.At(V, σ, w, b.TermAs[Nat]("«port»(y(w))")),
							pairs.PairEta.At(b.TermAs[portDart]("σ((w, «port»(y(w))))")),
							pairs.Fst,
							pairs.Snd))
					b.Show(
						"under y and under z the name of w is its parent's plus one start",
						By(
							reverse,
							given,
							parent.At(w),
							child.At(up, back),
							starts.At(up, back),
							port_tree_label.PortChildDef.At(
								B,
								b.TermAs[Nat]("y(«parent at»(y, w))"),
								b.TermAs[Fun[Nat, Nat]]("λi:num. snd(σ((«parent at»(y, w), i)))"),
								b.TermAs[Fun[Nat, Nat]]("λi:num. y(«far»(«parent at»(y, w), i))"),
								back)))
				}))
			a.Show(
				"by induction along y's parent pointers",
				By(
					uIn,
					parent,
					atMark,
					step,
					well_founded.ParentInduction.At(
						V,
						a.TermAs[Set[Nat]]("λw:num. ρ(w) = 1"),
						a.TermAs[Fun[Nat, Nat]]("«parent at»(y)"),
						a.TermAs[Fun[Nat, Nat]]("λw:num. «depth»(y(w))"),
						a.TermAs[Set[Nat]]("λw:num. «root»(y(w)) = «root»(z(w))"),
						u)))
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			M, n, B *Expr[Nat],
			V *Expr[Set[Nat]],
			σ *Arrow[portDart, portDart],
			ρ, y, z *Arrow[Nat, Nat],
			mapOn, positive, namedY, namedZ, offY, offZ Fact,
		) {
			openY, openZ := a.Unfolded(namedY, PortNameTestDef), a.Unfolded(namedZ, PortNameTestDef)
			nbr := a.Have(
				"the vertex behind a port of a vertex of V lies in V",
				"∀w i:num. w ∈ V ∧ i < 4 ⇒ «far»(w, i) ∈ V",
				By(mapOn, port_map.PortMapDart))
			depths := a.Have(
				"the depths agree",
				"∀u:num. u ∈ V ⇒ «depth»(y(u)) = «depth»(z(u))",
				Derive(func(b *Argument) {
					u := b.FixAs[Nat]("u")
					uIn := b.Assume()
					b.Show(
						"each is at most the other",
						By(
							At(depthsBelow, M, n, B, V, σ, ρ, y, z, u),
							At(depthsBelow, M, n, B, V, σ, ρ, z, y, u),
							nbr,
							namedY,
							namedZ,
							uIn,
							nat_order.LessEqAntisym))
				}))
			ports := a.Have(
				"the parent ports agree",
				"∀u:num. u ∈ V ⇒ «port»(y(u)) = «port»(z(u))",
				Derive(func(b *Argument) {
					u := b.FixAs[Nat]("u")
					uIn := b.Assume()
					b.Cases(b.Term("ρ(u) = 1"))
					b.When(
						"u carries the mark 1, where both ports are 0",
						func(d *Argument, mark Fact) {
							d.Show(
								"by the tests at the mark 1",
								By(mark, uIn, openY.At(u), openZ.At(u)))
						})
					b.Otherwise(
						"elsewhere both name the first port one level up",
						func(d *Argument, other Fact) {
							parentY := d.Have(
								"y's parent port is the first port one level up",
								"«port»(y(u)) < 4 ∧ "+
									"«depth»(y(«parent at»(y, u))) + 1 = «depth»(y(u)) ∧ "+
									"(∀i:num. i < «port»(y(u)) ⇒ «depth»(y(«far»(u, i))) + 1 ≠ «depth»(y(u)))",
								By(other, uIn, openY.At(u)))
							parentZ := d.Have(
								"z's parent port is the first port one level up",
								"«port»(z(u)) < 4 ∧ "+
									"«depth»(z(«parent at»(z, u))) + 1 = «depth»(z(u)) ∧ "+
									"(∀i:num. i < «port»(z(u)) ⇒ «depth»(z(«far»(u, i))) + 1 ≠ «depth»(z(u)))",
								By(other, uIn, openZ.At(u)))
							notBefore := d.Have(
								"y's parent port does not come before z's",
								"¬(«port»(y(u)) < «port»(z(u)))",
								By(
									parentY,
									parentZ,
									uIn,
									depths.At(u),
									depths.At(d.TermAs[Nat]("«parent at»(y, u)")),
									nbr.At(u, d.TermAs[Nat]("«port»(y(u))"))))
							notAfter := d.Have(
								"z's parent port does not come before y's",
								"¬(«port»(z(u)) < «port»(y(u)))",
								By(
									parentY,
									parentZ,
									uIn,
									depths.At(u),
									depths.At(d.TermAs[Nat]("«parent at»(z, u)")),
									nbr.At(u, d.TermAs[Nat]("«port»(z(u))"))))
							d.Show(
								"so the ports are equal",
								ByArith(notBefore, notAfter))
						})
				}))
			totals := a.Have(
				"the sizes agree",
				"∀u:num. u ∈ V ⇒ «total»(y(u)) = «total»(z(u))",
				Derive(func(b *Argument) {
					u := b.FixAs[Nat]("u")
					uIn := b.Assume()
					b.Show(
						"both are one more than the sizes of the children",
						By(
							At(sumsAgree,
								B,
								V,
								σ,
								y,
								z,
								b.TermAs[Fun[Nat, Nat]]("λx:num. 1"),
								b.TermAs[Fun[Nat, Nat]]("λx:num. «total»(y(x))"),
								b.TermAs[Fun[Nat, Nat]]("λx:num. «total»(z(x))"),
								u),
							depths,
							ports,
							openY,
							openZ,
							positive,
							mapOn,
							uIn))
				}))
			counts := a.Have(
				"the counts agree",
				"∀u:num. u ∈ V ⇒ rem(y(u), B) = rem(z(u), B)",
				Derive(func(b *Argument) {
					u := b.FixAs[Nat]("u")
					uIn := b.Assume()
					b.Show(
						"both add the mark's count to the counts of the children",
						By(
							At(sumsAgree,
								B,
								V,
								σ,
								y,
								z,
								b.TermAs[Fun[Nat, Nat]]("λx:num. COND(ρ(x) = 0, 0, 1)"),
								b.TermAs[Fun[Nat, Nat]]("λx:num. rem(y(x), B)"),
								b.TermAs[Fun[Nat, Nat]]("λx:num. rem(z(x), B)"),
								u),
							depths,
							ports,
							openY,
							openZ,
							positive,
							mapOn,
							uIn))
				}))
			roots := a.Have(
				"the names agree",
				"∀u:num. u ∈ V ⇒ «root»(y(u)) = «root»(z(u))",
				Derive(func(b *Argument) {
					u := b.FixAs[Nat]("u")
					uIn := b.Assume()
					b.Show(
						"top-down from the mark 1",
						By(At(namesAgree, M, n, B, V, σ, ρ, y, z, u), totals, depths, ports, namedY, namedZ, mapOn, uIn))
				}))
			a.Show(
				"y and z agree at every vertex",
				Funext(),
				Derive(func(b *Argument) {
					u := b.FixAs[Nat]("u")
					b.Cases(b.Term("u ∈ V"))
					b.When(
						"on V the five fields agree",
						func(d *Argument, uIn Fact) {
							d.Show(
								"a label is its five fields",
								By(
									uIn,
									positive,
									totals.At(u),
									counts.At(u),
									roots.At(u),
									depths.At(u),
									ports.At(u),
									port_tree_label.TreeLabelOfFields.At(B, y.Apply(u)),
									port_tree_label.TreeLabelOfFields.At(B, z.Apply(u))))
						})
					b.Otherwise(
						"off V both vanish",
						func(d *Argument, outside Fact) {
							d.Show(
								"both are 0",
								By(Normalized, outside, offY.At(u), offZ.At(u)))
						})
				}))
		})
	}),
})}
