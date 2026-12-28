package panel_certificate

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/certified_separator/port_tree_label"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/port_map"
	"github.com/euc-ai/xugo/library/proofs/graph/simple_graph"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/relations/well_founded"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_product"
	"github.com/euc-ai/xugo/library/registry"
)

// PanelFirstTerminal — a vertex holds the first terminal, one of its four
// digits being 1, exactly when there is a terminal and the vertex carries the
// first one, b(0). A nonzero digit marks a terminal at its port, and the digit
// of a terminal is its index plus one (PanelNames), so a digit 1 is the
// terminal of index 0; and the first terminal, a dart, has digit 1 at its port.
var PanelFirstTerminal = panelFirstTerminalThm{family.Add(registry.ProofEntry{
	Name: "PanelFirstTerminal",
	Key:  "prop_576b33493f857fc4",
	Build: family.Theorem(Statement{
		Binders: "∀M n:num. ∀V:set(num). ∀b:(num → prod(num, num)). ∀p:(num → num). ∀v:num.",
		Hypotheses: []string{
			"injective_on({i:num | i < n}, b)",
			"port_names(V, M, p)",
			"port_boundary(n, b) ⊆ port_darts(V)",
			"v ∈ V",
		},
		Conclusion: "«first»(«label»(v)) ⇔ 0 < n ∧ v = fst(b(0))",
	}, func(
		a *Argument,
		M, n *Expr[Nat],
		V *Expr[Set[Nat]],
		b *Arrow[Nat, portDart],
		p *Arrow[Nat, Nat],
		v *Expr[Nat],
		distinct, named, onDarts, inV Fact,
	) {
		names := a.Conjuncts(
			GroupPremises(distinct, named, PanelNames.At(M, n, V, b, p)),
			"the labels are distinct names below M(n+1)⁴",
			"a port's digit is zero exactly off the boundary",
			"a terminal's digit is its index plus one")
		zero := a.TermAs[Nat]("0")
		a.Iff()
		a.Forward(
			"a digit 1 is the digit of the first terminal",
			func(c *Argument, holds Fact) {
				atPort := c.Have(
					"a port of v with digit 1 carries the first terminal",
					"∀j:num. j < 4 ∧ 1 = «digit»(«label»(v), j) ⇒ 0 < n ∧ v = fst(b(0))",
					Derive(func(d *Argument) {
						j := d.FixAs[Nat]("j")
						one := d.Assume()
						marked := d.Have(
							"the port j of v is a terminal",
							"(v, j) ∈ port_boundary(n, b)",
							ByArith(one, inV, names[1].At(v, j)))
						i, at := d.ObtainAs[Nat](
							"so it is b(i) for some i < n",
							"∃i:num. i < n ∧ b(i) = (v, j)",
							By(marked, port_map.PortBoundaryMember.At(n, b, d.TermAs[portDart]("(v, j)"))))
						first := d.Have(
							"its digit is i + 1, so i is 0",
							"i = 0",
							ByArith(at, one, inV, names[2].At(i), pairs.Fst, pairs.Snd))
						d.Show(
							"so the first terminal is the port j of v",
							By(first, at, pairs.Fst))
					}))
				ports := c.Have(
					"the four ports are below 4",
					"0 < 4 ∧ 1 < 4 ∧ 2 < 4 ∧ 3 < 4",
					ByArith())
				c.Show(
					"one of the four ports has digit 1",
					By(
						holds,
						ports,
						atPort.At(c.TermAs[Nat]("0")),
						atPort.At(c.TermAs[Nat]("1")),
						atPort.At(c.TermAs[Nat]("2")),
						atPort.At(c.TermAs[Nat]("3"))))
			})
		a.Backward(
			"the first terminal has digit 1 at its port",
			func(c *Argument, given Fact) {
				parts := c.Conjuncts(
					given,
					"there is a terminal",
					"v carries the first terminal")
				marked := c.Have(
					"the first terminal lies on the boundary",
					"b(0) ∈ port_boundary(n, b)",
					By(parts[0], port_map.PortBoundaryMember.At(n, b, b.Apply(zero))))
				dart := c.Have(
					"so it is a dart of V",
					"fst(b(0)) ∈ V ∧ snd(b(0)) < 4",
					By(marked, onDarts, port_map.PortDartMember.At(V, b.Apply(zero)), set_basic.SubsetDef))
				ports := c.Have(
					"its port is one of the four",
					"snd(b(0)) = 0 ∨ snd(b(0)) = 1 ∨ snd(b(0)) = 2 ∨ snd(b(0)) = 3",
					ByArith(dart))
				digit := c.Have(
					"its digit is 0 + 1",
					"1 = «digit»(«label»(fst(b(0))), snd(b(0)))",
					ByArith(dart, parts[0], names[2].At(zero)))
				c.Do(parts[1].Rw())
				c.Show(
					"read at its port",
					By(ports, digit))
			})
	}),
})}

// TreeTestDescent — in a port map whose labeling passes the tree test at
// every vertex, every vertex reaches a vertex of depth 0. Below depth 0 the
// test names a parent port, behind which lies a vertex of V with another name,
// so a neighbour, and one level up; descending along the parent ports
// (ParentInduction) carries reachability up from a vertex of depth 0.
var TreeTestDescent = treeTestDescentThm{family.Add(registry.ProofEntry{
	Name: "TreeTestDescent",
	Key:  "prop_f1cab6a659649ffc",
	Build: family.Theorem(Statement{
		Binders: "∀V:set(num). ∀σ:(prod(num, num) → prod(num, num)). ∀q T:(num → num). ∀B u:num.",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"∀x:num. " +
				"    x ∈ V ⇒ " +
				"    port_tree_test(B, " +
				"        q(x), " +
				"        T(x), " +
				"        λi:num. snd(σ((x, i))), " +
				"        λi:num. q(«far»(x, i)), " +
				"        λi:num. T(«far»(x, i)))",
			"u ∈ V",
		},
		Conclusion: "∃r:num. r ∈ V ∧ «depth»(T(r)) = 0 ∧ graph_reachable(V, port_simple(σ), u, r)",
	}, func(
		a *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[portDart, portDart],
		q, T *Arrow[Nat, Nat],
		B, u *Expr[Nat],
		portMap, passes, start Fact,
	) {
		graph := a.TermAs[Fun2[Nat, Nat, Bool]]("port_simple(σ)")
		test := a.Have(
			"below depth 0 the tree test names a parent port, behind it another name one level up",
			Statement{
				Binders: "∀w:num.",
				Hypotheses: []string{
					"w ∈ V",
					"0 < «depth»(T(w))",
				},
				Conclusion: "«port»(T(w)) < 4 ∧ " +
					"q(«far»(w, «port»(T(w)))) ≠ q(w) ∧ " +
					"«depth»(T(«far»(w, «port»(T(w))))) + 1 = «depth»(T(w))",
			},
			Derive(func(b *Argument) {
				w := b.FixAs[Nat]("w")
				given := b.Assume()
				b.Show(
					"read the test at w",
					By(
						given,
						passes.At(w),
						port_tree_label.PortTreeTestDef.At(
							B,
							q.Apply(w),
							T.Apply(w),
							b.TermAs[Fun[Nat, Nat]]("λi:num. snd(σ((w, i)))"),
							b.TermAs[Fun[Nat, Nat]]("λi:num. q(«far»(w, i))"),
							b.TermAs[Fun[Nat, Nat]]("λi:num. T(«far»(w, i))"))))
			}))
		up := a.Have(
			"so a vertex of positive depth has its parent in V, one level up, and reaches it",
			Statement{
				Binders: "∀w:num.",
				Hypotheses: []string{
					"w ∈ V",
					"«depth»(T(w)) ≠ 0",
				},
				Conclusion: "«far»(w, «port»(T(w))) ∈ V ∧ " +
					"«depth»(T(«far»(w, «port»(T(w))))) + 1 = «depth»(T(w)) ∧ " +
					"graph_reachable(V, port_simple(σ), w, «far»(w, «port»(T(w))))",
			},
			Derive(func(b *Argument) {
				w := b.FixAs[Nat]("w")
				given := b.Assume()
				port := b.TermAs[Nat]("«port»(T(w))")
				parent := b.TermAs[Nat]("«far»(w, «port»(T(w)))")
				read := b.Have(
					"the parent port is a port, the parent has another name, lies in V and is one level up",
					"«port»(T(w)) < 4 ∧ "+
						"q(«far»(w, «port»(T(w)))) ≠ q(w) ∧ "+
						"«far»(w, «port»(T(w))) ∈ V ∧ "+
						"«depth»(T(«far»(w, «port»(T(w))))) + 1 = «depth»(T(w))",
					ByArith(given, test.At(w), portMap, port_map.PortMapDart.At(V, σ, w, port)))
				b.Show(
					"another vertex behind a port is a neighbour",
					By(
						given,
						read,
						simple_graph.AdjacentReachable.At(V, graph, w, parent),
						port_map.PortSimpleDef.At(σ, w, parent),
						port_map.PortStepDef.At(σ, w, parent)))
			}))
		base := a.Have(
			"a vertex of depth 0 reaches itself",
			Statement{
				Binders: "∀w:num.",
				Hypotheses: []string{
					"w ∈ V",
					"«depth»(T(w)) = 0",
				},
				Conclusion: "∃r:num. r ∈ V ∧ «depth»(T(r)) = 0 ∧ graph_reachable(V, port_simple(σ), w, r)",
			},
			Derive(func(b *Argument) {
				w := b.FixAs[Nat]("w")
				given := b.Assume()
				b.Take(w)
				b.Show(
					"reachability is reflexive",
					By(given, simple_graph.ReachableReflexive.At(V, graph, w)))
			}))
		step := a.Have(
			"a root the parent reaches is reached from the child",
			Statement{
				Binders: "∀w:num.",
				Hypotheses: []string{
					"w ∈ V",
					"«depth»(T(w)) ≠ 0",
					"∃r:num. r ∈ V ∧ «depth»(T(r)) = 0 ∧ graph_reachable(V, port_simple(σ), «far»(w, «port»(T(w))), r)",
				},
				Conclusion: "∃r:num. r ∈ V ∧ «depth»(T(r)) = 0 ∧ graph_reachable(V, port_simple(σ), w, r)",
			},
			Derive(func(b *Argument) {
				w := b.FixAs[Nat]("w")
				given := b.Conjuncts(
					b.Assume(),
					"w lies in V",
					"w has positive depth",
					"its parent reaches a root")
				r, root := b.UnpackAs[Nat](given[2], "r")
				b.Take(r)
				b.Show(
					"through the parent",
					By(
						root,
						up.At(w),
						given[0],
						given[1],
						simple_graph.ReachableTransitive.At(V, graph, w, b.TermAs[Nat]("«far»(w, «port»(T(w)))"), r)))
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
					a.TermAs[Set[Nat]]("λw:num. «depth»(T(w)) = 0"),
					a.TermAs[Fun[Nat, Nat]]("λw:num. «far»(w, «port»(T(w)))"),
					a.TermAs[Fun[Nat, Nat]]("λw:num. «depth»(T(w))"),
					a.TermAs[Set[Nat]](
						"λw:num. ∃r:num. r ∈ V ∧ «depth»(T(r)) = 0 ∧ graph_reachable(V, port_simple(σ), w, r)"),
					u)))
	}),
})}

// PanelRootedLocal — the rooted test reads the rows behind the ports only at the four ports. Over
// names q of the labels, the rooted test asks for the tree test, for a vertex of depth 0 to hold
// the first terminal, and for a vertex to read its own label behind the port of each of its
// terminals, at the same port: the tree test reads the ports below 4 (TreeTestPorts), the root
// test reads none, and the stub test reads them below 4.
var PanelRootedLocal = panelRootedLocalThm{family.Add(registry.ProofEntry{
	Name: "PanelRootedLocal",
	Key:  "prop_c71a297aa867159a",
	Build: family.Theorem(
		"∀M n B:num. ∀q:(num → num). port_test_local(port_rooted_test(M, n, B, q))",
		func(arg *Argument, M, n, B *Expr[Nat], q *Arrow[Nat, Nat]) {
			arg.Do(Simp(Fwd(PortTestLocalDef), Fwd(PortRootedTestDef)))
			a, x := arg.FixAs[Nat]("a"), arg.FixAs[Nat]("x")
			P, _, Z :=
				arg.FixAs[Fun[Nat, Nat]]("P"), arg.FixAs[Fun[Nat, Nat]]("Q"), arg.FixAs[Fun[Nat, Nat]]("Z")
			P2, _, Z2 :=
				arg.FixAs[Fun[Nat, Nat]]("P'"), arg.FixAs[Fun[Nat, Nat]]("Q'"), arg.FixAs[Fun[Nat, Nat]]("Z'")
			given := arg.Conjuncts(
				arg.Assume(),
				"the reverse ports agree at the four ports",
				"the names agree there",
				"the labels agree there",
				"the tree test holds on the names at the first reading",
				"a vertex of depth 0 holds the first terminal",
				"behind the port of every terminal lies the vertex's own label at the first reading",
				"at the same port")
			reverse, names, labels := given[0], given[1], given[2]
			ports := arg.Have(
				"so at the four ports the names behind agree, and where they "+
					"differ from the own so do the reverse ports and the labels",
				Statement{
					Binders: "∀i:num.",
					Hypotheses: []string{
						"i < 4",
					},
					Conclusion: "(q(Q(i)) = q(a) ⇔ q(Q'(i)) = q(a)) ∧ (q(Q(i)) ≠ q(a) ⇒ P(i) = P'(i) ∧ Z(i) = Z'(i))",
				},
				By(Normalized, reverse, names, labels))
			arg.Do(SplitConjAll(
				Case(
					"the tree test transfers",
					By(
						ports,
						given[3],
						port_tree_label.TreeTestPorts.At(
							B,
							q.Apply(a),
							x,
							P,
							arg.TermAs[Fun[Nat, Nat]]("λi:num. q(Q(i))"),
							Z,
							P2,
							arg.TermAs[Fun[Nat, Nat]]("λi:num. q(Q'(i))"),
							Z2))),
				Case(
					"the root test reads no port",
					By(given[4])),
				Case(
					"the stub test reads the names below 4",
					By(names, given[5])),
				Case(
					"and the reverse ports below 4",
					By(reverse, given[6]))))
		}),
})}

// PanelRootedChecks — a labeling passes the rooted tree checks on the panel
// labels exactly when it vanishes off V, stays below A on V, and passes the
// rooted test at every vertex with the ports read as plain functions: the test
// reads the ports only at the four ports (PanelRootedLocal, PortChecksPlain).
var PanelRootedChecks = panelRootedChecksThm{family.Add(registry.ProofEntry{
	Name: "PanelRootedChecks",
	Key:  "prop_7568a810ec1fcc78",
	Build: family.Theorem(Statement{
		Binders: "∀M n B A:num. " +
			"∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀b:(num → prod(num, num)). " +
			"∀p q y:(num → num).",
		Conclusion: "port_checks(V, σ, «label», A, port_rooted_test(M, n, B, q), y) ⇔ " +
			"(∀u:num. u ∉ V ⇒ y(u) = 0) ∧ " +
			"(∀u:num. u ∈ V ⇒ y(u) < A) ∧ " +
			"(∀u:num. " +
			"    u ∈ V ⇒ " +
			"    port_rooted_test(M, " +
			"        n, " +
			"        B, " +
			"        q, " +
			"        «label»(u), " +
			"        y(u), " +
			"        λi:num. snd(σ((u, i))), " +
			"        λi:num. «label»(«far»(u, i)), " +
			"        λi:num. y(«far»(u, i))))",
	}, func(
		a *Argument,
		M, n, B, A *Expr[Nat],
		V *Expr[Set[Nat]],
		σ *Arrow[portDart, portDart],
		b *Arrow[Nat, portDart],
		p, q, y *Arrow[Nat, Nat],
	) {
		a.Show(
			"read the checks at the plain ports",
			By(
				At(PanelRootedLocal, M, n, B, q),
				At(
					PortChecksPlain,
					V,
					σ,
					a.TermAs[Fun[Nat, Nat]]("«label»"),
					A,
					y,
					a.Term("port_rooted_test(M, n, B, q)"))))
	}),
})}

// PanelRootedRead — a labeling that passes the rooted tree checks vanishes
// off V, stays below A on V, passes the tree test on the names q at every
// vertex, has the first terminal at every vertex of depth 0, and reads, behind
// the port of every terminal, the label of the terminal's vertex at the same
// port: the checks read at the plain ports (PanelRootedLocal, PortChecksRead),
// the rooted test split into its parts.
var PanelRootedRead = panelRootedReadThm{family.Add(registry.ProofEntry{
	Name: "PanelRootedRead",
	Key:  "prop_48cb52d25df4f53f",
	Build: family.Theorem(Statement{
		Binders: "∀M n B A:num. " +
			"∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀b:(num → prod(num, num)). " +
			"∀p q y:(num → num).",
		Hypotheses: []string{
			"port_checks(V, σ, «label», A, port_rooted_test(M, n, B, q), y)",
		},
		Conclusion: "(∀u:num. u ∉ V ⇒ y(u) = 0) ∧ " +
			"(∀u:num. u ∈ V ⇒ y(u) < A) ∧ " +
			"(∀x:num. " +
			"    x ∈ V ⇒ " +
			"    port_tree_test(B, " +
			"        q(«label»(x)), " +
			"        y(x), " +
			"        λi:num. snd(σ((x, i))), " +
			"        λi:num. q(«label»(«far»(x, i))), " +
			"        λi:num. y(«far»(x, i)))) ∧ " +
			"(∀u:num. u ∈ V ∧ «depth»(y(u)) = 0 ⇒ «first»(«label»(u))) ∧ " +
			"(∀u k:num. " +
			"    u ∈ V ∧ k < 4 ∧ «digit»(«label»(u), k) ≠ 0 ⇒ " +
			"    «label»(«far»(u, k)) = «label»(u) ∧ snd(σ((u, k))) = k)",
	}, func(
		a *Argument,
		M, n, B, A *Expr[Nat],
		V *Expr[Set[Nat]],
		σ *Arrow[portDart, portDart],
		b *Arrow[Nat, portDart],
		p, q, y *Arrow[Nat, Nat],
		passes Fact,
	) {
		plain := a.Conjuncts(
			GroupPremises(
				At(PanelRootedLocal, M, n, B, q),
				passes,
				At(
					PortChecksRead,
					V,
					σ,
					a.TermAs[Fun[Nat, Nat]]("«label»"),
					A,
					y,
					a.Term("port_rooted_test(M, n, B, q)"))),
			"y vanishes off V",
			"y is below A on V",
			"y passes the rooted test at every vertex")
		below := plain[1]
		rooted := a.Unfolded(plain[2], PortRootedTestDef)
		tree := a.Have(
			"y passes the tree test on the names q at every vertex",
			Statement{
				Binders: "∀x:num.",
				Hypotheses: []string{
					"x ∈ V",
				},
				Conclusion: "port_tree_test(B, " +
					"    q(«label»(x)), " +
					"    y(x), " +
					"    λi:num. snd(σ((x, i))), " +
					"    λi:num. q(«label»(«far»(x, i))), " +
					"    λi:num. y(«far»(x, i)))",
			},
			Derive(func(c *Argument) {
				x := c.FixAs[Nat]("x")
				inV := c.Assume()
				c.Show(
					"the first clause of the rooted test at x",
					By(inV, rooted.At(x)))
			}))
		root := a.Have(
			"a vertex of depth 0 holds the first terminal",
			"∀u:num. u ∈ V ∧ «depth»(y(u)) = 0 ⇒ «first»(«label»(u))",
			Derive(func(c *Argument) {
				u := c.FixAs[Nat]("u")
				given := c.Conjuncts(
					c.Assume(),
					"u lies in V",
					"u has depth 0")
				c.Show(
					"the second clause of the rooted test at u",
					By(given[0], given[1], rooted.At(u)))
			}))
		stub := a.Have(
			"behind the port of a terminal lies a vertex with the same label, at the same port",
			Statement{
				Binders: "∀u k:num.",
				Hypotheses: []string{
					"u ∈ V",
					"k < 4",
					"«digit»(«label»(u), k) ≠ 0",
				},
				Conclusion: "«label»(«far»(u, k)) = «label»(u) ∧ snd(σ((u, k))) = k",
			},
			Derive(func(c *Argument) {
				u, k := c.FixAs[Nat]("u"), c.FixAs[Nat]("k")
				given := c.Conjuncts(
					c.Assume(),
					"u lies in V",
					"k is a port",
					"the digit at k is not 0")
				atU := c.Conjuncts(
					GroupPremises(given[0], rooted.At(u)),
					"the tree test at u",
					"the root test at u",
					"the stub test at u")
				c.Show(
					"the third clause of the rooted test at u, read at k",
					By(given[1], given[2], atU[2].At(k)))
			}))
		a.Show(
			"the five parts",
			By(plain[0], below, tree, root, stub))
	}),
})}

// PanelRootedExist — a patch with distinct names below M carries a labeling
// that passes the rooted tree checks in base B = (M(n+1)⁴ + 2)⁴ over the
// rooted names q: the labels shifted up by one, with 0 for the one vertex
// that holds the first terminal (PanelFirstTerminal). They are distinct names
// below M(n+1)⁴ + 1, so they carry spanning-tree labels (TreeLabelsExistAt). The
// vertex of the first terminal, named 0, has depth 0, and on a connected map
// no other vertex does (TreeRootUnique); and the terminals of a patch are
// open, so the stub test holds.
var PanelRootedExist = panelRootedExistThm{family.Add(registry.ProofEntry{
	Name: "PanelRootedExist",
	Key:  "prop_9fbfba5b91b39383",
	Build: family.Theorem(Statement{
		Binders: "∀M n B:num. " +
			"∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀b:(num → prod(num, num)). " +
			"∀p q:(num → num).",
		Hypotheses: []string{
			"port_patch(V, σ, n, b)",
			"port_names(V, M, p)",
			"B = (M * (n + 1) ^ 4 + 2) ^ 4",
			"∀a:num. q(a) = COND(«first»(a), 0, a + 1)",
		},
		Conclusion: "∃y:(num → num). port_checks(V, σ, «label», B ^ 5, port_rooted_test(M, n, B, q), y)",
	}, func(
		a *Argument,
		M, n, B *Expr[Nat],
		V *Expr[Set[Nat]],
		σ *Arrow[portDart, portDart],
		b *Arrow[Nat, portDart],
		p, q *Arrow[Nat, Nat],
		patchF, named, base, rootedName Fact,
	) {
		patch := a.Conjuncts(
			a.Unfolded(patchF, port_map.PortPatchDef),
			"σ is a port map on V",
			"V is connected",
			"there is a terminal",
			"the terminals are distinct",
			"the terminals are open darts")
		basics := a.Conjuncts(
			GroupPremises(patchF, named, PanelPatchFacts.At(M, n, V, σ, b, p)),
			"the terminals are darts",
			"the first terminal sits at a vertex of V",
			"M is positive",
			"n is positive")
		names := a.Conjuncts(
			GroupPremises(patch[3], named, PanelNames.At(M, n, V, b, p)),
			"the labels are distinct names below M(n+1)⁴",
			"a port's digit is zero exactly off the boundary",
			"a terminal's digit is its index plus one")
		labels := a.Conjuncts(
			a.Unfolded(names[0], port_tree_label.PortNamesDef),
			"distinct vertices have distinct labels",
			"every label is below M(n+1)⁴")
		label := a.TermAs[Fun[Nat, Nat]]("«label»")
		rooted := a.TermAs[Fun[Nat, Nat]]("λv:num. q(«label»(v))")
		r := a.TermAs[Nat]("fst(b(0))")
		first := a.Have(
			"a vertex holds the first terminal exactly when it carries b(0)",
			"∀v:num. v ∈ V ⇒ («first»(«label»(v)) ⇔ v = fst(b(0)))",
			Derive(func(c *Argument) {
				v := c.FixAs[Nat]("v")
				inV := c.Assume()
				c.Show(
					"there is a terminal",
					By(
						basics[3],
						GroupPremises(patch[3], named, basics[0], inV, At(PanelFirstTerminal, M, n, V, b, p, v))))
			}))
		// Stated for any labeling ℓ and any predicate F: the argument reads the labels and the
		// first-terminal test only through the three facts it assumes of them.
		shifted := a.Have(
			"names q(ℓ(v)), with 0 for the one vertex a predicate "+
				"picks out and the label plus one elsewhere, stay distinct",
			Statement{
				Binders: "∀ℓ:(num → num). ∀F:(num → bool). ∀r:num.",
				Hypotheses: []string{
					"injective_on(V, ℓ)",
					"∀v:num. v ∈ V ⇒ (F(ℓ(v)) ⇔ v = r)",
					"∀a:num. q(a) = COND(F(a), 0, a + 1)",
				},
				Conclusion: "injective_on(V, λv:num. q(ℓ(v)))",
			},
			Derive(func(c *Argument) {
				ℓ := c.FixAs[Fun[Nat, Nat]]("ℓ")
				c.FixAs[Set[Nat]]("F")
				c.FixAs[Nat]("r")
				given := c.Conjuncts(
					c.Assume(),
					"ℓ is one-to-one on V",
					"F picks out r",
					"q is 0 where F holds and one more elsewhere")
				c.Do(Simp(Fwd(functions.InjectiveOnDef)))
				x, y := c.FixAs[Nat]("x"), c.FixAs[Nat]("y")
				same := c.Assume()
				oneToOne := functions.InjectiveOnDef.At(V, ℓ)
				qx := given[2].At(c.TermAs[Nat]("ℓ(x)"))
				qy := given[2].At(c.TermAs[Nat]("ℓ(y)"))
				c.Cases(c.TermAs[Bool]("F(ℓ(x))"))
				c.When(
					"F picks out x",
					func(d *Argument, fx Fact) {
						d.Cases(d.TermAs[Bool]("F(ℓ(y))"))
						d.When(
							"and y: both are r",
							func(e *Argument, fy Fact) {
								e.Show(
									"x and y are r",
									ByArith(same, fx, fy, given[1].At(x), given[1].At(y)))
							})
						d.Otherwise(
							"but not y: 0 would be ℓ(y) + 1",
							func(e *Argument, notY Fact) {
								e.Show(
									"impossible",
									ByArith(same, fx, notY, qx, qy))
							})
					})
				c.Otherwise(
					"F does not pick out x",
					func(d *Argument, notX Fact) {
						d.Cases(d.TermAs[Bool]("F(ℓ(y))"))
						d.When(
							"but picks out y: ℓ(x) + 1 would be 0",
							func(e *Argument, fy Fact) {
								e.Show(
									"impossible",
									ByArith(same, notX, fy, qx, qy))
							})
						d.Otherwise(
							"nor y: ℓ(x) = ℓ(y)",
							func(e *Argument, notY Fact) {
								e.Show(
									"ℓ is one-to-one",
									ByArith(same, notX, notY, qx, qy, given[0], oneToOne))
							})
					})
			}))
		distinct := a.Have(
			"so the rooted names are one-to-one on V",
			"injective_on(V, λv:num. q(«label»(v)))",
			By(labels[0], first, rootedName, shifted.At(label, a.TermAs[Set[Nat]]("«first»"), r)))
		below := a.Have(
			"and below M(n+1)⁴ + 1",
			"∀u:num. u ∈ V ⇒ q(«label»(u)) < M * (n + 1) ^ 4 + 1",
			Derive(func(c *Argument) {
				u := c.FixAs[Nat]("u")
				inV := c.Assume()
				c.Show(
					"a rooted name is 0 or a label plus one",
					ByArith(inV, labels[1].At(u), rootedName.At(c.TermAs[Nat]("«label»(u)"))))
			}))
		rootedNames := a.Have(
			"the rooted names are distinct names below M(n+1)⁴ + 1",
			"port_names(V, M * (n + 1) ^ 4 + 1, λv:num. q(«label»(v)))",
			By(distinct, below, port_tree_label.PortNamesDef))
		Q, qDef := a.LetAs[Nat]("Q", "M * (n + 1) ^ 4 + 2")
		bases := a.Have(
			"so B exceeds every rooted name and is at least 4",
			"M * (n + 1) ^ 4 + 1 < B ∧ 4 ≤ B",
			ByArith(
				base,
				qDef,
				nat_order.LessEqSelfPow.At(Q, a.TermAs[Nat]("4")),
				nat_order.PowBaseMonotone.At(a.TermAs[Nat]("2"), Q, a.TermAs[Nat]("4"))))
		y, trees := a.ObtainAs[Fun[Nat, Nat]](
			"spanning-tree labels on the rooted names",
			"∃y:(num → num). port_checks(V, σ, λv:num. q(«label»(v)), B ^ 5, port_tree_test(B), y)",
			By(
				patch[0],
				rootedNames,
				bases,
				port_tree_label.TreeLabelsExistAt.At(a.TermAs[Nat]("M * (n + 1) ^ 4 + 1"), B, V, σ, rooted)))
		plain := a.Conjuncts(
			a.Simplified(trees, Fwd(port_tree_label.PortTreeChecks)),
			"y vanishes off V",
			"y is below B⁵ on V",
			"y passes the tree test at every vertex")
		zero := a.Have(
			"the vertex of the first terminal has rooted name 0",
			"q(«label»(fst(b(0)))) = 0",
			By(basics[1], first.At(r), rootedName.At(a.TermAs[Nat]("«label»(fst(b(0)))"))))
		atRoot := a.Have(
			"there the tree test bounds the root field by the "+
				"rooted name, and depth 0 is the root field's name",
			"«root»(y(fst(b(0)))) ≤ q(«label»(fst(b(0)))) ∧ "+
				"(«depth»(y(fst(b(0)))) = 0 ⇔ q(«label»(fst(b(0)))) = «root»(y(fst(b(0)))))",
			By(
				basics[1],
				plain[2].At(r),
				port_tree_label.PortTreeTestDef.At(
					B,
					a.TermAs[Nat]("q(«label»(fst(b(0))))"),
					a.TermAs[Nat]("y(fst(b(0)))"),
					a.TermAs[Fun[Nat, Nat]]("λi:num. snd(σ((fst(b(0)), i)))"),
					a.TermAs[Fun[Nat, Nat]]("λi:num. q(«label»(«far»(fst(b(0)), i)))"),
					a.TermAs[Fun[Nat, Nat]]("λi:num. y(«far»(fst(b(0)), i))"))))
		rootDepth := a.Have(
			"so it has depth 0",
			"«depth»(y(fst(b(0)))) = 0",
			ByArith(zero, atRoot))
		rootCheck := a.Have(
			"a vertex of depth 0 holds the first terminal: on a connected map it is the only one",
			"∀u:num. u ∈ V ∧ «depth»(y(u)) = 0 ⇒ «first»(«label»(u))",
			Derive(func(c *Argument) {
				u := c.FixAs[Nat]("u")
				given := c.Assume()
				c.Show(
					"u is the vertex of the first terminal",
					By(
						given,
						basics[1],
						rootDepth,
						distinct,
						patch[1],
						plain[2],
						first.At(u),
						port_tree_label.TreeRootUnique.At(V, σ, rooted, y, B, u, r)))
			}))
		stubCheck := a.Have(
			"behind the port of a terminal lies the vertex itself, at the same port",
			Statement{
				Binders: "∀u k:num.",
				Hypotheses: []string{
					"u ∈ V",
					"k < 4",
					"«digit»(«label»(u), k) ≠ 0",
				},
				Conclusion: "«label»(«far»(u, k)) = «label»(u) ∧ snd(σ((u, k))) = k",
			},
			Derive(func(c *Argument) {
				u, k := c.FixAs[Nat]("u"), c.FixAs[Nat]("k")
				given := c.Assume()
				fixed := c.Have(
					"a nonzero digit marks a terminal, an open dart, so σ fixes (u, k)",
					"σ((u, k)) = (u, k)",
					BySets(given, names[1].At(u, k), patch[4], port_map.PortOpenDef, set_basic.SubsetDef))
				c.Show(
					"read the fixed dart",
					By(fixed, pairs.Fst, pairs.Snd))
			}))
		passes := a.Have(
			"so y passes the rooted test at every vertex",
			Statement{
				Binders: "∀u:num.",
				Hypotheses: []string{
					"u ∈ V",
				},
				Conclusion: "port_rooted_test(M, " +
					"    n, " +
					"    B, " +
					"    q, " +
					"    «label»(u), " +
					"    y(u), " +
					"    λi:num. snd(σ((u, i))), " +
					"    λi:num. «label»(«far»(u, i)), " +
					"    λi:num. y(«far»(u, i)))",
			},
			Derive(func(c *Argument) {
				u := c.FixAs[Nat]("u")
				inV := c.Assume()
				c.Do(Simp(Fwd(PortRootedTestDef)))
				c.Show(
					"the tree test, the root test and the stub test at u",
					By(inV, plain[2].At(u), rootCheck.At(u), stubCheck.At(u)))
			}))
		a.Take(y)
		a.Show(
			"the rooted checks at the plain ports",
			By(
				plain[0],
				plain[1],
				passes,
				At(PanelRootedChecks, M, n, B, a.TermAs[Nat]("B ^ 5"), V, σ, b, p, q, y)))
	}),
})}

// PanelRootedSound — a nonempty port map with distinct names below M and n
// distinct terminals among its darts, carrying a labeling that passes the
// rooted tree checks, is a patch. Descending along the parent ports reaches a
// vertex of depth 0 (TreeTestDescent), which the root test makes the vertex of
// the first terminal (PanelFirstTerminal): so there is a terminal and every
// vertex reaches that one, and V is connected. The stub test at the port of
// each terminal finds behind it a vertex with the same label, the vertex
// itself, at the same port: σ fixes the terminal, which is open.
var PanelRootedSound = panelRootedSoundThm{family.Add(registry.ProofEntry{
	Name: "PanelRootedSound",
	Key:  "prop_34c5e7b2cf1a7554",
	Build: family.Theorem(Statement{
		Binders: "∀M n B A:num. " +
			"∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀b:(num → prod(num, num)). " +
			"∀p q y:(num → num).",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"port_names(V, M, p)",
			"injective_on({i:num | i < n}, b)",
			"port_boundary(n, b) ⊆ port_darts(V)",
			"V ≠ ∅",
			"port_checks(V, σ, «label», A, port_rooted_test(M, n, B, q), y)",
		},
		Conclusion: "port_patch(V, σ, n, b)",
	}, func(
		a *Argument,
		M, n, B, A *Expr[Nat],
		V *Expr[Set[Nat]],
		σ *Arrow[portDart, portDart],
		b *Arrow[Nat, portDart],
		p, q, y *Arrow[Nat, Nat],
		portMap, named, distinct, onDarts, nonempty, passes Fact,
	) {
		read := a.Conjuncts(
			GroupPremises(passes, At(PanelRootedRead, M, n, B, A, V, σ, b, p, q, y)),
			"y vanishes off V",
			"y is below A on V",
			"y passes the tree test on the names q at every vertex",
			"a vertex of depth 0 holds the first terminal",
			"behind the port of a terminal lies a vertex with the same label, at the same port")
		tree, root, stub := read[2], read[3], read[4]
		names := a.Conjuncts(
			GroupPremises(distinct, named, PanelNames.At(M, n, V, b, p)),
			"the labels are distinct names below M(n+1)⁴",
			"a port's digit is zero exactly off the boundary",
			"a terminal's digit is its index plus one")
		labels := a.Conjuncts(
			a.Unfolded(names[0], port_tree_label.PortNamesDef),
			"distinct vertices have distinct labels",
			"every label is below M(n+1)⁴")
		label := a.TermAs[Fun[Nat, Nat]]("«label»")
		graph := a.TermAs[Fun2[Nat, Nat, Bool]]("port_simple(σ)")
		r := a.TermAs[Nat]("fst(b(0))")
		first := a.Have(
			"a vertex holds the first terminal exactly when there is a terminal and the vertex carries b(0)",
			"∀v:num. v ∈ V ⇒ («first»(«label»(v)) ⇔ 0 < n ∧ v = fst(b(0)))",
			Derive(func(c *Argument) {
				v := c.FixAs[Nat]("v")
				inV := c.Assume()
				c.Show(
					"the digits of the label",
					By(GroupPremises(distinct, named, onDarts, inV, At(PanelFirstTerminal, M, n, V, b, p, v))))
			}))
		reach := a.Have(
			"every vertex reaches the vertex of the first terminal, and there is a terminal",
			"∀u:num. u ∈ V ⇒ 0 < n ∧ graph_reachable(V, port_simple(σ), u, fst(b(0)))",
			Derive(func(c *Argument) {
				u := c.FixAs[Nat]("u")
				inV := c.Assume()
				w, down := c.UnpackAs[Nat](
					GroupPremises(
						portMap,
						tree,
						inV,
						At(TreeTestDescent, V, σ, c.TermAs[Fun[Nat, Nat]]("λv:num. q(«label»(v))"), y, B, u)),
					"w")
				c.Show(
					"descending from u reaches a vertex of depth 0, the vertex of the first terminal",
					By(down, root.At(w), first.At(w)))
			}))
		v, inV := a.ObtainAs[Nat](
			"V has a vertex",
			"∃v:num. v ∈ V",
			BySets(nonempty))
		positive := a.Have(
			"so there is a terminal",
			"0 < n",
			By(inV, reach.At(v)))
		symmetric := port_map.PortSimpleSymmetric.At(V, σ)
		back := a.Have(
			"the vertex of the first terminal lies in V and reaches every vertex, the graph being symmetric",
			"fst(b(0)) ∈ V ∧ (∀u:num. u ∈ V ⇒ graph_reachable(V, port_simple(σ), fst(b(0)), u))",
			SplitConj(
				Case(
					"it lies in V, reached from v",
					By(inV, reach.At(v), portMap, symmetric, simple_graph.ReachableComponent.At(V, graph, v, r))),
				Case(
					"it reaches every vertex",
					Derive(func(c *Argument) {
						u := c.FixAs[Nat]("u")
						uIn := c.Assume()
						c.Show(
							"turn round the path from u",
							By(uIn, reach.At(u), portMap, symmetric, simple_graph.ReachableComponent.At(V, graph, u, r)))
					}))))
		connected := a.Have(
			"and V is connected, through the vertex of the first terminal",
			"graph_connected(V, port_simple(σ))",
			By(portMap, symmetric, back, simple_graph.ConnectedFromRoot.At(V, graph, r)))
		fixed := a.Have(
			"σ fixes every terminal",
			"∀i:num. i < n ⇒ σ(b(i)) = b(i)",
			Derive(func(c *Argument) {
				i := c.FixAs[Nat]("i")
				below := c.Assume()
				dart := c.Have(
					"the terminal is a dart of V",
					"fst(b(i)) ∈ V ∧ snd(b(i)) < 4",
					BySets(
						below,
						onDarts,
						port_map.PortBoundaryDef,
						port_map.PortDartsDef,
						set_product.InCrossProjections))
				marked := c.Have(
					"its digit is its index plus one, not 0",
					"«digit»(«label»(fst(b(i))), snd(b(i))) ≠ 0",
					ByArith(GroupPremises(below, dart, names[2].At(i))))
				u := c.TermAs[Nat]("fst(b(i))")
				j := c.TermAs[Nat]("snd(b(i))")
				behind := c.Have(
					"so behind its port lies a vertex with the same label, at the same port",
					"«label»(«far»(fst(b(i)), snd(b(i)))) = «label»(fst(b(i))) ∧ "+
						"snd(σ((fst(b(i)), snd(b(i))))) = snd(b(i))",
					By(dart, marked, stub.At(u, j)))
				inside := c.Have(
					"that vertex lies in V",
					"«far»(fst(b(i)), snd(b(i))) ∈ V",
					By(portMap, dart, port_map.PortMapDart.At(V, σ, u, j)))
				itself := c.Have(
					"and has the label of the terminal's vertex, so it is that vertex",
					"«far»(fst(b(i)), snd(b(i))) = fst(b(i))",
					By(behind, inside, dart, labels[0], functions.InjectiveOnDef.At(V, label)))
				c.Show(
					"σ sends the terminal to the vertex itself at the same port",
					By(itself, behind, pairs.PairEta.At(b.Apply(i)), pairs.PairEta.At(c.TermAs[portDart]("σ(b(i))"))))
			}))
		open := a.Have(
			"the terminals are open darts",
			"port_boundary(n, b) ⊆ port_open(V, σ)",
			BySets(fixed, onDarts, port_map.PortBoundaryDef, port_map.PortOpenDef))
		a.Show(
			"a connected port map with n > 0 distinct open terminals is a patch",
			By(portMap, connected, positive, distinct, open, port_map.PortPatchDef))
	}),
})}

// PanelRootedUnique — at most one labeling passes the rooted tree checks: a
// passing labeling passes, at the plain ports, the tree test on the names q
// (PanelRootedRead), so it passes the tree checks on them (PortTreeChecks),
// and two labelings that pass those are equal (TreeLabelsUnique).
var PanelRootedUnique = panelRootedUniqueThm{family.Add(registry.ProofEntry{
	Name: "PanelRootedUnique",
	Key:  "prop_29d3e50e3101514b",
	Build: family.Theorem(Statement{
		Binders: "∀M n B A:num. " +
			"∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀b:(num → prod(num, num)). " +
			"∀p q y z:(num → num).",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"0 < B",
			"port_checks(V, σ, «label», A, port_rooted_test(M, n, B, q), y)",
			"port_checks(V, σ, «label», A, port_rooted_test(M, n, B, q), z)",
		},
		Conclusion: "y = z",
	}, func(
		a *Argument,
		M, n, B, A *Expr[Nat],
		V *Expr[Set[Nat]],
		σ *Arrow[portDart, portDart],
		b *Arrow[Nat, portDart],
		p, q, y, z *Arrow[Nat, Nat],
		portMap, positive, yPasses, zPasses Fact,
	) {
		rooted := a.TermAs[Fun[Nat, Nat]]("λv:num. q(«label»(v))")
		yRead := a.Conjuncts(
			GroupPremises(yPasses, At(PanelRootedRead, M, n, B, A, V, σ, b, p, q, y)),
			"y vanishes off V",
			"y is below A on V",
			"y passes the tree test on the names q",
			"a vertex of depth 0 under y holds the first terminal",
			"behind the port of a terminal lies a vertex with the same label, at the same port")
		zRead := a.Conjuncts(
			GroupPremises(zPasses, At(PanelRootedRead, M, n, B, A, V, σ, b, p, q, z)),
			"z vanishes off V",
			"z is below A on V",
			"z passes the tree test on the names q",
			"a vertex of depth 0 under z holds the first terminal",
			"behind the port of a terminal lies a vertex with the same label, at the same port")
		yTree := a.Have(
			"so y passes the tree checks on the names q",
			"port_checks(V, σ, λv:num. q(«label»(v)), A, port_tree_test(B), y)",
			By(yRead[0], yRead[1], yRead[2], port_tree_label.PortTreeChecks.At(V, σ, rooted, A, B, y)))
		zTree := a.Have(
			"and so does z",
			"port_checks(V, σ, λv:num. q(«label»(v)), A, port_tree_test(B), z)",
			By(zRead[0], zRead[1], zRead[2], port_tree_label.PortTreeChecks.At(V, σ, rooted, A, B, z)))
		a.Show(
			"two labelings passing the tree checks are equal",
			By(portMap, positive, yTree, zTree, port_tree_label.TreeLabelsUnique.At(V, σ, rooted, A, B, y, z)))
	}),
})}
