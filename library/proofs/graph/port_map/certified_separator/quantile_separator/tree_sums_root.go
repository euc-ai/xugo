package quantile_separator

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/certified_separator/port_tree_label"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/port_map"
	"github.com/euc-ai/xugo/library/proofs/graph/simple_graph"
	"github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_sum"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// PortValueConstant — on a port map whose vertices carry distinct names and
// whose links connect them, a value that does not change across a port to
// another vertex is the same at every vertex: a link is a port to another
// vertex, whose name differs, and the value travels along the paths.
var PortValueConstant = portValueConstantThm{family.Add(registry.ProofEntry{
	Name: "PortValueConstant",
	Key:  "prop_77556ee912af15b3",
	Build: family.Theorem(Statement{
		Binders: "∀V:set(num). ∀σ:(prod(num, num) → prod(num, num)). ∀p L:(num → num). ∀x y:num.",
		Hypotheses: []string{
			"injective_on(V, p)",
			"graph_connected(V, port_simple(σ))",
			"∀v i:num. v ∈ V ∧ i < 4 ∧ «far»(v, i) ∈ V ∧ p(«far»(v, i)) ≠ p(v) ⇒ L(«far»(v, i)) = L(v)",
			"x ∈ V",
			"y ∈ V",
		},
		Conclusion: "L(y) = L(x)",
	}, func(
		a *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
		p, L *Arrow[Nat, Nat],
		x, y *Expr[Nat],
		distinct, connected, across, inX, inY Fact,
	) {
		step := a.Have(
			"L keeps its value at x across a link",
			"∀v z:num. v ∈ V ∧ z ∈ V ∧ port_simple(σ, v, z) ∧ L(v) = L(x) ⇒ L(z) = L(x)",
			Derive(func(b *Argument) {
				v := b.FixAs[Nat]("v")
				z := b.FixAs[Nat]("z")
				edge := b.Conjuncts(
					b.Assume(),
					"v is a vertex",
					"z is a vertex",
					"z is another vertex behind a port of v",
					"L takes its value at x at v")
				i, behind := b.ObtainAs[Nat](
					"z lies behind a port i of v and is not v",
					"∃i:num. i < 4 ∧ fst(σ((v, i))) = z ∧ z ≠ v",
					By(Normalized, edge[2], port_map.PortSimpleDef.At(σ, v, z), port_map.PortStepDef.At(σ, v, z)))
				named := b.Have(
					"so z has another name than v",
					"p(«far»(v, i)) ≠ p(v)",
					By(Normalized, behind, edge[0], edge[1], b.Unfolded(distinct, functions.InjectiveOnDef).At(v, z)))
				b.Show(
					"L does not change across the port",
					By(behind, named, edge[0], edge[1], edge[3], across.At(v, i)))
			}))
		edges := a.TermAs[Fun2[Nat, Nat, Bool]]("port_simple(σ)")
		path := a.Have(
			"the links connect V, so y is reached from x",
			"graph_reachable(V, port_simple(σ), x, y)",
			By(connected, inX, inY, simple_graph.ConnectedDef.At(V, edges)))
		a.Show(
			"the value at x travels along the path to y",
			By(
				step,
				path,
				simple_graph.ReachablePreserves.At(
					V, edges, a.TermAs[Fun[Nat, Bool]]("λz:num. L(z) = L(x)"), x, y)))
	}),
})}

// TreeSumsAtRoot — on a connected port map with distinct names and a labeling
// that passes the tree test, a value L that equals the subtree totals S at a
// vertex of depth 0 and does not change across an edge is the sum of all the
// weights at every vertex. Some totals reach that sum at a vertex r of depth 0
// (TreeSumsExist), S agrees with them (TreeSumsUnique), and L carries its value
// at r to every vertex (PortValueConstant).
var TreeSumsAtRoot = treeSumsAtRootThm{family.Add(registry.ProofEntry{
	Name: "TreeSumsAtRoot",
	Key:  "prop_f6553defdc79fc56",
	Build: family.Theorem(Statement{
		Binders: "∀V:set(num). ∀σ:(prod(num, num) → prod(num, num)). ∀q T c S L:(num → num). ∀B v:num.",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"injective_on(V, q)",
			"graph_connected(V, port_simple(σ))",
			"0 < B",
			"∀u:num. " +
				"    u ∈ V ⇒ " +
				"    port_tree_test(B, " +
				"        q(u), " +
				"        T(u), " +
				"        λi:num. snd(σ((u, i))), " +
				"        λi:num. q(«far»(u, i)), " +
				"        λi:num. T(«far»(u, i)))",
			"∀u:num. " +
				"    u ∈ V ⇒ " +
				"    S(u) = c(u) + sum({i:num | i < 4}, λi:num. COND(«child port»(u, i), S(«far»(u, i)), 0))",
			"∀u:num. u ∈ V ∧ «depth»(T(u)) = 0 ⇒ L(u) = S(u)",
			"∀u i:num. u ∈ V ∧ i < 4 ∧ q(«far»(u, i)) ≠ q(u) ⇒ L(«far»(u, i)) = L(u)",
			"v ∈ V",
		},
		Conclusion: "L(v) = sum(V, c)",
	}, func(
		a *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
		q, T, c, S, L *Arrow[Nat, Nat],
		B, v *Expr[Nat],
		portMap, distinct, connected, positive, tested, sums, atRoot, across, inV Fact,
	) {
		nonempty := a.Have(
			"V has the vertex v",
			"V ≠ ∅",
			By(Normalized, inV, set_basic.MemberNotEmpty.At(V)))
		S2, r, reached := a.Obtain2As[Fun[Nat, Nat], Nat](
			"some totals reach the sum of the weights at a vertex r of depth 0",
			"∃S₂:(num → num). ∃r:num. "+
				"    (∀x:num. "+
				"        x ∈ V ⇒ "+
				"        S₂(x) = "+
				"        c(x) + sum({i:num | i < 4}, λi:num. COND(«child port»(x, i), S₂(«far»(x, i)), 0))) ∧ "+
				"    r ∈ V ∧ "+
				"    «depth»(T(r)) = 0 ∧ "+
				"    S₂(r) = sum(V, c)",
			By(
				portMap,
				distinct,
				connected,
				tested,
				nonempty,
				port_tree_label.TreeSumsExist.At(V, σ, q, T, c, B)))
		rooted := a.Conjuncts(
			reached,
			"they add the weights along the tree",
			"r is a vertex",
			"r has depth 0",
			"r holds the sum of the weights")
		root := a.Have(
			"so L takes the sum of the weights at r",
			"L(r) = sum(V, c)",
			By(
				rooted[1],
				rooted[2],
				rooted[3],
				atRoot.At(r),
				portMap,
				positive,
				sums,
				rooted[0],
				port_tree_label.TreeSumsUnique.At(V, σ, q, T, c, S, S2, B, r)))
		a.Show(
			"L does not change across a link, so it takes the sum of the weights at v as at r",
			By(
				Normalized,
				root,
				distinct,
				connected,
				across,
				rooted[1],
				inV,
				At(PortValueConstant, V, σ, q, L, r, v)))
	}),
})}

// TreeSizeField — on a connected port map with distinct names, a labeling that
// passes the tree test holds the number of vertices in its lowest digit at every
// vertex: the totals add one per vertex down the tree, the root's size is its
// total, and the size is the same across an edge (TreeSumsAtRoot).
var TreeSizeField = treeSizeFieldThm{family.Add(registry.ProofEntry{
	Name: "TreeSizeField",
	Key:  "prop_bab6efdc2810a702",
	Build: family.Theorem(Statement{
		Binders: "∀V:set(num). ∀σ:(prod(num, num) → prod(num, num)). ∀q T:(num → num). ∀B v:num.",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"injective_on(V, q)",
			"graph_connected(V, port_simple(σ))",
			"0 < B",
			"∀u:num. " +
				"    u ∈ V ⇒ " +
				"    port_tree_test(B, " +
				"        q(u), " +
				"        T(u), " +
				"        λi:num. snd(σ((u, i))), " +
				"        λi:num. q(«far»(u, i)), " +
				"        λi:num. T(«far»(u, i)))",
			"v ∈ V",
		},
		Conclusion: "rem(T(v), B) = card(V)",
	}, func(
		a *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
		q, T *Arrow[Nat, Nat],
		B, v *Expr[Nat],
		portMap, distinct, connected, positive, tested, inV Fact,
	) {
		read := a.Have(
			"at each vertex the test adds the children's totals, gives "+
				"the root its size as total and keeps the size across an edge",
			Statement{
				Binders:    "∀u:num.",
				Hypotheses: []string{"u ∈ V"},
				Conclusion: "«total»(T(u)) = " +
					"1 + sum({i:num | i < 4}, λi:num. COND(«child port»(u, i), «total»(T(«far»(u, i))), 0)) ∧ " +
					"(«depth»(T(u)) = 0 ⇒ rem(T(u), B) = «total»(T(u))) ∧ " +
					"(∀i:num. i < 4 ∧ q(«far»(u, i)) ≠ q(u) ⇒ rem(T(«far»(u, i)), B) = rem(T(u), B))",
			},
			Derive(func(b *Argument) {
				u := b.FixAs[Nat]("u")
				inV := b.Assume()
				b.Show(
					"read the test at u",
					By(b.Unfolded(GroupPremises(inV, tested.At(u)), port_tree_label.PortTreeTestDef)))
			}))
		sums := a.Have(
			"the totals add one per vertex down the tree",
			Statement{
				Binders:    "∀u:num.",
				Hypotheses: []string{"u ∈ V"},
				Conclusion: "«total»(T(u)) = " +
					"1 + sum({i:num | i < 4}, λi:num. COND(«child port»(u, i), «total»(T(«far»(u, i))), 0))",
			},
			By(read))
		atRoot := a.Have(
			"at a vertex of depth 0 the size is the total",
			"∀u:num. u ∈ V ∧ «depth»(T(u)) = 0 ⇒ rem(T(u), B) = «total»(T(u))",
			By(read))
		across := a.Have(
			"the size is the same across an edge",
			"∀u i:num. u ∈ V ∧ i < 4 ∧ q(«far»(u, i)) ≠ q(u) ⇒ rem(T(«far»(u, i)), B) = rem(T(u), B)",
			By(read))
		finite := a.Conjuncts(
			a.Unfolded(portMap, port_map.PortMapOnDef),
			"V is finite",
			"σ fixes what is not a dart",
			"σ is an involution of the darts")
		counted := a.Have(
			"one per vertex adds up to the number of vertices",
			"sum(V, λv:num. 1) = card(V)",
			ByArith(finite[0], nat_sum.SumConst.At(V, a.TermAs[Nat]("1"))))
		a.Show(
			"the size at v is the sum of the weights",
			By(
				counted,
				GroupPremises(
					portMap,
					distinct,
					connected,
					positive,
					tested,
					sums,
					atRoot,
					across,
					inV,
					TreeSumsAtRoot.At(
						V,
						σ,
						q,
						T,
						a.TermAs[Fun[Nat, Nat]]("λv:num. 1"),
						a.TermAs[Fun[Nat, Nat]]("λv:num. «total»(T(v))"),
						a.TermAs[Fun[Nat, Nat]]("λv:num. rem(T(v), B)"),
						B,
						v))))
	}),
})}
