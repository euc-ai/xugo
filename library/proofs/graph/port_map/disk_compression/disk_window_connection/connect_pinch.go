package disk_window_connection

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_value"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/port_map"
	"github.com/euc-ai/xugo/library/proofs/graph/simple_graph"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/registry"
)

// PinchReach — pinching a window at k, where the vertex of b(k) is reached from the vertex of the
// first stub and the vertex of b(k + 1) is not, leaves fewer vertices unreached from the first stub
// of the pinched walk. Every edge of σ is an edge of the pinched map, which σ is away from the two
// stubs and the new vertex c; c is joined to the vertices of b(k) and b(k + 1); and the pinched walk
// starts at c when k is 0 and at b(0) otherwise, either of which reaches the other. So the pinched
// walk's first vertex reaches everything the first stub's vertex reached, c, and the vertex of
// b(k + 1) besides (UnreachedShrinks).
var PinchReach = pinchReachThm{family.Add(registry.ProofEntry{
	Name: "PinchReach",
	Key:  "prop_8d6f44191fdc2ce2",
	Build: family.Theorem(Statement{
		Binders: "∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀s k c:num. " +
			"∀b:(num → prod(num, num)).",
		Hypotheses: []string{
			"port_window(V, σ, s, b)",
			"k + 1 < s",
			"c ∉ V",
			"graph_reachable(V, port_simple(σ), fst(b(0)), fst(b(k)))",
			"¬graph_reachable(V, port_simple(σ), fst(b(0)), fst(b(k + 1)))",
		},
		Conclusion: "graph_unreached({c} ∪ V, port_simple(«pinched map»), fst(«pinched walk»(0))) < " +
			"graph_unreached(V, port_simple(σ), fst(b(0)))",
	}, func(
		a *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[portDart, portDart],
		s, k, c *Expr[Nat],
		b *Arrow[Nat, portDart],
		window, pair, fresh, reachedK, missedNext Fact,
	) {
		parts := a.Conjuncts(
			a.Unfolded(window, port_map.PortWindowDef),
			"σ is a port map on V",
			"its stubs are listed once each",
			"at open darts")
		mapped, listed, opened := parts[0], parts[1], parts[2]
		united := a.TermAs[Set[Nat]]("{c} ∪ V")
		pinchedGraph := a.TermAs[Fun2[Nat, Nat, Bool]]("port_simple(«pinched map»)")
		next := a.TermAs[Nat]("k + 1")
		indices := a.Have(
			"k and k + 1 are stub indices",
			"k < s ∧ k + 1 < s ∧ ¬(k + 1 = k)",
			ByArith(pair))
		stubs := a.Have(
			"the stubs are darts of V that σ leaves open",
			"∀i:num. i < s ⇒ fst(b(i)) ∈ V ∧ snd(b(i)) < 4 ∧ σ(b(i)) = b(i)",
			By(opened, port_map.PortBoundaryOpenStub))
		apart := a.Have(
			"b(k) and b(k + 1) are different darts",
			"¬(b(k) = b(k + 1))",
			By(listed, indices, functions.InjectiveOnDef))
		offC := a.Have(
			"no stub is a dart of c, which lies off V",
			"∀i p:num. i < s ⇒ ¬(b(i) = (c, p))",
			By(fresh, stubs, pairs.Fst))
		sewn := a.Have(
			"the pinched map sews ports 1 and 2 of c to b(k + 1) and b(k)",
			"«pinched map»((c, 1)) = b(k + 1) ∧ «pinched map»((c, 2)) = b(k) ∧ «pinched map»(b(k)) = (c, 2)",
			ByArith(
				apart,
				indices,
				offC.At(k, a.TermAs[Nat]("1")),
				offC.At(k, a.TermAs[Nat]("2")),
				pairs.PairEq.At(c, a.TermAs[Nat]("1"), c, a.TermAs[Nat]("2"))))
		kept := a.Have(
			"every edge of σ is an edge of the pinched map",
			"∀x y:num. x ∈ V ∧ y ∈ V ∧ port_simple(σ, x, y) ⇒ port_simple(«pinched map», x, y)",
			Derive(func(d *Argument) {
				x := d.FixAs[Nat]("x")
				y := d.FixAs[Nat]("y")
				edge := d.Conjuncts(
					d.Assume(),
					"x lies in V",
					"y lies in V",
					"σ joins x to y")
				xInV, joins := edge[0], edge[2]
				_, port := d.ObtainAs[Nat](
					"the edge leaves x through a port i",
					"∃i:num. i < 4 ∧ fst(σ((x, i))) = y ∧ ¬(x = y)",
					By(joins, port_map.PortSimpleDef.At(σ, x, y), port_map.PortStepDef.At(σ, x, y)))
				same := d.Have(
					"a dart σ moves to another vertex is no stub, nor a port of c: the pinched map is σ there",
					"«pinched map»((x, i)) = σ((x, i))",
					BySets(fresh, xInV, port, indices, stubs.At(k), stubs.At(next), pairs.Fst))
				d.Show(
					"so the pinched map joins x to y through the same port",
					By(same, port, port_map.PortSimpleDef, port_map.PortStepDef))
			}))
		ports := a.Have(
			"1 and 2 are port indices",
			"1 < 4 ∧ 2 < 4",
			ByArith())
		atC := a.Have(
			"c is joined to the vertices of b(k) and b(k + 1)",
			"port_simple(«pinched map», fst(b(k)), c) ∧ "+
				"port_simple(«pinched map», c, fst(b(k))) ∧ "+
				"port_simple(«pinched map», c, fst(b(k + 1)))",
			By(
				fresh,
				ports,
				indices,
				sewn,
				stubs.At(k),
				stubs.At(next),
				port_map.PortSimpleDef,
				port_map.PortStepDef,
				pairs.PairEta.At(b.Apply(k)),
				pairs.Fst))
		steps := a.Have(
			"so an edge of σ is a one-step walk of the pinched map",
			Statement{
				Binders:    "∀x y:num.",
				Hypotheses: []string{"x ∈ V", "y ∈ V", "port_simple(σ, x, y)"},
				Conclusion: "graph_reachable({c} ∪ V, port_simple(«pinched map»), x, y)",
			},
			BySets(kept, simple_graph.AdjacentReachable))
		walks := a.Have(
			"and every walk of σ is a walk of the pinched map",
			Statement{
				Binders:    "∀u v:num.",
				Hypotheses: []string{"graph_reachable(V, port_simple(σ), u, v)"},
				Conclusion: "graph_reachable({c} ∪ V, port_simple(«pinched map»), u, v)",
			},
			By(steps, simple_graph.ReachableLiftInto))
		root := a.Have(
			"the pinched walk starts at a vertex that reaches c and the vertex of b(0)",
			"graph_reachable({c} ∪ V, port_simple(«pinched map»), fst(«pinched walk»(0)), c) ∧ "+
				"graph_reachable({c} ∪ V, port_simple(«pinched map»), fst(«pinched walk»(0)), fst(b(0)))",
			Derive(func(d *Argument) {
				d.Cases(d.TermAs[Bool]("k = 0"))
				d.When(
					"at k = 0 it starts at c, which is joined to the vertex of b(0)",
					func(e *Argument, first Fact) {
						e.Show(
							"c reaches itself and its neighbour",
							BySets(
								first,
								atC,
								indices,
								stubs.At(k),
								simple_graph.ReachableReflexive,
								simple_graph.AdjacentReachable,
								pairs.Fst))
					})
				d.Otherwise(
					"otherwise it starts at b(0), whose vertex reaches the vertex of b(k), a neighbour of c",
					func(e *Argument, later Fact) {
						start := e.Have(
							"the pinched walk starts at b(0)",
							"fst(«pinched walk»(0)) = fst(b(0))",
							ByArith(later))
						ends := e.Have(
							"c and the vertex of b(k) are vertices of the pinched map",
							"c ∈ {c} ∪ V ∧ fst(b(k)) ∈ {c} ∪ V",
							BySets(indices, stubs.At(k)))
						e.Show(
							"the walk of σ to b(k) followed by the edge to c",
							By(
								start,
								ends,
								atC,
								reachedK,
								walks.At(e.TermAs[Nat]("fst(b(0))"), e.TermAs[Nat]("fst(b(k))")),
								simple_graph.ReachableReflexive,
								At(simple_graph.AdjacentReachable.Inst[Nat](), united, pinchedGraph, e.TermAs[Nat]("fst(b(k))"), c),
								simple_graph.ReachableTransitive))
					})
			}))
		reachedOld := a.Have(
			"the pinched walk's first vertex reaches everything the first stub's vertex reached",
			Statement{
				Binders:    "∀v:num.",
				Hypotheses: []string{"graph_reachable(V, port_simple(σ), fst(b(0)), v)"},
				Conclusion: "graph_reachable({c} ∪ V, port_simple(«pinched map»), fst(«pinched walk»(0)), v)",
			},
			By(root, walks, simple_graph.ReachableTransitive))
		reachedNew := a.Have(
			"and c, the one vertex the pinch adds",
			Statement{
				Binders:    "∀v:num.",
				Hypotheses: []string{"v ∈ {c} ∪ V", "v ∉ V"},
				Conclusion: "graph_reachable({c} ∪ V, port_simple(«pinched map»), fst(«pinched walk»(0)), v)",
			},
			BySets(root))
		inside := a.Have(
			"c and the vertex of b(k + 1) are vertices of the pinched map",
			"c ∈ {c} ∪ V ∧ fst(b(k + 1)) ∈ {c} ∪ V",
			BySets(indices, stubs.At(next)))
		reachedNext := a.Have(
			"and the vertex of b(k + 1), a neighbour of c",
			"graph_reachable({c} ∪ V, port_simple(«pinched map»), fst(«pinched walk»(0)), fst(b(k + 1)))",
			By(
				inside,
				atC,
				root,
				At(
					simple_graph.AdjacentReachable.Inst[Nat](),
					united,
					pinchedGraph,
					c,
					a.TermAs[Nat]("fst(b(k + 1))")),
				simple_graph.ReachableTransitive))
		a.Show(
			"so the pinched map leaves fewer vertices unreached",
			By(
				mapped,
				reachedOld,
				reachedNew,
				indices,
				stubs.At(next),
				missedNext,
				reachedNext,
				port_map.PortMapFinite.At(V, σ),
				simple_graph.UnreachedShrinks))
	}),
})}

// PinchStep — a disk window whose stub b(k + 1) sits at a vertex the first stub's vertex does not
// reach, while b(k) sits at one it does, pinched at k with a new vertex c, is a disk window on one
// vertex more whose tables stay within 2^h and whose boundary value over every alphabet from 2^h on
// is the old one, and which leaves fewer vertices unreached from its first stub: PinchWindow,
// PinchDisk, IndicatorTableWithin, PinchReach and PinchValue.
var PinchStep = pinchStepThm{family.Add(registry.ProofEntry{
	Name: "PinchStep",
	Key:  "prop_c2e3bbeacf84903e",
	Build: family.Theorem(Statement{
		Binders: "∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀s k c:num. " +
			"∀b:(num → prod(num, num)). " +
			"∀h:num. " +
			"∀g:(num → (num → num) → int).",
		Hypotheses: []string{
			"port_window(V, σ, s, b)",
			"port_disk(V, σ, s, b)",
			"disk_tables_within(V, h, g)",
			"k + 1 < s",
			"c ∉ V",
			"graph_reachable(V, port_simple(σ), fst(b(0)), fst(b(k)))",
			"¬graph_reachable(V, port_simple(σ), fst(b(0)), fst(b(k + 1)))",
		},
		Conclusion: "∃V':set(num). " +
			"∃σ':(prod(num, num) → prod(num, num)). " +
			"∃b':(num → prod(num, num)). " +
			"∃g':(num → (num → num) → int). " +
			"    port_window(V', σ', s, b') ∧ " +
			"    port_disk(V', σ', s, b') ∧ " +
			"    disk_tables_within(V', h, g') ∧ " +
			"    card(V') ≤ card(V) + 1 ∧ " +
			"    graph_unreached(V', port_simple(σ'), fst(b'(0))) < " +
			"    graph_unreached(V, port_simple(σ), fst(b(0))) ∧ " +
			"    (∀H:num. ∀y:(num → num). " +
			"        h ≤ H ⇒ " +
			"        disk_boundary_value(V', σ', s, b', H, g', y) = disk_boundary_value(V, σ, s, b, H, g, y))",
	},
		func(
			a *Argument,
			V *Expr[Set[Nat]],
			σ *Arrow[portDart, portDart],
			s, k, c *Expr[Nat],
			b *Arrow[Nat, portDart],
			h *Expr[Nat],
			g *Arrow2[Nat, Fun[Nat, Nat], Int],
			window, disk, within, pair, fresh, reachedK, missedNext Fact,
		) {
			tables := a.Conjuncts(
				a.Unfolded(within, disk_value.DiskTablesWithinDef),
				"the tables are bounded by 2^h",
				"and vanish at labels from 2^h on")
			vanishing := tables[1]
			a.Take(a.TermAs[Set[Nat]]("{c} ∪ V"))
			a.Take(a.TermAs[Fun[portDart, portDart]]("«pinched map»"))
			a.Take(a.TermAs[Fun[Nat, portDart]]("«pinched walk»"))
			a.Take(a.TermAs[Fun2[Nat, Fun[Nat, Nat], Int]]("«pinched tables»"))
			pinchedWindow := a.Have(
				"the pinched map is a window along the pinched walk",
				"port_window({c} ∪ V, «pinched map», s, «pinched walk»)",
				By(window, pair, fresh, At(PinchWindow, V, σ, s, k, c, b)))
			pinchedDisk := a.Have(
				"and a disk",
				"port_disk({c} ∪ V, «pinched map», s, «pinched walk»)",
				By(window, disk, pair, fresh, PinchDisk))
			indicated := a.Have(
				"the pinched tables stay within 2^h, c taking the indicator of a condition on its labels",
				"disk_tables_within({c} ∪ V, h, «pinched tables»)",
				By(
					within,
					At(
						disk_value.IndicatorTableWithin,
						V,
						c,
						h,
						g,
						a.TermAs[Fun[Fun[Nat, Nat], Bool]]("λz:(num → num). z(0) = z(1) ∧ z(2) = z(3)"))))
			size := a.Have(
				"the pinch adds one vertex",
				"card({c} ∪ V) ≤ card(V) + 1",
				ByArith(
					window,
					port_map.PortWindowDef.At(V, σ, s, b),
					port_map.PortMapFinite.At(V, σ),
					finite_set.FiniteSing.At(c),
					cardinality.CardSing.At(c),
					cardinality.CardUnionLe.At(a.TermAs[Set[Nat]]("{c}"), V)))
			fewer := a.Have(
				"and leaves fewer vertices unreached",
				"graph_unreached({c} ∪ V, port_simple(«pinched map»), fst(«pinched walk»(0))) < "+
					"graph_unreached(V, port_simple(σ), fst(b(0)))",
				By(window, pair, fresh, reachedK, missedNext, PinchReach))
			value := a.Have(
				"and the boundary value over every alphabet from 2^h on is the old one",
				Statement{
					Binders:    "∀H:num. ∀y:(num → num).",
					Hypotheses: []string{"h ≤ H"},
					Conclusion: "disk_boundary_value({c} ∪ V, " +
						"    «pinched map», " +
						"    s, " +
						"    «pinched walk», " +
						"    H, " +
						"    «pinched tables», " +
						"    y) = " +
						"disk_boundary_value(V, σ, s, b, H, g, y)",
				},
				Derive(func(d *Argument) {
					H := d.FixAs[Nat]("H")
					y := d.FixAs[Fun[Nat, Nat]]("y")
					wide := d.Assume()
					d.Show(
						"the pinch keeps the boundary value",
						By(window, pair, fresh, wide, vanishing, At(PinchValue, V, σ, s, k, c, b, h, H, g, y)))
				}))
			a.Show(
				"so the pinched window is the step",
				By(pinchedWindow, pinchedDisk, indicated, size, fewer, value))
		}),
})}
