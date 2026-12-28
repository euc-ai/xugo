package disk_window_connection

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/port_map"
	"github.com/euc-ai/xugo/library/proofs/graph/simple_graph"
	"github.com/euc-ai/xugo/library/registry"
)

// ThreadReach — threading a new vertex u onto an open dart p and into the pair of a dart d, where
// the vertex of d is not reached from the vertex of p, leaves fewer vertices unreached from u than
// were unreached from the vertex of p. A vertex reaches itself, so p is not d, and the threaded map
// joins u to the vertices of p and of d (ThreadMap); an edge of σ through d or its mate becomes a
// walk through u, and any other edge of σ is an edge of the threaded map. So u reaches everything
// the vertex of p reached, itself, and the vertex of d besides (UnreachedShrinks).
var ThreadReach = threadReachThm{family.Add(registry.ProofEntry{
	Name: "ThreadReach",
	Key:  "prop_c924c5f198cd7052",
	Build: family.Theorem(Statement{
		Binders: "∀V:set(num). ∀σ:(prod(num, num) → prod(num, num)). ∀u:num. ∀d p:prod(num, num).",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"u ∉ V",
			"d ∈ port_darts(V)",
			"p ∈ port_open(V, σ)",
			"¬graph_reachable(V, port_simple(σ), fst(p), fst(d))",
		},
		Conclusion: "graph_unreached({u} ∪ V, port_simple(«threaded map»), u) < " +
			"graph_unreached(V, port_simple(σ), fst(p))",
		Abbrev: Abbrev{
			{Name: "threaded map", Text: "λe:prod(num, num). " +
				"    COND(e = (u, 1), " +
				"        p, " +
				"        COND(e = p, " +
				"            (u, 1), " +
				"            COND(e = (u, 2), " +
				"                d, " +
				"                COND(e = d, " +
				"                    (u, 2), " +
				"                    COND(e = (u, 3), " +
				"                        COND(σ(d) = d, (u, 3), σ(d)), " +
				"                        COND(e = σ(d) ∧ ¬(σ(d) = d), (u, 3), σ(e)))))))"},
		},
	}, func(
		a *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[portDart, portDart],
		u *Expr[Nat],
		d, p *Expr[portDart],
		mapped, fresh, dart, open, missed Fact,
	) {
		united := a.TermAs[Set[Nat]]("{u} ∪ V")
		oldGraph := a.TermAs[Fun2[Nat, Nat, Bool]]("port_simple(σ)")
		threadedGraph := a.TermAs[Fun2[Nat, Nat, Bool]]("port_simple(«threaded map»)")
		distinct := a.Have(
			"p is not d: the vertex of p reaches itself and does not reach the vertex of d",
			"p ≠ d",
			By(missed, simple_graph.ReachableReflexive.At(V, oldGraph, a.TermAs[Nat]("fst(p)"))))
		threaded := threadMapClauses(a, V, σ, u, d, p, mapped, fresh, dart, open, distinct)
		pFixed := a.Have(
			"p is a dart of V that σ leaves fixed",
			"σ(p) = p ∧ fst(p) ∈ V ∧ snd(p) < 4",
			BySets(open, port_map.PortOpenDef, port_map.PortDartMember))
		dPaired := a.Have(
			"d is a dart at a vertex of V, and σ pairs it with its mate",
			"fst(d) ∈ V ∧ snd(d) < 4 ∧ σ(σ(d)) = d",
			BySets(mapped, dart, port_map.PortMapOnDef, port_map.PortDartMember))
		ports := a.Have(
			"1, 2 and 3 are port indices",
			"1 < 4 ∧ 2 < 4 ∧ 3 < 4",
			ByArith())
		atU := a.Have(
			"u is joined to the vertices of p and of d",
			"port_simple(«threaded map», u, fst(p)) ∧ port_simple(«threaded map», u, fst(d))",
			By(
				fresh,
				threaded.port2,
				threaded.port1,
				ports,
				pFixed,
				dPaired,
				port_map.PortSimpleDef,
				port_map.PortStepDef))
		steps := a.Have(
			"an edge of σ is a walk of the threaded map",
			Statement{
				Binders:    "∀x y:num.",
				Hypotheses: []string{"x ∈ V", "y ∈ V", "port_simple(σ, x, y)"},
				Conclusion: "graph_reachable({u} ∪ V, port_simple(«threaded map»), x, y)",
			},
			Derive(func(b *Argument) {
				x := b.FixAs[Nat]("x")
				y := b.FixAs[Nat]("y")
				edge := b.Conjuncts(
					b.Assume(),
					"x lies in V",
					"y lies in V",
					"σ joins x to y")
				xInV, yInV, joins := edge[0], edge[1], edge[2]
				_, port := b.ObtainAs[Nat](
					"the edge leaves x through a port i",
					"∃i:num. i < 4 ∧ fst(σ((x, i))) = y ∧ ¬(x = y)",
					By(joins, port_map.PortSimpleDef.At(σ, x, y), port_map.PortStepDef.At(σ, x, y)))
				ends := b.Have(
					"x, y and u are vertices of the threaded map, and u is neither x nor y",
					"x ∈ {u} ∪ V ∧ y ∈ {u} ∪ V ∧ u ∈ {u} ∪ V ∧ ¬(x = u) ∧ ¬(y = u)",
					BySets(fresh, xInV, yInV))
				throughU := func(c *Argument, edges Fact) {
					c.Show(
						"so x reaches y through u",
						By(
							ends,
							edges,
							At(simple_graph.AdjacentReachable.Inst[Nat](), united, threadedGraph, x, u),
							At(simple_graph.AdjacentReachable.Inst[Nat](), united, threadedGraph, u, y),
							simple_graph.ReachableTransitive))
				}
				b.Cases(b.TermAs[Bool]("(x, i) = d"))
				b.When(
					"the edge leaves through d, which the threaded map sends to port 2 of u",
					func(c *Argument, atD Fact) {
						throughU(c, c.Have(
							"x is joined to u, and port 3 of u to the mate of d at y",
							"port_simple(«threaded map», x, u) ∧ port_simple(«threaded map», u, y)",
							By(
								atD,
								threaded.atDart,
								threaded.port3Sewn,
								port,
								ports,
								ends,
								pairs.Fst,
								port_map.PortSimpleDef,
								port_map.PortStepDef)))
					})
				b.Otherwise(
					"the edge leaves through another dart",
					func(c *Argument, offDart Fact) {
						c.Cases(c.TermAs[Bool]("(x, i) = σ(d)"))
						c.When(
							"the edge leaves through the mate of d, which the threaded map sends to port 3 of u",
							func(e *Argument, atMate Fact) {
								throughU(e, e.Have(
									"x is joined to u, and port 2 of u to d at y",
									"port_simple(«threaded map», x, u) ∧ port_simple(«threaded map», u, y)",
									By(
										offDart,
										atMate,
										threaded.port2,
										threaded.port3Sewn,
										port,
										ports,
										dPaired,
										ends,
										pairs.Fst,
										port_map.PortSimpleDef,
										port_map.PortStepDef)))
							})
						c.Otherwise(
							"the edge leaves through a dart the threading does not touch",
							func(e *Argument, offMate Fact) {
								same := e.Have(
									"the dart is no port of u and not p, which σ leaves fixed: the threaded map is σ there",
									"«threaded map»((x, i)) = σ((x, i))",
									By(
										offDart,
										offMate,
										threaded.elsewhere.At(e.TermAs[portDart]("(x, i)")),
										port,
										pFixed,
										ends,
										pairs.Fst))
								e.Show(
									"so the threaded map joins x to y through the same port",
									By(
										same,
										port,
										ends,
										port_map.PortSimpleDef,
										port_map.PortStepDef,
										At(simple_graph.AdjacentReachable.Inst[Nat](), united, threadedGraph, x, y)))
							})
					})
			}))
		walks := a.Have(
			"so every walk of σ is a walk of the threaded map",
			Statement{
				Binders:    "∀x y:num.",
				Hypotheses: []string{"graph_reachable(V, port_simple(σ), x, y)"},
				Conclusion: "graph_reachable({u} ∪ V, port_simple(«threaded map»), x, y)",
			},
			By(steps, simple_graph.ReachableLiftInto))
		vertices := a.Have(
			"u and the vertices of p and of d are vertices of the threaded map",
			"u ∈ {u} ∪ V ∧ fst(p) ∈ {u} ∪ V ∧ fst(d) ∈ {u} ∪ V",
			BySets(pFixed, dPaired))
		neighbours := a.Have(
			"u reaches the vertices of p and of d, its neighbours",
			"graph_reachable({u} ∪ V, port_simple(«threaded map»), u, fst(p)) ∧ "+
				"graph_reachable({u} ∪ V, port_simple(«threaded map»), u, fst(d))",
			By(vertices, atU, simple_graph.AdjacentReachable))
		reachedOld := a.Have(
			"u reaches everything the vertex of p reached",
			Statement{
				Binders:    "∀v:num.",
				Hypotheses: []string{"graph_reachable(V, port_simple(σ), fst(p), v)"},
				Conclusion: "graph_reachable({u} ∪ V, port_simple(«threaded map»), u, v)",
			},
			By(walks, neighbours, simple_graph.ReachableTransitive))
		reachedNew := a.Have(
			"and itself, the one vertex the threading adds",
			"∀v:num. v ∈ {u} ∪ V ∧ v ∉ V ⇒ graph_reachable({u} ∪ V, port_simple(«threaded map»), u, v)",
			BySets(simple_graph.ReachableReflexive))
		a.Show(
			"so the threaded map leaves fewer vertices unreached",
			By(
				mapped,
				reachedOld,
				reachedNew,
				dPaired,
				missed,
				neighbours,
				port_map.PortMapFinite.At(V, σ),
				simple_graph.UnreachedShrinks))
	}),
})}
