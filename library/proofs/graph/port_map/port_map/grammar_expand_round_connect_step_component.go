package port_map

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/graph/simple_graph"
	"github.com/euc-ai/xugo/library/registry"
)

// PortComponentClosed — a port map keeps the darts of each component of its graph. A dart of the
// component of z sits at a vertex of V that z reaches; its mate is a dart of V, whose vertex the
// vertex of the dart reaches (PortMateReachable), so z reaches the vertex of the mate too.
var PortComponentClosed = portComponentClosedThm{family.Add(registry.ProofEntry{
	Name: "PortComponentClosed",
	Key:  "prop_1a39c590385b4ad8",
	Build: family.Theorem(Statement{
		Binders: "∀V:set(num). ∀σ:(prod(num, num) → prod(num, num)). ∀z:num. ∀e:prod(num, num).",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"e ∈ port_darts(graph_component(V, port_simple(σ), z))",
		},
		Conclusion: "σ(e) ∈ port_darts(graph_component(V, port_simple(σ), z))",
	}, func(
		a *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[dart, dart],
		z *Expr[Nat],
		e *Expr[dart],
		mapOn, inPart Fact,
	) {
		graph := a.TermAs[Fun2[Nat, Nat, Bool]]("port_simple(σ)")
		part := a.TermAs[Set[Nat]]("graph_component(V, port_simple(σ), z)")
		vertex := a.TermAs[Nat]("fst(e)")
		mate := a.TermAs[dart]("σ(e)")
		mateVertex := a.TermAs[Nat]("fst(σ(e))")
		reached := a.Have(
			"e is a dart at a vertex of V that z reaches",
			"fst(e) ∈ V ∧ snd(e) < 4 ∧ z ∈ V ∧ graph_reachable(V, port_simple(σ), z, fst(e))",
			By(inPart, PortDartMember.At(part, e), simple_graph.InComponent.At(V, graph, z, vertex)))
		paired := a.Have(
			"its mate is a dart of V",
			"fst(σ(e)) ∈ V ∧ snd(σ(e)) < 4",
			By(mapOn, reached, PortMapOnDef.At(V, σ), PortDartMember.At(V, e), PortDartMember.At(V, mate)))
		step := a.Have(
			"the vertex of e reaches the vertex of its mate",
			"graph_reachable(V, port_simple(σ), fst(e), fst(σ(e)))",
			By(reached, paired, PortDartMember.At(V, e), At(PortMateReachable, V, σ, e)))
		a.Show(
			"so z reaches the vertex of the mate, a dart of the component",
			By(
				reached,
				paired,
				step,
				simple_graph.ReachableTransitive.At(V, graph, z, vertex, mateVertex),
				simple_graph.InComponent.At(V, graph, z, mateVertex),
				PortDartMember.At(part, mate)))
	}),
})}
