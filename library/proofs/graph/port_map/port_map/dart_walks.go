package port_map

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/graph/simple_graph"
	"github.com/euc-ai/xugo/library/registry"
)

// PortMateReachable — the vertex of a dart of V reaches, in the simple graph, the vertex of its
// mate when that vertex lies in V: the two vertices are one, or the dart joins them by an edge.
var PortMateReachable = portMateReachableThm{family.Add(registry.ProofEntry{
	Name: "PortMateReachable",
	Key:  "prop_e46be1cb8fe2e4e8",
	Build: family.Theorem(Statement{
		Binders: "∀V:set(num). ∀σ:(prod(num, num) → prod(num, num)). ∀d:prod(num, num).",
		Hypotheses: []string{
			"d ∈ port_darts(V)",
			"fst(σ(d)) ∈ V",
		},
		Conclusion: "graph_reachable(V, port_simple(σ), fst(d), fst(σ(d)))",
	}, func(a *Argument, V *Expr[Set[Nat]], σ *Arrow[dart, dart], d *Expr[dart], isDart, mateIn Fact) {
		graph := a.TermAs[Fun2[Nat, Nat, Bool]]("port_simple(σ)")
		vertex := a.TermAs[Nat]("fst(d)")
		mateVertex := a.TermAs[Nat]("fst(σ(d))")
		here := a.Have(
			"the vertex of d lies in V",
			"fst(d) ∈ V",
			By(isDart, PortDartMember.At(V, d)))
		a.Cases(a.Term("fst(σ(d)) = fst(d)"))
		a.When(
			"the mate sits at the vertex of d, which reaches itself",
			func(b *Argument, same Fact) {
				b.Show(
					"by the walk with no steps",
					By(Normalized, same, simple_graph.ReachableReflexive.At(V, graph, vertex)))
			})
		a.Otherwise(
			"the mate sits at another vertex, which d joins to its own by an edge",
			func(b *Argument, apart Fact) {
				edge := b.Have(
					"d is a dart at its vertex paired with a dart at the other",
					"port_simple(σ, fst(d), fst(σ(d)))",
					By(here, isDart, apart, PortSimpleDart.At(V, σ, vertex, mateVertex)))
				b.Show(
					"and an edge between vertices of V is a walk",
					By(here, mateIn, edge, simple_graph.AdjacentReachable.At(V, graph, vertex, mateVertex)))
			})
	}),
})}
