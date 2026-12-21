package port_map

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_div_mod"
	"github.com/euc-ai/xugo/library/proofs/relations/graph/simple_graph"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// PortEdgesRepresented — given one representative dart from each inner pair,
// every edge of the simple graph is the pair of vertices {fst(d), fst(σ(d))}
// joined by a representative d: an edge from u to v leaves u through a dart
// that σ moves, and that dart or its mate is the representative.
var PortEdgesRepresented = portEdgesRepresentedThm{family.Add(registry.ProofEntry{
	Name: "PortEdgesRepresented",
	Key:  "prop_a2a2edbfedf7ade2",
	Build: family.Theorem(Statement{
		Binders: "∀V:set(num). ∀σ:(prod(num, num) → prod(num, num)). ∀H:set(prod(num, num)).",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"H ⊆ «paired inner darts»(V, σ)",
			"«paired inner darts»(V, σ) = H ∪ image(σ, H)",
		},
		Conclusion: "graph_edges(V, port_simple(σ)) ⊆ image(«vertex pair»(σ), H)",
		Abbrev: Abbrev{
			{Name: "paired inner darts", Text: "λ(V:set(num)) (σ:(prod(num, num) → prod(num, num))). " +
				"    port_darts(V) ∖ port_open(V, σ)"},
			{Name: "vertex pair", Text: "λ(σ:(prod(num, num) → prod(num, num))) (d:prod(num, num)). " +
				"    {fst(d), fst(σ(d))}"},
		},
	}, func(
		a *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[dart, dart],
		H *Expr[Set[dart]],
		mapped, inside, covers Fact,
	) {
		inner := a.TermAs[Set[dart]]("«paired inner darts»(V, σ)")
		a.Show(
			"an edge comes from a dart and its mate, one of which is a representative",
			Simp(Fwd(set_basic.SubsetDef)),
			Derive(func(b *Argument) {
				b.FixAs[Set[Nat]]("e")
				isEdge := b.Assume()
				u, v, ends := b.Unpack2As[Nat, Nat](
					b.Unfolded(isEdge, simple_graph.EdgesDef),
					"u",
					"v")
				d, realizes := b.ObtainAs[dart](
					"a dart d at u is paired with a dart at v",
					"∃d:prod(num, num). d ∈ port_darts(V) ∧ fst(d) = u ∧ fst(σ(d)) = v ∧ u ≠ v",
					By(ends, PortSimpleDart.At(V, σ, u, v)))
				moved := b.Have(
					"σ moves d to another vertex",
					"σ(d) ≠ d",
					By(Normalized, realizes))
				innerD := b.Have(
					"so d is inner",
					"d ∈ «paired inner darts»(V, σ)",
					BySets(realizes, moved, PortOpenDef.At(V, σ)))
				mate := b.Have(
					"σ returns the mate of d to d",
					"σ(σ(d)) = d",
					By(mapped, innerD, PortInnerMate.At(V, σ, d)))
				represented := b.Have(
					"d or its mate is a representative",
					"d ∈ H ∨ σ(d) ∈ H",
					By(
						innerD,
						inside,
						covers,
						mapped,
						At(PortInnerMate, V, σ),
						functions.SelectedPairsMember.At(inner, H, σ, d)))
				sameEdge := b.Have(
					"d and its mate both join u and v",
					"«vertex pair»(σ, d) = e ∧ «vertex pair»(σ, σ(d)) = e",
					BySets(realizes, ends, mate))
				b.Show(
					"so e is the vertex pair of a representative",
					BySets(represented, sameEdge))
			}))
	}),
})}

// PortInnerPairCount — the inner darts of a connected port map come in pairs,
// and there are at least as many pairs as vertices less one: the edges of the
// simple graph number at least the vertices less one, and each edge is the
// vertex pair of a representative of an inner pair.
var PortInnerPairCount = portInnerPairCountThm{family.Add(registry.ProofEntry{
	Name: "PortInnerPairCount",
	Key:  "prop_477e8a699b781fdc",
	Reading: "The inner darts of a connected port map come in " +
		"pairs, with at least one pair per vertex after the first.",
	Build: family.Theorem(Statement{
		Binders: "∀V:set(num). ∀σ:(prod(num, num) → prod(num, num)).",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"graph_connected(V, port_simple(σ))",
		},
		Conclusion: "card(«paired inner darts»(V, σ)) = 2 * div(card(«paired inner darts»(V, σ)), 2) ∧ " +
			"card(V) ≤ div(card(«paired inner darts»(V, σ)), 2) + 1",
		Abbrev: Abbrev{
			{Name: "paired inner darts", Text: "λ(V:set(num)) (σ:(prod(num, num) → prod(num, num))). " +
				"    port_darts(V) ∖ port_open(V, σ)"},
			{Name: "vertex pair", Text: "λ(σ:(prod(num, num) → prod(num, num))) (d:prod(num, num)). " +
				"    {fst(d), fst(σ(d))}"},
		},
	}, func(
		a *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[dart, dart],
		mapped, connected Fact,
	) {
		inner := a.TermAs[Set[dart]]("«paired inner darts»(V, σ)")
		finiteV := a.Have(
			"the port map has finitely many vertices",
			"finite(V)",
			By(mapped, PortMapOnDef.At(V, σ)))
		finiteInner := a.Have(
			"so finitely many inner darts",
			"finite(«paired inner darts»(V, σ))",
			By(
				finiteV,
				PortDartsFinite.At(V),
				finite_set.FiniteDiff.At(
					a.TermAs[Set[dart]]("port_darts(V)"), a.TermAs[Set[dart]]("port_open(V, σ)"))))
		H, representatives := a.ObtainAs[Set[dart]](
			"σ pairs the inner darts without fixed points: choose one representative in each pair",
			"∃H:set(prod(num, num)). "+
				"    H ⊆ «paired inner darts»(V, σ) ∧ "+
				"    «paired inner darts»(V, σ) = H ∪ image(σ, H) ∧ "+
				"    H ∩ image(σ, H) = ∅ ∧ "+
				"    card(«paired inner darts»(V, σ)) = 2 * card(H)",
			By(
				finiteInner,
				mapped,
				At(PortInnerMate, V, σ),
				cardinality.InvolutionRepresentatives.At(inner, σ)))
		half := a.Have(
			"so the inner darts are even in number and H counts their pairs",
			"card(H) = div(card(«paired inner darts»(V, σ)), 2)",
			ByArith(representatives, nat_div_mod.DivMult.At(a.TermAs[Nat]("2"), a.TermAs[Nat]("card(H)"))))
		R := a.TermAs[Fun2[Nat, Nat, Bool]]("port_simple(σ)")
		edgesCover := a.Have(
			"connectivity needs at least as many edges as vertices less one",
			"card(V) ≤ card(graph_edges(V, port_simple(σ))) + 1",
			By(finiteV, connected, mapped, PortProjection.At(V, σ), simple_graph.ConnectedEdgeCount.At(V, R)))
		represented := a.Have(
			"each edge is the vertex pair of a representative",
			"graph_edges(V, port_simple(σ)) ⊆ image(«vertex pair»(σ), H)",
			By(mapped, representatives, PortEdgesRepresented.At(V, σ, H)))
		finiteH := a.Have(
			"the representatives are finitely many",
			"finite(H)",
			By(finiteInner, representatives, finite_set.FiniteSubset.At(H, inner)))
		pairOf := a.TermAs[Fun[dart, Set[Nat]]]("«vertex pair»(σ)")
		edgeCount := a.Have(
			"so there are no more edges than representatives",
			"card(graph_edges(V, port_simple(σ))) ≤ card(H)",
			ByArith(
				finiteH,
				represented,
				finite_set.FiniteImage.At(pairOf, H),
				cardinality.CardSubset.At(
					a.TermAs[Set[Set[Nat]]]("graph_edges(V, port_simple(σ))"),
					a.TermAs[Set[Set[Nat]]]("image(«vertex pair»(σ), H)")),
				cardinality.CardImageLe.At(pairOf, H)))
		a.Show(
			"twice the pair count is the inner dart count, and the pairs number at least the vertices less one",
			ByArith(representatives, half, edgesCover, edgeCount))
	}),
})}
