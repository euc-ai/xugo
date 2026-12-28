package quantile_separator

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/certified_separator/port_tree_label"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/port_map"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/registry"
)

// LeavingBound — the ports of the cluster of key κ towards keys of a property
// that κ lacks, counted vertex by vertex, are at most the darts leaving the
// cluster, and those are at most 4M when the names are below M: counted by
// vertex they are darts of the cluster towards other keys (DartsByVertex), and
// every dart is one of the four ports of a vertex, of which there are at most
// M (PortNamesCard).
var LeavingBound = leavingBoundThm{family.Add(registry.ProofEntry{
	Name: "LeavingBound",
	Key:  "prop_3209c273b79c69bc",
	Build: family.Theorem(Statement{
		Binders: "∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀p q:(num → num). " +
			"∀R:(num → bool). " +
			"∀M κ:num.",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"port_names(V, M, p)",
			"∀k:num. R(k) ⇒ k ≠ κ",
		},
		Conclusion: "sum(«members»(κ), " +
			"    λv:num. sum({i:num | i < 4}, λi:num. COND(R(q(«far»(v, i))), 1, 0))) ≤ " +
			"card(«leaving»(κ)) ∧ " +
			"card(«leaving»(κ)) ≤ 4 * M",
		Abbrev: Abbrev{
			{Name: "towards", Text: "{d:prod(num, num) | d ∈ port_darts(V) ∧ q(fst(d)) = κ ∧ R(q(fst(σ(d))))}"},
		},
	}, func(
		a *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
		p, q *Arrow[Nat, Nat],
		R *Arrow[Nat, Bool],
		M, κ *Expr[Nat],
		portMap, named, others Fact,
	) {
		finite := a.Have(
			"V is finite",
			"finite(V)",
			By(portMap, port_map.PortMapOnDef))
		darts := a.Conjuncts(
			GroupPremises(finite, port_map.PortDartCount.At(V)),
			"its darts are finitely many",
			"four to a vertex")
		few := a.Have(
			"at most M vertices carry the names",
			"card(V) ≤ M",
			By(finite, named, port_tree_label.PortNamesCard.At(V, M, p)))
		allDarts := a.TermAs[Set[Prod[Nat, Nat]]]("port_darts(V)")
		leaving := a.TermAs[Set[Prod[Nat, Nat]]]("«leaving»(κ)")
		inside := a.Have(
			"the leaving darts are darts of V",
			"«leaving»(κ) ⊆ port_darts(V)",
			BySets())
		finiteLeaving := a.Have(
			"so they are finitely many",
			"finite(«leaving»(κ))",
			By(darts[0], inside, finite_set.FiniteSubset.At(leaving, allDarts)))
		someDarts := a.Have(
			"they are some of the darts",
			"card(«leaving»(κ)) ≤ card(port_darts(V))",
			By(darts[0], inside, cardinality.CardSubset.At(leaving, allDarts)))
		towards := a.Have(
			"the darts towards the property leave the cluster",
			"«towards» ⊆ «leaving»(κ)",
			BySets(others))
		a.Show(
			"both bounds",
			SplitConj(
				Case(
					"counted by vertex, they are some of the leaving darts",
					By(
						portMap,
						towards,
						finiteLeaving,
						DartsByVertex.At(V, σ, q, R, κ),
						cardinality.CardSubset.At(a.TermAs[Set[Prod[Nat, Nat]]]("«towards»"), leaving))),
				Case(
					"the leaving darts are at most four per vertex",
					ByArith(darts[1], few, someDarts))))
	}),
})}
