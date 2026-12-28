package quantile_separator

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/certified_separator/certified_separator"
	"github.com/euc-ai/xugo/library/registry"
)

// RecordLoad — a record that passes the round test on its cluster holds the
// cluster's load in field 7: the round test makes field 7 the size field plus Q
// times the leaving-dart field, and these are the cluster's size and the number
// of darts leaving it (ClusterSize, ClusterLeavingCounts), which is how
// PortLoadByDarts counts the load.
var RecordLoad = recordLoadThm{family.Add(registry.ProofEntry{
	Name: "RecordLoad",
	Key:  "prop_e75609da9fac22b2",
	Build: family.Theorem(Statement{
		Binders: "∀V:set(num). ∀σ:(prod(num, num) → prod(num, num)). ∀p q y:(num → num). ∀Q w u:num.",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"injective_on(V, p)",
			"port_clusters(V, σ, q)",
			"u ∈ V",
			"∀v:num. v ∈ «C» ⇒ «round check»(q, y, v)",
		},
		Conclusion: "«entry»(y(u), 7) = port_load(V, σ, q, Q, q(u))",
	}, func(
		a *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
		p, q, y *Arrow[Nat, Nat],
		Q, w, u *Expr[Nat],
		portMap, distinct, clustered, inV, passes Fact,
	) {
		inC := a.Have(
			"u lies in its own cluster",
			"u ∈ «C»",
			By(inV))
		load := roundParts(a, passes, u, inC)[5]
		size := a.Have(
			"the size field is the cluster's size",
			"«entry»(y(u), 0) = card(«C»)",
			By(portMap, distinct, clustered, inV, passes, inC, At(ClusterSize, V, σ, p, q, y, Q, w, u)))
		leaving := a.Have(
			"the leaving field counts the darts leaving the cluster",
			"«entry»(y(u), 6) = "+
				"card({d:prod(num, num) | d ∈ port_darts(V) ∧ q(fst(d)) = q(u) ∧ q(fst(σ(d))) ≠ q(u)})",
			By(portMap, distinct, clustered, inV, passes, inC, ClusterLeavingCounts.At(V, σ, p, q, y, Q, w, u)))
		a.Show(
			"which is how the load counts",
			By(
				load,
				size,
				leaving,
				portMap,
				certified_separator.PortLoadByDarts.At(V, σ, q, Q, a.TermAs[Nat]("q(u)"))))
	}),
})}
