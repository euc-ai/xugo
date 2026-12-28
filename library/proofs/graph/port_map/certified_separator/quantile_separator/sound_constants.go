package quantile_separator

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/registry"
)

// RecordConstants — records that pass the round test on a cluster agree across
// it on the merged key (field 8) and, in every slot s, on the load and merged
// key read from the slot's cluster (fields 14 + 7s and 15 + 7s): the round test
// checks each of them across every edge of the cluster, and a value kept
// across the edges of a connected cluster is constant on it (ClusterConstant).
var RecordConstants = recordConstantsThm{family.Add(registry.ProofEntry{
	Name: "RecordConstants",
	Key:  "prop_2e15fc9695009164",
	Build: family.Theorem(Statement{
		Binders: "∀V:set(num). ∀σ:(prod(num, num) → prod(num, num)). ∀p q y:(num → num). ∀Q w u:num.",
		Hypotheses: []string{
			"injective_on(V, p)",
			"port_clusters(V, σ, q)",
			"u ∈ V",
			"∀v:num. v ∈ «C» ⇒ «round check»(q, y, v)",
		},
		Conclusion: "(∀v:num. v ∈ «C» ⇒ «entry»(y(v), 8) = «entry»(y(u), 8)) ∧ " +
			"(∀s:num. " +
			"    s < 1024 ⇒ " +
			"    (∀v:num. " +
			"        v ∈ «C» ⇒ " +
			"        «entry»(y(v), 14 + 7 * s) = «entry»(y(u), 14 + 7 * s) ∧ " +
			"        «entry»(y(v), 15 + 7 * s) = «entry»(y(u), 15 + 7 * s)))",
	}, func(
		a *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
		p, q, y *Arrow[Nat, Nat],
		Q, w, u *Expr[Nat],
		distinct, clustered, inV, passes Fact,
	) {
		keptMerged := a.Have(
			"the merged key is kept across the cluster's edges",
			Statement{
				Binders: "∀v i:num.",
				Hypotheses: []string{
					"v ∈ «C»",
					"i < 4",
					"q(«far»(v, i)) = q(v)",
					"p(«far»(v, i)) ≠ p(v)",
				},
				Conclusion: "«entry»(y(«far»(v, i)), 8) = «entry»(y(v), 8)",
			},
			Derive(func(b *Argument) {
				v := b.FixAs[Nat]("v")
				b.FixAs[Nat]("i")
				given := b.Assume()
				b.Show(
					"read the round test at v",
					By(given, roundParts(b, passes, v, given)[6]))
			}))
		merged := a.Have(
			"so it is the same at every vertex of the cluster",
			"∀v:num. v ∈ «C» ⇒ «entry»(y(v), 8) = «entry»(y(u), 8)",
			By(
				distinct,
				clustered,
				inV,
				keptMerged,
				At(ClusterConstant, V, σ, p, q, a.TermAs[Fun[Nat, Nat]]("λv:num. «entry»(y(v), 8)"), u)))
		slots := a.Have(
			"in each slot the load and merged key read from the slot's cluster are the same across the cluster",
			"∀s:num. "+
				"    s < 1024 ⇒ "+
				"    (∀v:num. "+
				"        v ∈ «C» ⇒ "+
				"        «entry»(y(v), 14 + 7 * s) = «entry»(y(u), 14 + 7 * s) ∧ "+
				"        «entry»(y(v), 15 + 7 * s) = «entry»(y(u), 15 + 7 * s))",
			Derive(func(b *Argument) {
				s := b.FixAs[Nat]("s")
				slot := b.Assume()
				keptLoad := b.Have(
					"the slot's load is kept across the cluster's edges",
					Statement{
						Binders: "∀v i:num.",
						Hypotheses: []string{
							"v ∈ «C»",
							"i < 4",
							"q(«far»(v, i)) = q(v)",
							"p(«far»(v, i)) ≠ p(v)",
						},
						Conclusion: "«entry»(y(«far»(v, i)), 14 + 7 * s) = «entry»(y(v), 14 + 7 * s)",
					},
					Derive(func(c *Argument) {
						v := c.FixAs[Nat]("v")
						c.FixAs[Nat]("i")
						given := c.Assume()
						c.Show(
							"read the round test at v",
							By(given, slotParts(c, roundParts(c, passes, v, given), s, slot)[3]))
					}))
				keptKey := b.Have(
					"the slot's merged key is kept across the cluster's edges",
					Statement{
						Binders: "∀v i:num.",
						Hypotheses: []string{
							"v ∈ «C»",
							"i < 4",
							"q(«far»(v, i)) = q(v)",
							"p(«far»(v, i)) ≠ p(v)",
						},
						Conclusion: "«entry»(y(«far»(v, i)), 15 + 7 * s) = «entry»(y(v), 15 + 7 * s)",
					},
					Derive(func(c *Argument) {
						v := c.FixAs[Nat]("v")
						c.FixAs[Nat]("i")
						given := c.Assume()
						c.Show(
							"read the round test at v",
							By(given, slotParts(c, roundParts(c, passes, v, given), s, slot)[4]))
					}))
				b.Show(
					"both are constant on the cluster",
					By(
						distinct,
						clustered,
						inV,
						keptLoad,
						keptKey,
						At(ClusterConstant, V, σ, p, q, b.TermAs[Fun[Nat, Nat]]("λv:num. «entry»(y(v), 14 + 7 * s)"), u),
						At(ClusterConstant, V, σ, p, q, b.TermAs[Fun[Nat, Nat]]("λv:num. «entry»(y(v), 15 + 7 * s)"), u)))
			}))
		a.Show(
			"the merged key and the slots",
			By(merged, slots))
	}),
})}
