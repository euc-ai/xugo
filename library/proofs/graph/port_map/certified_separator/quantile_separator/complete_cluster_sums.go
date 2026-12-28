package quantile_separator

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/certified_separator/port_tree_label"
	"github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_sum"
	"github.com/euc-ai/xugo/library/registry"
)

// ClusterSums — when the cluster of u, read as a port map of its own, carries
// labels that pass the tree test, every weight has subtree totals on it: each
// vertex holds its weight plus the totals behind the ports that lead one level
// down inside the cluster, a vertex of depth 0 holds the weight of the whole
// cluster, and no total exceeds it. The cluster map is a connected port map with
// distinct names (ClusterPortMap), so TreeSumsExist gives the totals and
// TreeRootUnique makes every vertex of depth 0 its root; the cluster map keeps a
// port into the cluster and fixes one that leaves it (ClusterDarts).
var ClusterSums = clusterSumsThm{family.Add(registry.ProofEntry{
	Name: "ClusterSums",
	Key:  "prop_932651383a17f6c3",
	Build: family.Theorem(Statement{
		Binders: "∀V:set(num). ∀σ:(prod(num, num) → prod(num, num)). ∀p q z W:(num → num). ∀B u:num.",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"injective_on(V, p)",
			"port_clusters(V, σ, q)",
			"u ∈ V",
			"∀v:num. " +
				"    v ∈ «C» ⇒ " +
				"    port_tree_test(B, " +
				"        p(v), " +
				"        z(v), " +
				"        λi:num. snd(«cluster map»((v, i))), " +
				"        λi:num. p(fst(«cluster map»((v, i)))), " +
				"        λi:num. z(fst(«cluster map»((v, i)))))",
		},
		Conclusion: "∃S:(num → num). ∀v:num. " +
			"    v ∈ «C» ⇒ " +
			"    S(v) = " +
			"    W(v) + sum({i:num | i < 4}, λi:num. COND(«cluster child»(v, i), S(«far»(v, i)), 0)) ∧ " +
			"    («depth»(z(v)) = 0 ⇒ S(v) = sum(«C», W)) ∧ " +
			"    S(v) ≤ sum(«C», W)",
		Abbrev: Abbrev{
			{Name: "cluster child", Text: "λv i:num. " +
				"    q(«far»(v, i)) = q(u) ∧ " +
				"    p(«far»(v, i)) ≠ p(v) ∧ " +
				"    «depth»(z(«far»(v, i))) = «depth»(z(v)) + 1 ∧ " +
				"    «port»(z(«far»(v, i))) = snd(σ((v, i)))"},
			{Name: "inner child", Text: "λv i:num. " +
				"    p(fst(«cluster map»((v, i)))) ≠ p(v) ∧ " +
				"    «depth»(z(fst(«cluster map»((v, i))))) = «depth»(z(v)) + 1 ∧ " +
				"    «port»(z(fst(«cluster map»((v, i))))) = snd(«cluster map»((v, i)))"},
		},
	}, func(
		a *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
		p, q, z, W *Arrow[Nat, Nat],
		B, u *Expr[Nat],
		portMap, distinct, clustered, inV, labelled Fact,
	) {
		cluster := a.TermAs[Set[Nat]]("«C»")
		clusterMap := a.TermAs[Fun[Prod[Nat, Nat], Prod[Nat, Nat]]]("«cluster map»")
		frame := a.Conjuncts(
			GroupPremises(portMap, distinct, clustered, inV, ClusterPortMap.At(V, σ, p, q, u)),
			"the cluster map is a port map on the cluster",
			"its names are distinct",
			"it is connected")
		nonempty := a.Have(
			"the cluster holds u",
			"«C» ≠ ∅",
			BySets(inV))
		S, r, totals := a.Obtain2As[Fun[Nat, Nat], Nat](
			"the totals of the cluster map, and its root",
			"∃S:(num → num). ∃r:num. "+
				"    (∀v:num. "+
				"        v ∈ «C» ⇒ "+
				"        S(v) = "+
				"        W(v) + "+
				"        sum({i:num | i < 4}, "+
				"            λi:num. COND(«inner child»(v, i), S(fst(«cluster map»((v, i)))), 0))) ∧ "+
				"    r ∈ «C» ∧ "+
				"    «depth»(z(r)) = 0 ∧ "+
				"    S(r) = sum(«C», W) ∧ "+
				"    (∀v:num. v ∈ «C» ⇒ S(v) ≤ sum(«C», W))",
			By(
				nonempty,
				labelled,
				frame[0],
				frame[1],
				frame[2],
				port_tree_label.TreeSumsExist.At(cluster, clusterMap, p, z, W, B)))
		parts := a.Conjuncts(
			totals,
			"each total adds the totals of the children",
			"r is in the cluster",
			"r has depth 0",
			"r holds the whole weight",
			"no total exceeds it")
		a.Take(S)
		v := a.FixAs[Nat]("v")
		inside := a.Assume()
		portwise := a.Have(
			"port by port, the children read through σ",
			Statement{
				Binders:    "∀i:num.",
				Hypotheses: []string{"i ∈ {i:num | i < 4}"},
				Conclusion: "COND(«inner child»(v, i), S(fst(«cluster map»((v, i)))), 0) = " +
					"COND(«cluster child»(v, i), S(«far»(v, i)), 0)",
			},
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				port := b.Assume()
				dart := b.Have(
					"the cluster map at the port",
					"«cluster map»((v, i)) = COND(q(fst(σ((v, i)))) = q(u), σ((v, i)), (v, i))",
					By(portMap, inside, port, ClusterDarts.At(V, σ, q, u, v, i)))
				b.Cases(b.TermAs[Bool]("q(«far»(v, i)) = q(u)"))
				b.When(
					"the cluster map keeps a port inside the cluster",
					func(c *Argument, kept Fact) {
						c.Show(
							"it is σ's port",
							By(dart, kept))
					})
				b.Otherwise(
					"the cluster map fixes a port leaving the cluster",
					func(c *Argument, leaving Fact) {
						c.Show(
							"it leads back to v, a vertex of the same name",
							By(dart, leaving, pairs.Fst))
					})
			}))
		a.Show(
			"the totals, the root and the bound",
			SplitConjAll(
				Case(
					"the children read through σ",
					By(
						inside,
						portwise,
						parts[0].At(v),
						nat_sum.Congruence.At(
							a.TermAs[Set[Nat]]("{i:num | i < 4}"),
							a.TermAs[Fun[Nat, Nat]]("λi:num. COND(«inner child»(v, i), S(fst(«cluster map»((v, i)))), 0)"),
							a.TermAs[Fun[Nat, Nat]]("λi:num. COND(«cluster child»(v, i), S(«far»(v, i)), 0)")))),
				Case(
					"a vertex of depth 0 is the root",
					Derive(func(b *Argument) {
						root := b.Assume()
						b.Show(
							"v is r",
							By(
								labelled,
								frame[1],
								frame[2],
								inside,
								parts[1],
								root,
								parts[2],
								parts[3],
								port_tree_label.TreeRootUnique.At(cluster, clusterMap, p, z, B, v, r)))
					})),
				Case(
					"no total exceeds the whole weight",
					By(inside, parts[4].At(v)))))
	}),
})}
