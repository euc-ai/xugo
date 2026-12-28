package quantile_separator

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/certified_separator/port_tree_label"
	"github.com/euc-ai/xugo/library/proofs/graph/simple_graph"
	"github.com/euc-ai/xugo/library/registry"
)

// ClusterTreeLabels — the cluster of u, read as a port map of its own, carries
// tree labels in base B that pass the tree test at each of its vertices and
// whose size field is the size of the cluster: the cluster map is a connected
// port map with distinct names (ClusterPortMap), so TreeLabelsExistAt labels
// it, and every vertex of the cluster reaches all of it.
var ClusterTreeLabels = clusterTreeLabelsThm{family.Add(registry.ProofEntry{
	Name: "ClusterTreeLabels",
	Key:  "prop_8d279f16167572bd",
	Build: family.Theorem(Statement{
		Binders: "∀V:set(num). ∀σ:(prod(num, num) → prod(num, num)). ∀p q:(num → num). ∀M B u:num.",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"port_names(V, M, p)",
			"port_clusters(V, σ, q)",
			"u ∈ V",
			"M < B ∧ 4 ≤ B",
		},
		Conclusion: "∃z:(num → num). ∀v:num. " +
			"    v ∈ «C» ⇒ " +
			"    z(v) < B ^ 5 ∧ " +
			"    rem(z(v), B) = card(«C») ∧ " +
			"    port_tree_test(B, " +
			"        p(v), " +
			"        z(v), " +
			"        λi:num. snd(«cluster map»((v, i))), " +
			"        λi:num. p(fst(«cluster map»((v, i)))), " +
			"        λi:num. z(fst(«cluster map»((v, i)))))",
	}, func(
		a *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
		p, q *Arrow[Nat, Nat],
		M, B, u *Expr[Nat],
		portMap, named, clustered, inV, wide Fact,
	) {
		cluster := a.TermAs[Set[Nat]]("«C»")
		clusterMap := a.TermAs[Fun[Prod[Nat, Nat], Prod[Nat, Nat]]]("«cluster map»")
		names := a.Conjuncts(
			a.Unfolded(named, port_tree_label.PortNamesDef),
			"the names are distinct on V",
			"they are below M")
		frame := a.Conjuncts(
			GroupPremises(portMap, names[0], clustered, inV, ClusterPortMap.At(V, σ, p, q, u)),
			"the cluster map is a port map on the cluster",
			"its names are distinct",
			"it is connected")
		namesInside := a.Have(
			"the names stay distinct and below M on the cluster",
			"port_names(«C», M, p)",
			Unfold(port_tree_label.PortNamesDef),
			SplitConj(
				Case(
					"distinct on the cluster",
					By(frame[1])),
				Case(
					"below M on a part of V",
					BySets(names[1]))))
		z, labels := a.ObtainAs[Fun[Nat, Nat]](
			"tree labels of the cluster map in base B",
			"∃z:(num → num). "+
				"    port_checks(«C», «cluster map», p, B ^ 5, port_tree_test(B), z) ∧ "+
				"    (∀v:num. "+
				"        v ∈ «C» ⇒ "+
				"        rem(z(v), B) = "+
				"        card({x:num | x ∈ «C» ∧ graph_reachable(«C», port_simple(«cluster map»), v, x)}))",
			By(frame[0], namesInside, wide, port_tree_label.TreeLabelsExistAt.At(M, B, cluster, clusterMap, p)))
		a.Take(z)
		parts := a.Conjuncts(
			labels,
			"the labels pass the checks",
			"their size field counts what a vertex reaches")
		checks := a.Have(
			"the checks give each label below B^5 and passing the tree test",
			Statement{
				Binders:    "∀v:num.",
				Hypotheses: []string{"v ∈ «C»"},
				Conclusion: "z(v) < B ^ 5 ∧ " +
					"port_tree_test(B, " +
					"    p(v), " +
					"    z(v), " +
					"    λi:num. snd(«cluster map»((v, i))), " +
					"    λi:num. p(fst(«cluster map»((v, i)))), " +
					"    λi:num. z(fst(«cluster map»((v, i)))))",
			},
			By(
				parts[0],
				port_tree_label.PortTreeChecks.At(cluster, clusterMap, p, a.TermAs[Nat]("B ^ 5"), B, z)))
		v := a.FixAs[Nat]("v")
		inside := a.Assume()
		whole := a.Have(
			"v reaches the whole cluster",
			"{x:num | x ∈ «C» ∧ graph_reachable(«C», port_simple(«cluster map»), v, x)} = «C»",
			BySets(inside, frame[2], simple_graph.ConnectedDef))
		a.Show(
			"the label of v",
			By(inside, whole, parts[1].At(v), checks.At(v)))
	}),
})}
