package quantile_separator

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/certified_separator/certified_separator"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/certified_separator/port_tree_label"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/port_map"
	"github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_div_mod"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_product"
	"github.com/euc-ai/xugo/library/registry"
)

// ClusterDarts — the cluster of u, its leaving darts made fixed, keeps a dart
// of σ that stays in the cluster and fixes one that leaves it: the dart behind
// stays exactly when the key behind it is the cluster's.
var ClusterDarts = clusterDartsThm{family.Add(registry.ProofEntry{
	Name: "ClusterDarts",
	Key:  "prop_c53bbee3867b906",
	Build: family.Theorem(Statement{
		Binders: "∀V:set(num). ∀σ:(prod(num, num) → prod(num, num)). ∀q:(num → num). ∀u x i:num.",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"x ∈ «C»",
			"i < 4",
		},
		Conclusion: "port_internal(«C», σ, (x, i)) = COND(q(fst(σ((x, i)))) = q(u), σ((x, i)), (x, i))",
	}, func(
		a *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
		q *Arrow[Nat, Nat],
		u, x, i *Expr[Nat],
		portMap, inC, port Fact,
	) {
		a.Show(
			"the vertex behind lies in V, so it lies in the cluster exactly when its key is the cluster's",
			Simp(
				Fwd(port_map.PortInternalDef),
				Fwd(port_map.PortDartsDef),
				Fwd(set_product.InCrossProjections)),
			By(port, portMap, inC, pairs.Fst, pairs.Snd, port_map.PortMapDart.At(V, σ, x, i)))
	}),
})}

// ClusterTreeTest — at a vertex x of the cluster of u, the tree conjunct of
// the round test, which reads a port leaving the cluster as closed, is the tree
// test on the cluster's own port map with the records' tree labels on the
// cluster: a dart into the cluster is σ's and its far end lies in the cluster,
// and one that leaves is fixed (ClusterDarts), so the two readings agree behind
// every port whose name differs (TreeTestPorts).
var ClusterTreeTest = clusterTreeTestThm{family.Add(registry.ProofEntry{
	Name: "ClusterTreeTest",
	Key:  "prop_466e11bee1ad62e8",
	Build: family.Theorem(Statement{
		Binders: "∀V:set(num). ∀σ:(prod(num, num) → prod(num, num)). ∀p q y:(num → num). ∀w u x:num.",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"x ∈ «C»",
		},
		Conclusion: "port_tree_test(2 ^ w, " +
			"    p(x), " +
			"    rem(y(x), 2 ^ (5 * w)), " +
			"    λi:num. COND(i < 4, snd(σ((x, i))), 0), " +
			"    λi:num. COND(«port labels»(q, x, i) = q(x), «port labels»(p, x, i), p(x)), " +
			"    λi:num. rem(«port labels»(y, x, i), 2 ^ (5 * w))) ⇔ " +
			"port_tree_test(2 ^ w, " +
			"    p(x), " +
			"    rem(y(x), 2 ^ (5 * w)), " +
			"    λi:num. snd(port_internal(«C», σ, (x, i))), " +
			"    λi:num. p(fst(port_internal(«C», σ, (x, i)))), " +
			"    λi:num. " +
			"        COND(fst(port_internal(«C», σ, (x, i))) ∈ «C», " +
			"            rem(y(fst(port_internal(«C», σ, (x, i)))), 2 ^ (5 * w)), " +
			"            0))",
	}, func(
		a *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
		p, q, y *Arrow[Nat, Nat],
		w, u, x *Expr[Nat],
		portMap, inC Fact,
	) {
		agree := a.Have(
			"the round test and the cluster's own ports agree wherever the name behind differs",
			Statement{
				Binders:    "∀i:num.",
				Hypotheses: []string{"i < 4"},
				Conclusion: "(COND(«port labels»(q, x, i) = q(x), «port labels»(p, x, i), p(x)) = p(x) ⇔ " +
					"    p(fst(port_internal(«C», σ, (x, i)))) = p(x)) ∧ " +
					"(COND(«port labels»(q, x, i) = q(x), «port labels»(p, x, i), p(x)) ≠ p(x) ⇒ " +
					"    COND(i < 4, snd(σ((x, i))), 0) = snd(port_internal(«C», σ, (x, i))) ∧ " +
					"    rem(«port labels»(y, x, i), 2 ^ (5 * w)) = " +
					"    COND(fst(port_internal(«C», σ, (x, i))) ∈ «C», " +
					"        rem(y(fst(port_internal(«C», σ, (x, i)))), 2 ^ (5 * w)), " +
					"        0))",
			},
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				port := b.Assume()
				b.Show(
					"a dart into the cluster is kept, its far end in the cluster, and one that leaves is fixed",
					By(
						port,
						portMap,
						inC,
						ClusterDarts.At(V, σ, q, u, x, i),
						pairs.Fst,
						pairs.Snd,
						port_map.PortMapDart.At(V, σ, x, i)))
			}))
		a.Iff()
		a.Forward(
			"the tree test reads only the ports where the two readings agree",
			func(b *Argument, round Fact) {
				b.Show(
					"read on the cluster's own ports",
					By(agree, round, port_tree_label.TreeTestPorts))
			})
		a.Backward(
			"and so it reads the round's ports the same",
			func(b *Argument, cluster Fact) {
				back := b.Have(
					"the agreement read from the cluster's side",
					Statement{
						Binders:    "∀i:num.",
						Hypotheses: []string{"i < 4"},
						Conclusion: "(p(fst(port_internal(«C», σ, (x, i)))) = p(x) ⇔ " +
							"    COND(«port labels»(q, x, i) = q(x), «port labels»(p, x, i), p(x)) = p(x)) ∧ " +
							"(p(fst(port_internal(«C», σ, (x, i)))) ≠ p(x) ⇒ " +
							"    snd(port_internal(«C», σ, (x, i))) = COND(i < 4, snd(σ((x, i))), 0) ∧ " +
							"    COND(fst(port_internal(«C», σ, (x, i))) ∈ «C», " +
							"        rem(y(fst(port_internal(«C», σ, (x, i)))), 2 ^ (5 * w)), " +
							"        0) = " +
							"    rem(«port labels»(y, x, i), 2 ^ (5 * w)))",
					},
					Derive(func(c *Argument) {
						i := c.FixAs[Nat]("i")
						port := c.Assume()
						c.Show(
							"the same agreement",
							By(port, agree.At(i)))
					}))
				b.Show(
					"read on the round's ports",
					By(back, cluster, port_tree_label.TreeTestPorts))
			})
	}),
})}

// ClusterTreeChecks — records that pass the round test on a cluster carry, in
// their lowest five fields, labels that pass the tree checks of the cluster read
// as a port map of its own, its leaving darts made fixed. The round test reads a
// port that leaves the cluster as closed, and the tree test does not read the
// reverse port or the label behind a closed port (TreeTestPorts).
var ClusterTreeChecks = clusterTreeChecksThm{family.Add(registry.ProofEntry{
	Name: "ClusterTreeChecks",
	Key:  "prop_b3304175c7e2c1fa",
	Build: family.Theorem(Statement{
		Binders: "∀V:set(num). ∀σ:(prod(num, num) → prod(num, num)). ∀p q y:(num → num). ∀Q w u:num.",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"∀v:num. v ∈ «C» ⇒ «round check»(q, y, v)",
		},
		Conclusion: "port_checks(«C», " +
			"    port_internal(«C», σ), " +
			"    p, " +
			"    2 ^ (5 * w), " +
			"    port_tree_test(2 ^ w), " +
			"    λv:num. COND(v ∈ «C», rem(y(v), 2 ^ (5 * w)), 0))",
	}, func(
		a *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
		p, q, y *Arrow[Nat, Nat],
		Q, w, u *Expr[Nat],
		portMap, passes Fact,
	) {
		tested := a.Have(
			"every vertex of the cluster passes the tree test on the cluster's own ports",
			Statement{
				Binders:    "∀v:num.",
				Hypotheses: []string{"v ∈ «C»"},
				Conclusion: "port_tree_test(2 ^ w, " +
					"    p(v), " +
					"    rem(y(v), 2 ^ (5 * w)), " +
					"    λi:num. snd(port_internal(«C», σ, (v, i))), " +
					"    λi:num. p(fst(port_internal(«C», σ, (v, i)))), " +
					"    λi:num. " +
					"        COND(fst(port_internal(«C», σ, (v, i))) ∈ «C», " +
					"            rem(y(fst(port_internal(«C», σ, (v, i)))), 2 ^ (5 * w)), " +
					"            0))",
			},
			Derive(func(b *Argument) {
				v := b.FixAs[Nat]("v")
				inC := b.Assume()
				round := b.Have(
					"v passes the tree conjunct of its round test, its leaving ports read as closed",
					"port_tree_test(2 ^ w, "+
						"    p(v), "+
						"    rem(y(v), 2 ^ (5 * w)), "+
						"    λi:num. COND(i < 4, snd(σ((v, i))), 0), "+
						"    λi:num. COND(«port labels»(q, v, i) = q(v), «port labels»(p, v, i), p(v)), "+
						"    λi:num. rem(«port labels»(y, v, i), 2 ^ (5 * w)))",
					By(b.Unfolded(GroupPremises(inC, passes.At(v)), PortRoundTestDef)))
				b.Show(
					"which is the tree test on the cluster's own ports",
					By(round, portMap, inC, At(ClusterTreeTest, V, σ, p, q, y, w, u, v)))
			}))
		a.Show(
			"the labels vanish off the cluster, lie below 2^(5w) as residues do, and pass the tree test on it",
			Simp(Fwd(port_tree_label.PortTreeChecks)),
			By(tested, At(nat_div_mod.ModPowTwoLess, a.TermAs[Nat]("5 * w"))))
	}),
})}

// ClusterPortMap — the cluster of u with its leaving darts made fixed is a
// connected port map with distinct names: port_internal restricts a port map to
// a part of its vertices (port_map.PortInternalMap), the cluster is connected
// (PortClusterConnected) and stays so on its own darts
// (port_map.PortInternalConnected), and distinct names stay distinct on a part.
var ClusterPortMap = clusterPortMapThm{family.Add(registry.ProofEntry{
	Name: "ClusterPortMap",
	Key:  "prop_38f9c3e1d549019b",
	Build: family.Theorem(Statement{
		Binders: "∀V:set(num). ∀σ:(prod(num, num) → prod(num, num)). ∀p q:(num → num). ∀u:num.",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"injective_on(V, p)",
			"port_clusters(V, σ, q)",
			"u ∈ V",
		},
		Conclusion: "port_map_on(«C», port_internal(«C», σ)) ∧ " +
			"injective_on(«C», p) ∧ " +
			"graph_connected(«C», port_simple(port_internal(«C», σ)))",
	}, func(
		a *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
		p, q *Arrow[Nat, Nat],
		u *Expr[Nat],
		portMap, distinct, clustered, inV Fact,
	) {
		cluster := a.TermAs[Set[Nat]]("«C»")
		inside := a.Have(
			"the cluster is a part of V",
			"«C» ⊆ V",
			BySets())
		a.Show(
			"restrict the map, the names and the connectedness to the cluster",
			By(
				portMap,
				distinct,
				inside,
				clustered,
				inV,
				port_map.PortInternalMap.At(V, cluster, σ),
				functions.InjectiveOnSubset.At(p, cluster, V),
				certified_separator.PortClusterConnected.At(V, σ, q, u),
				port_map.PortInternalConnected.At(V, cluster, σ)))
	}),
})}

// ClusterSize — records that pass the round test on a cluster hold the number of
// its vertices in field 0: their tree labels pass the tree checks of the cluster
// read as a port map of its own (ClusterTreeChecks), which is connected with
// distinct names (ClusterPortMap), so their lowest digit is its size
// (TreeSizeField), and that digit is field 0 (TreeLabelEntries).
var ClusterSize = clusterSizeThm{family.Add(registry.ProofEntry{
	Name: "ClusterSize",
	Key:  "prop_8cf0546f021efda",
	Build: family.Theorem(Statement{
		Binders: "∀V:set(num). ∀σ:(prod(num, num) → prod(num, num)). ∀p q y:(num → num). ∀Q w u x:num.",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"injective_on(V, p)",
			"port_clusters(V, σ, q)",
			"u ∈ V",
			"∀v:num. v ∈ «C» ⇒ «round check»(q, y, v)",
			"x ∈ «C»",
		},
		Conclusion: "«entry»(y(x), 0) = card(«C»)",
	}, func(
		a *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
		p, q, y *Arrow[Nat, Nat],
		Q, w, u, x *Expr[Nat],
		portMap, distinct, clustered, inV, passes, inC Fact,
	) {
		frame := a.Conjuncts(
			GroupPremises(portMap, distinct, clustered, inV, ClusterPortMap.At(V, σ, p, q, u)),
			"the cluster with its leaving darts fixed is a port map",
			"its names are distinct",
			"it is connected")
		read := a.Conjuncts(
			a.Simplified(
				GroupPremises(portMap, passes, ClusterTreeChecks.At(V, σ, p, q, y, Q, w, u)),
				Fwd(port_tree_label.PortTreeChecks)),
			"the labels vanish off the cluster",
			"on the cluster they lie below 2^(5w)",
			"on the cluster they pass the tree test")
		tested := read[2]
		positive := a.Have(
			"2^w is positive",
			"0 < 2 ^ w",
			ByArith(nat_arith.PowTwoNonzero.At(w)))
		sizes := a.Have(
			"the lowest digit of the label at x is the size of the cluster",
			"rem(«cluster labels»(y, x), 2 ^ w) = card(«C»)",
			By(
				frame[0],
				frame[1],
				frame[2],
				positive,
				tested,
				inC,
				TreeSizeField.At(
					a.TermAs[Set[Nat]]("«C»"),
					a.TermAs[Fun[Prod[Nat, Nat], Prod[Nat, Nat]]]("«cluster map»"),
					p,
					a.TermAs[Fun[Nat, Nat]]("«cluster labels»(y)"),
					a.TermAs[Nat]("2 ^ w"),
					x)))
		a.Show(
			"that digit is field 0 of the record",
			By(sizes, inC, TreeLabelEntries.At(w, y.Apply(x))))
	}),
})}

// ClusterSumsRead — a sum the round test checks along the tree of a cluster is
// a sum along the tree of the cluster read as a port map of its own: at a port
// into the cluster the child test reads the same depth and parent port in the
// label behind (TreeLabelEntries), and a port leaving the cluster is fixed and
// leads to no child in either reading (ClusterDarts).
var ClusterSumsRead = clusterSumsReadThm{family.Add(registry.ProofEntry{
	Name: "ClusterSumsRead",
	Key:  "prop_6098536bc3b90ec9",
	Build: family.Theorem(Statement{
		Binders: "∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀p q y c:(num → num). " +
			"∀w u j x:num.",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"∀v:num. " +
				"    v ∈ «C» ⇒ " +
				"    «entry»(y(v), j) = " +
				"    c(v) + " +
				"    sum({i:num | i < 4}, " +
				"        λi:num. COND(«round child»(y, v, i), «entry»(«port labels»(y, v, i), j), 0))",
			"x ∈ «C»",
		},
		Conclusion: "«entry»(y(x), j) = " +
			"c(x) + " +
			"sum({i:num | i < 4}, " +
			"    λi:num. COND(«cluster child»(x, i), «entry»(y(fst(«cluster map»((x, i)))), j), 0))",
		Abbrev: Abbrev{
			{Name: "cluster child", Text: "λv i:num. " +
				"    p(fst(«cluster map»((v, i)))) ≠ p(v) ∧ " +
				"    rem(div(div(«cluster labels»(y, fst(«cluster map»((v, i)))), 2 ^ w), 2 ^ w), 2 ^ w) = " +
				"    rem(div(div(«cluster labels»(y, v), 2 ^ w), 2 ^ w), 2 ^ w) + 1 ∧ " +
				"    rem(div(div(div(«cluster labels»(y, fst(«cluster map»((v, i)))), 2 ^ w), 2 ^ w), 2 ^ w), " +
				"        2 ^ w) = " +
				"    snd(«cluster map»((v, i)))"},
		},
	}, func(
		a *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
		p, q, y, c *Arrow[Nat, Nat],
		w, u, j, x *Expr[Nat],
		portMap, sums, inC Fact,
	) {
		home := a.Have(
			"x lies in V and has the cluster's key",
			"x ∈ V ∧ q(x) = q(u)",
			BySets(inC))
		pointwise := a.Have(
			"port by port, the round test's child term is the cluster's",
			Statement{
				Binders:    "∀i:num.",
				Hypotheses: []string{"i < 4"},
				Conclusion: "COND(«round child»(y, x, i), «entry»(«port labels»(y, x, i), j), 0) = " +
					"COND(«cluster child»(x, i), «entry»(y(fst(«cluster map»((x, i)))), j), 0)",
			},
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				port := b.Assume()
				dart := b.Have(
					"the cluster's map at the port",
					"port_internal(«C», σ, (x, i)) = COND(q(fst(σ((x, i)))) = q(u), σ((x, i)), (x, i))",
					By(portMap, inC, port, ClusterDarts.At(V, σ, q, u, x, i)))
				b.Cases(b.TermAs[Bool]("q(fst(σ((x, i)))) = q(u)"))
				b.When(
					"the port stays in the cluster: both read the label behind it",
					func(c *Argument, stays Fact) {
						kept := c.Have(
							"the cluster keeps the dart, and its far end lies in the cluster",
							"port_internal(«C», σ, (x, i)) = σ((x, i)) ∧ fst(σ((x, i))) ∈ «C»",
							By(dart, stays, home, portMap, port, port_map.PortMapDart.At(V, σ, x, i)))
						c.Show(
							"the two child tests read the same fields",
							By(
								kept,
								inC,
								port,
								TreeLabelEntries.At(w, y.Apply(x)),
								TreeLabelEntries.At(w, c.TermAs[Nat]("y(fst(σ((x, i))))"))))
					})
				b.Otherwise(
					"the port leaves the cluster: neither reading has a child there",
					func(c *Argument, leaves Fact) {
						fixed := c.Have(
							"the cluster fixes the dart",
							"port_internal(«C», σ, (x, i)) = (x, i)",
							By(dart, leaves))
						c.Show(
							"no child on either side",
							By(fixed, leaves, inC, port, pairs.Fst))
					})
			}))
		same := a.Have(
			"so the sums over the four ports agree",
			"sum({i:num | i < 4}, "+
				"    λi:num. COND(«round child»(y, x, i), «entry»(«port labels»(y, x, i), j), 0)) = "+
				"sum({i:num | i < 4}, "+
				"    λi:num. COND(«cluster child»(x, i), «entry»(y(fst(«cluster map»((x, i)))), j), 0))",
			By(pointwise, nat_sum.Congruence))
		a.Show(
			"and field j adds the same children's fields",
			By(GroupPremises(inC, sums.At(x)), same))
	}),
})}

// ClusterFieldSums — a field j that the round test sums along the tree of a
// cluster with weights c, and a field l that it keeps across the cluster's edges
// and equal to field j at the root, holds the sum of the weights over the
// cluster at every vertex: the sums are sums along the cluster's own tree
// (ClusterSumsRead), so TreeSumsAtRoot applies on the cluster read as a port map
// of its own (ClusterPortMap).
var ClusterFieldSums = clusterFieldSumsThm{family.Add(registry.ProofEntry{
	Name: "ClusterFieldSums",
	Key:  "prop_8066102bb703eac6",
	Build: family.Theorem(Statement{
		Binders: "∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀p q y c:(num → num). " +
			"∀Q w u j l x:num.",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"injective_on(V, p)",
			"port_clusters(V, σ, q)",
			"u ∈ V",
			"∀v:num. v ∈ «C» ⇒ «round check»(q, y, v)",
			"∀v:num. " +
				"    v ∈ «C» ⇒ " +
				"    «entry»(y(v), j) = " +
				"    c(v) + " +
				"    sum({i:num | i < 4}, " +
				"        λi:num. COND(«round child»(y, v, i), «entry»(«port labels»(y, v, i), j), 0))",
			"∀v:num. v ∈ «C» ∧ «entry»(y(v), 2) = 0 ⇒ «entry»(y(v), l) = «entry»(y(v), j)",
			"∀v i:num. " +
				"    v ∈ «C» ∧ i < 4 ∧ «round edge»(v, i) ⇒ «entry»(«port labels»(y, v, i), l) = «entry»(y(v), l)",
			"x ∈ «C»",
		},
		Conclusion: "«entry»(y(x), l) = sum(«C», c)",
		Abbrev: Abbrev{
			{Name: "cluster child", Text: "λv i:num. " +
				"    p(fst(«cluster map»((v, i)))) ≠ p(v) ∧ " +
				"    rem(div(div(«cluster labels»(y, fst(«cluster map»((v, i)))), 2 ^ w), 2 ^ w), 2 ^ w) = " +
				"    rem(div(div(«cluster labels»(y, v), 2 ^ w), 2 ^ w), 2 ^ w) + 1 ∧ " +
				"    rem(div(div(div(«cluster labels»(y, fst(«cluster map»((v, i)))), 2 ^ w), 2 ^ w), 2 ^ w), " +
				"        2 ^ w) = " +
				"    snd(«cluster map»((v, i)))"},
		},
	}, func(
		a *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
		p, q, y, c *Arrow[Nat, Nat],
		Q, w, u, j, l, x *Expr[Nat],
		portMap, distinct, clustered, inV, passes, sums, atRoot, across, inC Fact,
	) {
		frame := a.Conjuncts(
			GroupPremises(portMap, distinct, clustered, inV, ClusterPortMap.At(V, σ, p, q, u)),
			"the cluster with its leaving darts fixed is a port map",
			"its names are distinct",
			"it is connected")
		read := a.Conjuncts(
			a.Simplified(
				GroupPremises(portMap, passes, ClusterTreeChecks.At(V, σ, p, q, y, Q, w, u)),
				Fwd(port_tree_label.PortTreeChecks)),
			"the labels vanish off the cluster",
			"on the cluster they lie below 2^(5w)",
			"on the cluster they pass the tree test")
		tested := read[2]
		positive := a.Have(
			"2^w is positive",
			"0 < 2 ^ w",
			ByArith(nat_arith.PowTwoNonzero.At(w)))
		rooted := a.Have(
			"at a vertex of depth 0 in the cluster's tree field l is field j",
			Statement{
				Binders: "∀v:num.",
				Hypotheses: []string{
					"v ∈ «C»",
					"rem(div(div(«cluster labels»(y, v), 2 ^ w), 2 ^ w), 2 ^ w) = 0",
				},
				Conclusion: "«entry»(y(v), l) = «entry»(y(v), j)",
			},
			Derive(func(b *Argument) {
				v := b.FixAs[Nat]("v")
				deep := b.Assume()
				b.Show(
					"the depth of the label is field 2",
					By(deep, atRoot.At(v), TreeLabelEntries.At(w, y.Apply(v))))
			}))
		kept := a.Have(
			"field l is the same across an edge of the cluster's own map",
			Statement{
				Binders: "∀v i:num.",
				Hypotheses: []string{
					"v ∈ «C»",
					"i < 4",
					"p(fst(«cluster map»((v, i)))) ≠ p(v)",
				},
				Conclusion: "«entry»(y(fst(«cluster map»((v, i)))), l) = «entry»(y(v), l)",
			},
			Derive(func(b *Argument) {
				v := b.FixAs[Nat]("v")
				i := b.FixAs[Nat]("i")
				given := b.Conjuncts(
					b.Assume(),
					"v lies in the cluster",
					"i is a port",
					"the name behind it differs")
				dart := b.Have(
					"the cluster's map at the port",
					"port_internal(«C», σ, (v, i)) = COND(q(fst(σ((v, i)))) = q(u), σ((v, i)), (v, i))",
					By(portMap, given[0], given[1], ClusterDarts.At(V, σ, q, u, v, i)))
				stays := b.Have(
					"a fixed port would name v itself, so the port stays in the cluster and keeps its dart",
					"q(fst(σ((v, i)))) = q(u) ∧ port_internal(«C», σ, (v, i)) = σ((v, i))",
					By(dart, given[2], pairs.Fst))
				edge := b.Have(
					"so it is an edge the round test reads",
					"«round edge»(v, i)",
					By(stays, given[0], given[1], given[2]))
				b.Show(
					"field l is kept along it",
					By(stays, edge, given[0], given[1], across.At(v, i)))
			}))
		along := a.Have(
			"field j sums along the cluster's own tree",
			Statement{
				Binders:    "∀v:num.",
				Hypotheses: []string{"v ∈ «C»"},
				Conclusion: "«entry»(y(v), j) = " +
					"c(v) + " +
					"sum({i:num | i < 4}, " +
					"    λi:num. COND(«cluster child»(v, i), «entry»(y(fst(«cluster map»((v, i)))), j), 0))",
			},
			By(portMap, sums, At(ClusterSumsRead, V, σ, p, q, y, c, w, u, j)))
		a.Show(
			"field l at x holds the sum of the weights over the cluster",
			By(GroupPremises(
				frame[0],
				frame[1],
				frame[2],
				positive,
				tested,
				along,
				rooted,
				kept,
				inC,
				TreeSumsAtRoot.At(
					a.TermAs[Set[Nat]]("«C»"),
					a.TermAs[Fun[Prod[Nat, Nat], Prod[Nat, Nat]]]("«cluster map»"),
					p,
					a.TermAs[Fun[Nat, Nat]]("«cluster labels»(y)"),
					c,
					a.TermAs[Fun[Nat, Nat]]("λv:num. «entry»(y(v), j)"),
					a.TermAs[Fun[Nat, Nat]]("λv:num. «entry»(y(v), l)"),
					a.TermAs[Nat]("2 ^ w"),
					x))))
	}),
})}

// ClusterConstant — a value that does not change across an edge inside a
// cluster takes one value on the whole cluster: the cluster is connected
// (PortClusterConnected), its names are distinct, and a port between two of its
// vertices joins two vertices of one key (PortValueConstant).
var ClusterConstant = clusterConstantThm{family.Add(registry.ProofEntry{
	Name: "ClusterConstant",
	Key:  "prop_2f5a363e76280f6a",
	Build: family.Theorem(Statement{
		Binders: "∀V:set(num). ∀σ:(prod(num, num) → prod(num, num)). ∀p q L:(num → num). ∀u x:num.",
		Hypotheses: []string{
			"injective_on(V, p)",
			"port_clusters(V, σ, q)",
			"u ∈ V",
			"∀v i:num. v ∈ «C» ∧ i < 4 ∧ q(«far»(v, i)) = q(v) ∧ p(«far»(v, i)) ≠ p(v) ⇒ L(«far»(v, i)) = L(v)",
			"x ∈ «C»",
		},
		Conclusion: "L(x) = L(u)",
	}, func(
		a *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
		p, q, L *Arrow[Nat, Nat],
		u, x *Expr[Nat],
		distinct, clustered, inV, across, inC Fact,
	) {
		cluster := a.TermAs[Set[Nat]]("«C»")
		inside := a.Have(
			"the cluster is a part of V",
			"«C» ⊆ V",
			BySets())
		kept := a.Have(
			"L does not change across a port between two vertices of the cluster",
			"∀v i:num. v ∈ «C» ∧ i < 4 ∧ «far»(v, i) ∈ «C» ∧ p(«far»(v, i)) ≠ p(v) ⇒ L(«far»(v, i)) = L(v)",
			Derive(func(b *Argument) {
				v := b.FixAs[Nat]("v")
				i := b.FixAs[Nat]("i")
				port := b.Assume()
				b.Show(
					"both ends have the cluster's key",
					By(port, across.At(v, i)))
			}))
		home := a.Have(
			"u lies in its own cluster",
			"u ∈ «C»",
			BySets(inV))
		a.Show(
			"the cluster is connected and its names distinct, so the value at u is the value everywhere",
			By(
				kept,
				home,
				inC,
				inside,
				distinct,
				clustered,
				inV,
				functions.InjectiveOnSubset.At(p, cluster, V),
				certified_separator.PortClusterConnected.At(V, σ, q, u),
				At(PortValueConstant, cluster, σ, p, L, u, x)))
	}),
})}
