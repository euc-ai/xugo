package quantile_separator

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_sum"
	"github.com/euc-ai/xugo/library/registry"
)

// ClusterDartCount — a field l of records that pass the round test on a
// cluster, kept across the cluster's edges and equal at the root to a field j
// that the round test sums along the tree with weights c, counts the darts
// leaving the cluster towards the keys R when each weight c(v) counts the ports
// of v whose far key is in R: field l is the sum of the weights over the cluster
// (ClusterFieldSums), which DartsByVertex counts dart by dart.
var ClusterDartCount = clusterDartCountThm{family.Add(registry.ProofEntry{
	Name: "ClusterDartCount",
	Key:  "prop_ad31da92436acce0",
	Build: family.Theorem(Statement{
		Binders: "∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀p q y c:(num → num). " +
			"∀R:(num → bool). " +
			"∀Q w u j l x:num.",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"injective_on(V, p)",
			"port_clusters(V, σ, q)",
			"u ∈ V",
			"∀v:num. v ∈ «C» ⇒ «round check»(q, y, v)",
			"∀v:num. v ∈ «C» ⇒ c(v) = sum({i:num | i < 4}, λi:num. COND(R(q(«far»(v, i))), 1, 0))",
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
		Conclusion: "«entry»(y(x), l) = " +
			"card({d:prod(num, num) | d ∈ port_darts(V) ∧ q(fst(d)) = q(u) ∧ R(q(fst(σ(d))))})",
	}, func(
		a *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
		p, q, y, c *Arrow[Nat, Nat],
		R *Arrow[Nat, Bool],
		Q, w, u, j, l, x *Expr[Nat],
		portMap, distinct, clustered, inV, passes, weights, sums, atRoot, across, inC Fact,
	) {
		field := a.Have(
			"field l is the sum of the weights over the cluster",
			"«entry»(y(x), l) = sum(«C», c)",
			By(
				portMap,
				distinct,
				clustered,
				inV,
				passes,
				sums,
				atRoot,
				across,
				inC,
				ClusterFieldSums.At(V, σ, p, q, y, c, Q, w, u, j, l, x)))
		ports := a.Have(
			"the weights count the ports towards R",
			"sum(«C», c) = sum(«C», λv:num. sum({i:num | i < 4}, λi:num. COND(R(q(«far»(v, i))), 1, 0)))",
			By(weights, nat_sum.Congruence))
		a.Show(
			"which count the darts towards R vertex by vertex",
			By(field, ports, portMap, DartsByVertex.At(V, σ, q, R, q.Apply(u))))
	}),
})}

// ClusterLeavingCounts — records that pass the round test on a cluster hold the
// true counts of the darts leaving it: field 6 is the number of leaving darts,
// and in each slot s, whose key k_s is the same across the cluster
// (ClusterConstant), fields 11 + 7s and 13 + 7s count the leaving darts that end
// below k_s and at k_s. Each is a field the round test sums along the cluster's
// tree with the leaving ports of each vertex as weights, kept across the cluster
// and read at the root (ClusterDartCount).
var ClusterLeavingCounts = clusterLeavingCountsThm{family.Add(registry.ProofEntry{
	Name: "ClusterLeavingCounts",
	Key:  "prop_39a68072b0701808",
	Build: family.Theorem(Statement{
		Binders: "∀V:set(num). ∀σ:(prod(num, num) → prod(num, num)). ∀p q y:(num → num). ∀Q w u:num.",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"injective_on(V, p)",
			"port_clusters(V, σ, q)",
			"u ∈ V",
			"∀v:num. v ∈ «C» ⇒ «round check»(q, y, v)",
		},
		Conclusion: "(∀v:num. v ∈ «C» ⇒ «entry»(y(v), 6) = card(«leaving»(q(u)))) ∧ " +
			"(∀s:num. " +
			"    s < 1024 ⇒ " +
			"    (∀v:num. " +
			"        v ∈ «C» ⇒ " +
			"        «entry»(y(v), 9 + 7 * s) = «slot key»(s) ∧ " +
			"        «entry»(y(v), 11 + 7 * s) = card(«ending below»(q(u), «slot key»(s))) ∧ " +
			"        «entry»(y(v), 13 + 7 * s) = card(«ending at»(q(u), «slot key»(s)))))",
	}, func(
		a *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
		p, q, y *Arrow[Nat, Nat],
		Q, w, u *Expr[Nat],
		portMap, distinct, clustered, inV, passes Fact,
	) {
		sums := a.Have(
			"field 5 adds the leaving ports along the cluster's tree",
			Statement{
				Binders:    "∀v:num.",
				Hypotheses: []string{"v ∈ «C»"},
				Conclusion: "«entry»(y(v), 5) = " +
					"sum({i:num | i < 4}, λi:num. COND(«port labels»(q, v, i) ≠ q(v), 1, 0)) + " +
					"sum({i:num | i < 4}, λi:num. COND(«round child»(y, v, i), «entry»(«port labels»(y, v, i), 5), 0))",
			},
			Derive(func(b *Argument) {
				v := b.FixAs[Nat]("v")
				inC := b.Assume()
				b.Show(
					"the round test at v",
					By(b.Unfolded(GroupPremises(inC, passes.At(v)), PortRoundTestDef)))
			}))
		root := a.Have(
			"at the root field 6 is field 5",
			"∀v:num. v ∈ «C» ∧ «entry»(y(v), 2) = 0 ⇒ «entry»(y(v), 6) = «entry»(y(v), 5)",
			Derive(func(b *Argument) {
				v := b.FixAs[Nat]("v")
				given := b.Conjuncts(
					b.Assume(),
					"v lies in the cluster",
					"v has depth 0")
				b.Show(
					"the round test at v",
					By(given[1], roundParts(b, passes, v, given[0])[3]))
			}))
		kept := a.Have(
			"field 6 is kept across the cluster's edges",
			Statement{
				Binders: "∀v i:num.",
				Hypotheses: []string{
					"v ∈ «C»",
					"i < 4",
					"«round edge»(v, i)",
				},
				Conclusion: "«entry»(«port labels»(y, v, i), 6) = «entry»(y(v), 6)",
			},
			Derive(func(b *Argument) {
				v := b.FixAs[Nat]("v")
				b.FixAs[Nat]("i")
				given := b.Conjuncts(
					b.Assume(),
					"v lies in the cluster",
					"i is a port",
					"the key behind is the cluster's",
					"and the name another")
				b.Show(
					"the round test at v",
					By(given[1], given[2], given[3], roundParts(b, passes, v, given[0])[2]))
			}))
		weights := a.Have(
			"on the cluster a leaving port is one whose far key is not the cluster's",
			Statement{
				Binders:    "∀v:num.",
				Hypotheses: []string{"v ∈ «C»"},
				Conclusion: "sum({i:num | i < 4}, λi:num. COND(«port labels»(q, v, i) ≠ q(v), 1, 0)) = " +
					"sum({i:num | i < 4}, λi:num. COND(q(«far»(v, i)) ≠ q(u), 1, 0))",
			},
			Derive(func(b *Argument) {
				b.FixAs[Nat]("v")
				inC := b.Assume()
				ports := b.Have(
					"port by port",
					"∀i:num. i < 4 ⇒ COND(«port labels»(q, v, i) ≠ q(v), 1, 0) = COND(q(«far»(v, i)) ≠ q(u), 1, 0)",
					Derive(func(c *Argument) {
						c.FixAs[Nat]("i")
						port := c.Assume()
						c.Show(
							"v has the cluster's key",
							By(Normalized, port, inC))
					}))
				b.Show(
					"so the counts agree",
					By(ports, nat_sum.Congruence))
			}))
		six := a.Have(
			"field 6 counts the darts leaving the cluster",
			"∀x:num. x ∈ «C» ⇒ «entry»(y(x), 6) = card(«leaving»(q(u)))",
			By(
				portMap,
				distinct,
				clustered,
				inV,
				passes,
				weights,
				sums,
				root,
				kept,
				At(
					ClusterDartCount,
					V,
					σ,
					p,
					q,
					y,
					a.TermAs[Fun[Nat, Nat]](
						"λv:num. sum({i:num | i < 4}, λi:num. COND(«port labels»(q, v, i) ≠ q(v), 1, 0))"),
					a.TermAs[Fun[Nat, Bool]]("λk:num. k ≠ q(u)"),
					Q,
					w,
					u,
					a.TermAs[Nat]("5"),
					a.TermAs[Nat]("6"))))
		slots := a.Have(
			"each slot's key is the cluster's, and its counts are the true counts",
			"∀s:num. "+
				"    s < 1024 ⇒ "+
				"    (∀v:num. "+
				"        v ∈ «C» ⇒ "+
				"        «entry»(y(v), 9 + 7 * s) = «slot key»(s) ∧ "+
				"        «entry»(y(v), 11 + 7 * s) = card(«ending below»(q(u), «slot key»(s))) ∧ "+
				"        «entry»(y(v), 13 + 7 * s) = card(«ending at»(q(u), «slot key»(s))))",
			Derive(func(b *Argument) {
				s := b.FixAs[Nat]("s")
				slot := b.Assume()
				slotAt := func(c *Argument, v *Expr[Nat], inC Fact) []Fact {
					return slotParts(c, roundParts(c, passes, v, inC), s, slot)
				}
				keyKept := b.Have(
					"the slot key is kept across the edges inside the cluster",
					Statement{
						Binders: "∀v i:num.",
						Hypotheses: []string{
							"v ∈ «C»",
							"i < 4",
							"q(«far»(v, i)) = q(v)",
							"p(«far»(v, i)) ≠ p(v)",
						},
						Conclusion: "«entry»(y(«far»(v, i)), 9 + 7 * s) = «entry»(y(v), 9 + 7 * s)",
					},
					Derive(func(c *Argument) {
						v := c.FixAs[Nat]("v")
						c.FixAs[Nat]("i")
						given := c.Conjuncts(
							c.Assume(),
							"v lies in the cluster",
							"i is a port",
							"the vertex behind has the cluster's key",
							"and another name")
						c.Show(
							"the round test at v",
							By(given[1], given[2], given[3], slotAt(c, v, given[0])[0]))
					}))
				keys := b.Have(
					"so it is the same at every vertex of the cluster",
					"∀v:num. v ∈ «C» ⇒ «entry»(y(v), 9 + 7 * s) = «slot key»(s)",
					By(
						distinct,
						clustered,
						inV,
						keyKept,
						At(ClusterConstant, V, σ, p, q, b.TermAs[Fun[Nat, Nat]]("λv:num. «entry»(y(v), 9 + 7 * s)"), u)))
				// The darts ending below the slot key: field 10 + 7s sums them along the
				// tree, and field 11 + 7s holds the total.
				belowSums := b.Have(
					"field 10 + 7s adds the leaving ports below the slot key along the tree",
					Statement{
						Binders:    "∀v:num.",
						Hypotheses: []string{"v ∈ «C»"},
						Conclusion: "«entry»(y(v), 10 + 7 * s) = " +
							"sum({i:num | i < 4}, " +
							"    λi:num. " +
							"        COND(«port labels»(q, v, i) ≠ q(v) ∧ «port labels»(q, v, i) < «entry»(y(v), 9 + 7 * s), " +
							"            1, " +
							"            0)) + " +
							"sum({i:num | i < 4}, " +
							"    λi:num. COND(«round child»(y, v, i), «entry»(«port labels»(y, v, i), 10 + 7 * s), 0))",
					},
					Derive(func(c *Argument) {
						v := c.FixAs[Nat]("v")
						inC := c.Assume()
						c.Show(
							"the round test at v, slot s",
							By(slot, roundParts(c, passes, v, inC)[7]))
					}))
				belowRoot := b.Have(
					"at the root field 11 + 7s is field 10 + 7s",
					"∀v:num. v ∈ «C» ∧ «entry»(y(v), 2) = 0 ⇒ «entry»(y(v), 11 + 7 * s) = «entry»(y(v), 10 + 7 * s)",
					Derive(func(c *Argument) {
						v := c.FixAs[Nat]("v")
						given := c.Conjuncts(
							c.Assume(),
							"v lies in the cluster",
							"v has depth 0")
						c.Show(
							"the round test at v",
							By(given[1], slotAt(c, v, given[0])[6]))
					}))
				belowKept := b.Have(
					"field 11 + 7s is kept across the cluster's edges",
					Statement{
						Binders: "∀v i:num.",
						Hypotheses: []string{
							"v ∈ «C»",
							"i < 4",
							"«round edge»(v, i)",
						},
						Conclusion: "«entry»(«port labels»(y, v, i), 11 + 7 * s) = «entry»(y(v), 11 + 7 * s)",
					},
					Derive(func(c *Argument) {
						v := c.FixAs[Nat]("v")
						c.FixAs[Nat]("i")
						given := c.Conjuncts(
							c.Assume(),
							"v lies in the cluster",
							"i is a port",
							"the key behind is the cluster's",
							"and the name another")
						c.Show(
							"the round test at v",
							By(given[1], given[2], given[3], slotAt(c, v, given[0])[1]))
					}))
				belowWeights := b.Have(
					"on the cluster these are the ports whose far key is not the cluster's and lies below the slot key",
					Statement{
						Binders:    "∀v:num.",
						Hypotheses: []string{"v ∈ «C»"},
						Conclusion: "sum({i:num | i < 4}, " +
							"    λi:num. " +
							"        COND(«port labels»(q, v, i) ≠ q(v) ∧ «port labels»(q, v, i) < «entry»(y(v), 9 + 7 * s), " +
							"            1, " +
							"            0)) = " +
							"sum({i:num | i < 4}, λi:num. COND(q(«far»(v, i)) ≠ q(u) ∧ q(«far»(v, i)) < «slot key»(s), 1, 0))",
					},
					Derive(func(c *Argument) {
						v := c.FixAs[Nat]("v")
						inC := c.Assume()
						ports := c.Have(
							"port by port",
							Statement{
								Binders:    "∀i:num.",
								Hypotheses: []string{"i < 4"},
								Conclusion: "COND( " +
									"    «port labels»(q, v, i) ≠ q(v) ∧ «port labels»(q, v, i) < «entry»(y(v), 9 + 7 * s), 1, 0) = " +
									"COND(q(«far»(v, i)) ≠ q(u) ∧ q(«far»(v, i)) < «slot key»(s), 1, 0)",
							},
							Derive(func(d *Argument) {
								d.FixAs[Nat]("i")
								port := d.Assume()
								d.Show(
									"v has the cluster's key and its slot key",
									By(port, inC, keys.At(v)))
							}))
						c.Show(
							"so the counts agree",
							By(ports, nat_sum.Congruence))
					}))
				below := b.Have(
					"field 11 + 7s counts the darts leaving below the slot key",
					"∀x:num. x ∈ «C» ⇒ «entry»(y(x), 11 + 7 * s) = card(«ending below»(q(u), «slot key»(s)))",
					By(
						portMap,
						distinct,
						clustered,
						inV,
						passes,
						belowWeights,
						belowSums,
						belowRoot,
						belowKept,
						At(
							ClusterDartCount,
							V,
							σ,
							p,
							q,
							y,
							b.TermAs[Fun[Nat, Nat]]("λv:num. "+
								"    sum({i:num | i < 4}, "+
								"        λi:num. "+
								"            COND(«port labels»(q, v, i) ≠ q(v) ∧ "+
								"                «port labels»(q, v, i) < «entry»(y(v), 9 + 7 * s), "+
								"                1, "+
								"                0))"),
							b.TermAs[Fun[Nat, Bool]]("λk:num. k ≠ q(u) ∧ k < «slot key»(s)"),
							Q,
							w,
							u,
							b.TermAs[Nat]("10 + 7 * s"),
							b.TermAs[Nat]("11 + 7 * s"))))
				// The darts ending at the slot key: fields 12 + 7s and 13 + 7s.
				atSums := b.Have(
					"field 12 + 7s adds the leaving ports at the slot key along the tree",
					Statement{
						Binders:    "∀v:num.",
						Hypotheses: []string{"v ∈ «C»"},
						Conclusion: "«entry»(y(v), 12 + 7 * s) = " +
							"sum({i:num | i < 4}, " +
							"    λi:num. " +
							"        COND(«port labels»(q, v, i) ≠ q(v) ∧ «port labels»(q, v, i) = «entry»(y(v), 9 + 7 * s), " +
							"            1, " +
							"            0)) + " +
							"sum({i:num | i < 4}, " +
							"    λi:num. COND(«round child»(y, v, i), «entry»(«port labels»(y, v, i), 12 + 7 * s), 0))",
					},
					Derive(func(c *Argument) {
						v := c.FixAs[Nat]("v")
						inC := c.Assume()
						c.Show(
							"the round test at v, slot s",
							By(slot, roundParts(c, passes, v, inC)[7]))
					}))
				atRoot := b.Have(
					"at the root field 13 + 7s is field 12 + 7s",
					"∀v:num. v ∈ «C» ∧ «entry»(y(v), 2) = 0 ⇒ «entry»(y(v), 13 + 7 * s) = «entry»(y(v), 12 + 7 * s)",
					Derive(func(c *Argument) {
						v := c.FixAs[Nat]("v")
						given := c.Conjuncts(
							c.Assume(),
							"v lies in the cluster",
							"v has depth 0")
						c.Show(
							"the round test at v",
							By(given[1], slotAt(c, v, given[0])[8]))
					}))
				atKept := b.Have(
					"field 13 + 7s is kept across the cluster's edges",
					Statement{
						Binders: "∀v i:num.",
						Hypotheses: []string{
							"v ∈ «C»",
							"i < 4",
							"«round edge»(v, i)",
						},
						Conclusion: "«entry»(«port labels»(y, v, i), 13 + 7 * s) = «entry»(y(v), 13 + 7 * s)",
					},
					Derive(func(c *Argument) {
						v := c.FixAs[Nat]("v")
						c.FixAs[Nat]("i")
						given := c.Conjuncts(
							c.Assume(),
							"v lies in the cluster",
							"i is a port",
							"the key behind is the cluster's",
							"and the name another")
						c.Show(
							"the round test at v",
							By(given[1], given[2], given[3], slotAt(c, v, given[0])[2]))
					}))
				atWeights := b.Have(
					"and these are the ports whose far key is the slot key",
					Statement{
						Binders:    "∀v:num.",
						Hypotheses: []string{"v ∈ «C»"},
						Conclusion: "sum({i:num | i < 4}, " +
							"    λi:num. " +
							"        COND(«port labels»(q, v, i) ≠ q(v) ∧ «port labels»(q, v, i) = «entry»(y(v), 9 + 7 * s), " +
							"            1, " +
							"            0)) = " +
							"sum({i:num | i < 4}, λi:num. COND(q(«far»(v, i)) ≠ q(u) ∧ q(«far»(v, i)) = «slot key»(s), 1, 0))",
					},
					Derive(func(c *Argument) {
						v := c.FixAs[Nat]("v")
						inC := c.Assume()
						ports := c.Have(
							"port by port",
							Statement{
								Binders:    "∀i:num.",
								Hypotheses: []string{"i < 4"},
								Conclusion: "COND( " +
									"    «port labels»(q, v, i) ≠ q(v) ∧ «port labels»(q, v, i) = «entry»(y(v), 9 + 7 * s), 1, 0) = " +
									"COND(q(«far»(v, i)) ≠ q(u) ∧ q(«far»(v, i)) = «slot key»(s), 1, 0)",
							},
							Derive(func(d *Argument) {
								d.FixAs[Nat]("i")
								port := d.Assume()
								d.Show(
									"v has the cluster's key and its slot key",
									By(port, inC, keys.At(v)))
							}))
						c.Show(
							"so the counts agree",
							By(ports, nat_sum.Congruence))
					}))
				at := b.Have(
					"field 13 + 7s counts the darts leaving at the slot key",
					"∀x:num. x ∈ «C» ⇒ «entry»(y(x), 13 + 7 * s) = card(«ending at»(q(u), «slot key»(s)))",
					By(
						portMap,
						distinct,
						clustered,
						inV,
						passes,
						atWeights,
						atSums,
						atRoot,
						atKept,
						At(
							ClusterDartCount,
							V,
							σ,
							p,
							q,
							y,
							b.TermAs[Fun[Nat, Nat]]("λv:num. "+
								"    sum({i:num | i < 4}, "+
								"        λi:num. "+
								"            COND(«port labels»(q, v, i) ≠ q(v) ∧ "+
								"                «port labels»(q, v, i) = «entry»(y(v), 9 + 7 * s), "+
								"                1, "+
								"                0))"),
							b.TermAs[Fun[Nat, Bool]]("λk:num. k ≠ q(u) ∧ k = «slot key»(s)"),
							Q,
							w,
							u,
							b.TermAs[Nat]("12 + 7 * s"),
							b.TermAs[Nat]("13 + 7 * s"))))
				b.Show(
					"so at every vertex the slot holds the cluster's key and the true counts",
					By(keys, below, at))
			}))
		a.Show(
			"the leaving darts and the slots",
			By(six, slots))
	}),
})}
