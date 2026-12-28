package quantile_separator

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/certified_separator/certified_separator"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/certified_separator/port_tree_label"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/port_map"
	"github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// TrueRecordsPass — records that hold the true values of a quantile round pass
// its test at u. The values: the cluster's tree label Z; the subtree totals T of
// the leaving ports, and for slot s of those below and at its key K; the
// leaving darts, the load and the merged key of the cluster; the darts below
// and at each slot key; and the load and merged key of the slot key when some
// dart leaves. Each conjunct of port_round_test is one of these facts read at
// u and at the vertices behind its ports: the tree test reads the cluster's
// own ports (ClusterTreeTest), a sum is a subtree total (RoundSumsHold) whose
// root holds the count of the darts it counts (DartsByVertex), a field read
// off the key agrees across the cluster, and the slot keys rank and merge as
// QuantileSlotKeys says.
var TrueRecordsPass = trueRecordsPassThm{family.Add(registry.ProofEntry{
	Name: "TrueRecordsPass",
	Key:  "prop_48223efcd1f4c7f9",
	Build: family.Theorem(Statement{
		Binders: "∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀p q f y:(num → num). " +
			"∀Z K:(num → num → num). " +
			"∀T:(num → (num → num) → num → num). " +
			"∀Q w u:num.",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"u ∈ V",
			"rem(Z(q(u), u), 2 ^ w) = card(«C»)",
			"port_tree_test(2 ^ w, " +
				"    p(u), " +
				"    Z(q(u), u), " +
				"    λi:num. snd(«cluster map»((u, i))), " +
				"    λi:num. p(fst(«cluster map»((u, i)))), " +
				"    λi:num. Z(q(u), fst(«cluster map»((u, i)))))",
			"∀W:(num → num). ∀v:num. " +
				"    v ∈ «C» ⇒ " +
				"    T(q(u), W, v) = " +
				"    W(v) + sum({i:num | i < 4}, λi:num. COND(«home child»(v, i), T(q(u), W, «far»(v, i)), 0))",
			"∀W:(num → num). ∀v:num. v ∈ «C» ∧ «level»(Z(q(u), v)) = 0 ⇒ T(q(u), W, v) = sum(«C», W)",
			"∀s:num. card(«leaving»(q(u))) = 0 ⇒ K(q(u), s) = 0",
			"∀s:num. " +
				"    s < 1024 ∧ 0 < card(«leaving»(q(u))) ⇒ " +
				"    K(q(u), s) ∈ image(q, V) ∧ " +
				"    1024 * card(«ending below»(q(u), K(q(u), s))) ≤ s * card(«leaving»(q(u))) ∧ " +
				"    s * card(«leaving»(q(u))) < " +
				"    1024 * (card(«ending below»(q(u), K(q(u), s))) + card(«ending at»(q(u), K(q(u), s))))",
			"(∃s:num. «slot cand»(s)) ⇒ " +
				"(∃s:num. «slot cand»(s) ∧ f(q(u)) = K(q(u), s)) ∧ (∀s:num. «slot cand»(s) ⇒ f(q(u)) ≤ K(q(u), s))",
			"¬(∃s:num. «slot cand»(s)) ⇒ f(q(u)) = q(u)",
			"∀v κ:num. " +
				"    v ∈ V ∧ q(v) = κ ⇒ " +
				"    rem(y(v), 2 ^ (5 * w)) = Z(κ, v) ∧ " +
				"    «entry»(y(v), 5) = T(κ, «ports»(λk:num. k ≠ κ), v) ∧ " +
				"    «entry»(y(v), 6) = card(«leaving»(κ)) ∧ " +
				"    «entry»(y(v), 7) = «load»(κ) ∧ " +
				"    «entry»(y(v), 8) = f(κ)",
			"∀s v κ:num. " +
				"    s < 1024 ∧ v ∈ V ∧ q(v) = κ ⇒ " +
				"    «entry»(y(v), 9 + 7 * s) = K(κ, s) ∧ " +
				"    «entry»(y(v), 10 + 7 * s) = T(κ, «ports»(λk:num. k ≠ κ ∧ k < K(κ, s)), v) ∧ " +
				"    «entry»(y(v), 11 + 7 * s) = card(«ending below»(κ, K(κ, s))) ∧ " +
				"    «entry»(y(v), 12 + 7 * s) = T(κ, «ports»(λk:num. k ≠ κ ∧ k = K(κ, s)), v) ∧ " +
				"    «entry»(y(v), 13 + 7 * s) = card(«ending at»(κ, K(κ, s))) ∧ " +
				"    «entry»(y(v), 14 + 7 * s) = COND(0 < card(«leaving»(κ)), «load»(K(κ, s)), 0) ∧ " +
				"    «entry»(y(v), 15 + 7 * s) = COND(0 < card(«leaving»(κ)), f(K(κ, s)), 0)",
		},
		Conclusion: "«round check»(q, y, u)",
		Abbrev: Abbrev{
			{Name: "level", Text: "λx:num. rem(div(div(x, 2 ^ w), 2 ^ w), 2 ^ w)"},
			{Name: "parent", Text: "λx:num. rem(div(div(div(x, 2 ^ w), 2 ^ w), 2 ^ w), 2 ^ w)"},
			{Name: "home child", Text: "λv i:num. " +
				"    q(«far»(v, i)) = q(u) ∧ " +
				"    p(«far»(v, i)) ≠ p(v) ∧ " +
				"    «level»(Z(q(u), «far»(v, i))) = «level»(Z(q(u), v)) + 1 ∧ " +
				"    «parent»(Z(q(u), «far»(v, i))) = snd(σ((v, i)))"},
			{Name: "ports", Text: "λR:(num → bool). λv:num. " +
				"    sum({i:num | i < 4}, λi:num. COND(R(q(«far»(v, i))), 1, 0))"},
			{Name: "slot cand", Text: "λs:num. " +
				"    s < 1024 ∧ " +
				"    0 < card(«leaving»(q(u))) ∧ " +
				"    f(K(q(u), s)) = K(q(u), s) ∧ " +
				"    («load»(q(u)) < «load»(K(q(u), s)) ∨ " +
				"        («load»(q(u)) = «load»(K(q(u), s)) ∧ K(q(u), s) < q(u))) ∧ " +
				"    «load»(q(u)) < 1024 * Q * card(«ending at»(q(u), K(q(u), s)))"},
			{Name: "record cand", Text: "λs:num. " +
				"    0 < «entry»(y(u), 6) ∧ " +
				"    «entry»(y(u), 15 + 7 * s) = «entry»(y(u), 9 + 7 * s) ∧ " +
				"    («entry»(y(u), 7) < «entry»(y(u), 14 + 7 * s) ∨ " +
				"        («entry»(y(u), 7) = «entry»(y(u), 14 + 7 * s) ∧ «entry»(y(u), 9 + 7 * s) < q(u))) ∧ " +
				"    «entry»(y(u), 7) < 1024 * Q * «entry»(y(u), 13 + 7 * s)"},
		},
	}, func(
		a *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
		p, q, f, y *Arrow[Nat, Nat],
		Z, K *Arrow2[Nat, Nat, Nat],
		T *Arrow2[Nat, Fun[Nat, Nat], Fun[Nat, Nat]],
		Q, w, u *Expr[Nat],
		portMap, vertex, size, tree, totals, rooted, noLeaving, ranks, merged, unmerged, header, slots Fact,
	) {
		own := a.Have(
			"u is a vertex of its own key",
			"u ∈ V ∧ q(u) = q(u)",
			By(vertex))
		home := a.Have(
			"u lies in its own cluster",
			"u ∈ «C»",
			BySets(vertex))
		atU := a.Conjuncts(
			GroupPremises(own, header.At(u, q.Apply(u))),
			"the tree label of u",
			"the leaving ports below u",
			"the darts leaving its cluster",
			"its load",
			"its merged key")
		ports := a.Have(
			"a port of u leads to a vertex",
			"∀i:num. i < 4 ⇒ «far»(u, i) ∈ V",
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				port := b.Assume()
				b.Show(
					"a port map sends a dart to a dart",
					By(portMap, vertex, port, port_map.PortMapDart.At(V, σ, u, i)))
			}))
		inside := a.Have(
			"a port that stays in the cluster leads to a vertex of the cluster",
			Statement{
				Binders:    "∀i:num.",
				Hypotheses: []string{"i < 4", "«port labels»(q, u, i) = q(u)"},
				Conclusion: "«far»(u, i) ∈ V ∧ q(«far»(u, i)) = q(u) ∧ «port labels»(y, u, i) = y(«far»(u, i))",
			},
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				port := b.Assume()
				b.Show(
					"its far end",
					By(port, ports.At(i)))
			}))
		constant := a.Have(
			"the fields read off the key agree across the cluster",
			Statement{
				Binders:    "∀v:num.",
				Hypotheses: []string{"v ∈ V ∧ q(v) = q(u)"},
				Conclusion: "«entry»(y(v), 6) = «entry»(y(u), 6) ∧ " +
					"«entry»(y(v), 7) = «entry»(y(u), 7) ∧ " +
					"«entry»(y(v), 8) = «entry»(y(u), 8) ∧ " +
					"(∀s:num. " +
					"    s < 1024 ⇒ " +
					"    «entry»(y(v), 9 + 7 * s) = «entry»(y(u), 9 + 7 * s) ∧ " +
					"    «entry»(y(v), 11 + 7 * s) = «entry»(y(u), 11 + 7 * s) ∧ " +
					"    «entry»(y(v), 13 + 7 * s) = «entry»(y(u), 13 + 7 * s) ∧ " +
					"    «entry»(y(v), 14 + 7 * s) = «entry»(y(u), 14 + 7 * s) ∧ " +
					"    «entry»(y(v), 15 + 7 * s) = «entry»(y(u), 15 + 7 * s))",
			},
			Derive(func(b *Argument) {
				v := b.FixAs[Nat]("v")
				same := b.Assume()
				b.Show(
					"each is a value at the key of the cluster",
					SplitConj(
						Case(
							"the leaving darts, the load and the merged key",
							By(same, vertex, header.At(v, q.Apply(u)), atU[2], atU[3], atU[4])),
						Case(
							"the slot keys, their counts, loads and merged keys",
							Derive(func(c *Argument) {
								s := c.FixAs[Nat]("s")
								slot := c.Assume()
								c.Show(
									"read at the key of the cluster",
									By(same, slot, vertex, slots.At(s, v, q.Apply(u)), slots.At(s, u, q.Apply(u))))
							}))))
			}))
		acrossEdges := func(label string) Action {
			return Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				edge := b.Assume()
				b.Show(
					label,
					By(edge, inside.At(i), constant.At(b.TermAs[Nat]("«far»(u, i)"))))
			})
		}
		count := a.Have(
			"the round counts the ports of u by their keys",
			"∀R:(num → bool). "+
				"    sum({i:num | i < 4}, λi:num. COND(R(«port labels»(q, u, i)), 1, 0)) = «ports»(R, u)",
			Derive(func(b *Argument) {
				b.FixAs[Fun[Nat, Bool]]("R")
				portwise := b.Have(
					"port by port",
					Statement{
						Binders:    "∀i:num.",
						Hypotheses: []string{"i ∈ {i:num | i < 4}"},
						Conclusion: "COND(R(«port labels»(q, u, i)), 1, 0) = COND(R(q(«far»(u, i))), 1, 0)",
					},
					Derive(func(c *Argument) {
						c.FixAs[Nat]("i")
						port := c.Assume()
						c.Show(
							"a port below 4 reads the key behind it",
							By(port))
					}))
				b.Show(
					"so the sums agree",
					By(
						portwise,
						nat_sum.Congruence.At(
							b.TermAs[Set[Nat]]("{i:num | i < 4}"),
							b.TermAs[Fun[Nat, Nat]]("λi:num. COND(R(«port labels»(q, u, i)), 1, 0)"),
							b.TermAs[Fun[Nat, Nat]]("λi:num. COND(R(q(«far»(u, i))), 1, 0)"))))
			}))
		labelled := a.Have(
			"the depth and parent port of a record of the cluster are those of its tree label",
			Statement{
				Binders:    "∀v:num.",
				Hypotheses: []string{"v ∈ «C»"},
				Conclusion: "«entry»(y(v), 2) = «level»(Z(q(u), v)) ∧ «entry»(y(v), 3) = «parent»(Z(q(u), v))",
			},
			Derive(func(b *Argument) {
				v := b.FixAs[Nat]("v")
				inC := b.Assume()
				b.Show(
					"fields 2 and 3 of the label",
					By(inC, header.At(v, q.Apply(u)), TreeLabelEntries.At(w, y.Apply(v))))
			}))
		finiteLeaving := a.Have(
			"the darts leaving the cluster are finitely many",
			"finite(«leaving»(q(u)))",
			By(
				a.Have(
					"V has finitely many darts",
					"finite(port_darts(V))",
					By(portMap, port_map.PortMapOnDef, port_map.PortDartsFinite)),
				finite_set.FiniteRestrict.At(
					a.TermAs[Set[Prod[Nat, Nat]]]("port_darts(V)"),
					a.TermAs[Fun[Prod[Nat, Nat], Bool]]("λd:prod(num, num). q(fst(d)) = q(u) ∧ q(fst(σ(d))) ≠ q(u)"))))
		leaves := a.Have(
			"a port of u to another key makes some dart leave the cluster",
			"∀i:num. i < 4 ∧ q(«far»(u, i)) ≠ q(u) ⇒ 0 < card(«leaving»(q(u)))",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("i")
				port := b.Assume()
				dart := b.Have(
					"(u, i) is a leaving dart",
					"(u, i) ∈ «leaving»(q(u))",
					By(
						port,
						vertex,
						port_map.PortDartMember.At(V, b.TermAs[Prod[Nat, Nat]]("(u, i)")),
						pairs.Fst,
						pairs.Snd))
				nonzero := b.Have(
					"a finite set with an element has nonzero size",
					"card(«leaving»(q(u))) ≠ 0",
					By(
						dart,
						finiteLeaving,
						set_basic.NotInEmpty,
						cardinality.CardEqZero.At(b.TermAs[Set[Prod[Nat, Nat]]]("«leaving»(q(u))"))))
				b.Show(
					"so a positive one",
					ByArith(nonzero))
			}))
		keyAt := a.Have(
			"the slot keys of u",
			"∀s:num. s < 1024 ⇒ «entry»(y(u), 9 + 7 * s) = K(q(u), s)",
			Derive(func(b *Argument) {
				s := b.FixAs[Nat]("s")
				slot := b.Assume()
				b.Show(
					"field 9 + 7s",
					By(slot, own, slots.At(s, u, q.Apply(u))))
			}))
		candidates := a.Have(
			"a slot of the record is a candidate exactly when its key is one",
			"∀s:num. s < 1024 ∧ «record cand»(s) ⇔ «slot cand»(s)",
			Derive(func(b *Argument) {
				s := b.FixAs[Nat]("s")
				b.Cases(b.TermAs[Bool]("s < 1024"))
				b.When(
					"a slot of the record holds its key's values",
					func(c *Argument, slot Fact) {
						c.Show(
							"field by field",
							By(slot, own, atU[2], atU[3], slots.At(s, u, q.Apply(u))))
					})
				b.Otherwise(
					"no slot past 1023",
					func(c *Argument, past Fact) {
						c.Show(
							"neither side holds",
							By(past))
					})
			}))
		slotEdges := func(label string) Action {
			return Derive(func(b *Argument) {
				b.FixAs[Nat]("s")
				slot := b.Assume()
				i := b.FixAs[Nat]("i")
				edge := b.Assume()
				b.Show(
					label,
					By(slot, edge, inside.At(i), constant.At(b.TermAs[Nat]("«far»(u, i)"))))
			})
		}
		slotRank := func(label string) Action {
			return Derive(func(b *Argument) {
				s := b.FixAs[Nat]("s")
				slot := b.Assume()
				b.Show(
					label,
					By(slot, own, atU[2], slots.At(s, u, q.Apply(u)), ranks.At(s)))
			})
		}
		slotEmpty := func(label string) Action {
			return Derive(func(b *Argument) {
				s := b.FixAs[Nat]("s")
				slot := b.Assume()
				b.Show(
					label,
					By(slot, own, atU[2], slots.At(s, u, q.Apply(u)), noLeaving.At(s), nat_order.LessThanIrrefl))
			})
		}
		slotNeighbour := func(label string) Action {
			return Derive(func(b *Argument) {
				s := b.FixAs[Nat]("s")
				slot := b.Assume()
				i := b.FixAs[Nat]("i")
				port := b.Assume()
				some := b.Have(
					"some dart leaves the cluster",
					"0 < card(«leaving»(q(u)))",
					By(port, keyAt.At(s), leaves.At(i)))
				far := b.TermAs[Nat]("«far»(u, i)")
				b.Show(
					label,
					By(
						port,
						slot,
						some,
						own,
						keyAt.At(s),
						slots.At(s, u, q.Apply(u)),
						ports.At(i),
						header.At(far, q.Apply(far))))
			})
		}
		a.Do(Simp(Fwd(PortRoundTestDef)))
		a.Show(
			"each conjunct of the round test",
			SplitConjAll(
				Case(
					"the tree test reads the cluster's own ports",
					Derive(func(b *Argument) {
						cluster := b.TermAs[Set[Nat]]("«C»")
						clusterMap := b.TermAs[Fun[Prod[Nat, Nat], Prod[Nat, Nat]]]("«cluster map»")
						restricted := b.Have(
							"the cluster map is a port map on the cluster",
							"port_map_on(«C», «cluster map»)",
							By(
								portMap,
								b.Have(
									"the cluster is a part of V",
									"«C» ⊆ V",
									BySets()),
								port_map.PortInternalMap.At(V, cluster, σ)))
						labels := b.Have(
							"behind each port of u the cluster map stays in the cluster, where Z is the record's tree label",
							Statement{
								Binders:    "∀i:num.",
								Hypotheses: []string{"i < 4"},
								Conclusion: "Z(q(u), fst(«cluster map»((u, i)))) = " +
									"COND(fst(«cluster map»((u, i))) ∈ «C», rem(y(fst(«cluster map»((u, i)))), 2 ^ (5 * w)), 0)",
							},
							Derive(func(c *Argument) {
								i := c.FixAs[Nat]("i")
								port := c.Assume()
								far := c.TermAs[Nat]("fst(«cluster map»((u, i)))")
								c.Show(
									"the far end is a vertex of the cluster",
									By(
										port,
										home,
										restricted,
										port_map.PortMapDart.At(cluster, clusterMap, u, i),
										header.At(far, q.Apply(u))))
							}))
						onCluster := b.Have(
							"u passes the tree test on the cluster's own ports, with the records' tree labels",
							"port_tree_test(2 ^ w, "+
								"    p(u), "+
								"    rem(y(u), 2 ^ (5 * w)), "+
								"    λi:num. snd(«cluster map»((u, i))), "+
								"    λi:num. p(fst(«cluster map»((u, i)))), "+
								"    λi:num. "+
								"        COND(fst(«cluster map»((u, i))) ∈ «C», "+
								"            rem(y(fst(«cluster map»((u, i)))), 2 ^ (5 * w)), "+
								"            0))",
							By(labels, tree, atU[0], port_tree_label.TreeTestPorts))
						b.Show(
							"which is the tree conjunct of the round test",
							By(onCluster, portMap, home, At(ClusterTreeTest, V, σ, p, q, y, w, u, u)))
					})),
				Case(
					"the leaving ports are summed up the tree",
					Derive(func(b *Argument) {
						R := b.TermAs[Fun[Nat, Bool]]("λk:num. k ≠ q(u)")
						fields := b.Have(
							"the depth, the parent port and the total of each record of the cluster",
							Statement{
								Binders:    "∀v:num.",
								Hypotheses: []string{"v ∈ «C»"},
								Conclusion: "«entry»(y(v), 2) = «level»(Z(q(u), v)) ∧ " +
									"«entry»(y(v), 3) = «parent»(Z(q(u), v)) ∧ " +
									"«entry»(y(v), 5) = T(q(u), «ports»(λk:num. k ≠ q(u)), v)",
							},
							Derive(func(c *Argument) {
								v := c.FixAs[Nat]("v")
								inC := c.Assume()
								c.Show(
									"read off the key of the cluster",
									By(inC, labelled.At(v), header.At(v, q.Apply(u))))
							}))
						b.Show(
							"field 5 is the subtree total",
							By(
								fields,
								vertex,
								portMap,
								totals.At(b.TermAs[Fun[Nat, Nat]]("«ports»(λk:num. k ≠ q(u))")),
								count.At(R),
								RoundSumsHold.At(
									V,
									σ,
									p,
									q,
									y,
									b.TermAs[Fun[Nat, Nat]]("Z(q(u))"),
									b.TermAs[Fun[Nat, Nat]]("T(q(u), «ports»(λk:num. k ≠ q(u)))"),
									b.TermAs[Fun[Nat, Nat]]("«ports»(λk:num. k ≠ q(u))"),
									b.TermAs[Nat]("2 ^ w"),
									w,
									u,
									b.TermAs[Nat]("5"))))
					})),
				Case(
					"the leaving darts are a value of the cluster",
					acrossEdges("field 6 behind a port inside the cluster")),
				Case(
					"at the root the leaving ports below it are all the leaving darts",
					Derive(func(b *Argument) {
						root := b.Assume()
						b.Show(
							"the root's total counts the leaving darts vertex by vertex",
							By(
								root,
								vertex,
								portMap,
								labelled.At(u),
								atU[1],
								atU[2],
								rooted.At(b.TermAs[Fun[Nat, Nat]]("«ports»(λk:num. k ≠ q(u))"), u),
								DartsByVertex.At(V, σ, q, b.TermAs[Fun[Nat, Bool]]("λk:num. k ≠ q(u)"), q.Apply(u))))
					})),
				Case(
					"the load is a value of the cluster",
					acrossEdges("field 7 behind a port inside the cluster")),
				Case(
					"the load is the size plus Q per leaving dart",
					By(
						portMap,
						size,
						atU[0],
						atU[2],
						atU[3],
						TreeLabelEntries.At(w, y.Apply(u)),
						certified_separator.PortLoadByDarts.At(V, σ, q, Q, q.Apply(u)))),
				Case(
					"the merged key is a value of the cluster",
					acrossEdges("field 8 behind a port inside the cluster")),
				Case(
					"the slot key is a value of the cluster",
					slotEdges("field 9 + 7s behind a port inside the cluster")),
				Case(
					"the darts below it are a value of the cluster",
					slotEdges("field 11 + 7s behind a port inside the cluster")),
				Case(
					"the darts at it are a value of the cluster",
					slotEdges("field 13 + 7s behind a port inside the cluster")),
				Case(
					"its load is a value of the cluster",
					slotEdges("field 14 + 7s behind a port inside the cluster")),
				Case(
					"its merged key is a value of the cluster",
					slotEdges("field 15 + 7s behind a port inside the cluster")),
				Case(
					"the leaving ports below the slot key are summed up the tree",
					Derive(func(b *Argument) {
						s := b.FixAs[Nat]("s")
						slot := b.Assume()
						fields := b.Have(
							"the depth, the parent port and the total of each record of the cluster",
							Statement{
								Binders:    "∀v:num.",
								Hypotheses: []string{"v ∈ «C»"},
								Conclusion: "«entry»(y(v), 2) = «level»(Z(q(u), v)) ∧ " +
									"«entry»(y(v), 3) = «parent»(Z(q(u), v)) ∧ " +
									"«entry»(y(v), 10 + 7 * s) = T(q(u), «ports»(λk:num. k ≠ q(u) ∧ k < K(q(u), s)), v)",
							},
							Derive(func(c *Argument) {
								v := c.FixAs[Nat]("v")
								inC := c.Assume()
								c.Show(
									"read off the key of the cluster",
									By(inC, slot, labelled.At(v), slots.At(s, v, q.Apply(u))))
							}))
						b.Do(GroupPremises(slot, keyAt.At(s)).Rw())
						b.Show(
							"field 10 + 7s is the subtree total",
							By(
								fields,
								vertex,
								portMap,
								keyAt.At(s),
								totals.At(b.TermAs[Fun[Nat, Nat]]("«ports»(λk:num. k ≠ q(u) ∧ k < K(q(u), s))")),
								count.At(b.TermAs[Fun[Nat, Bool]]("λk:num. k ≠ q(u) ∧ k < K(q(u), s)")),
								RoundSumsHold.At(
									V,
									σ,
									p,
									q,
									y,
									b.TermAs[Fun[Nat, Nat]]("Z(q(u))"),
									b.TermAs[Fun[Nat, Nat]]("T(q(u), «ports»(λk:num. k ≠ q(u) ∧ k < K(q(u), s)))"),
									b.TermAs[Fun[Nat, Nat]]("«ports»(λk:num. k ≠ q(u) ∧ k < K(q(u), s))"),
									b.TermAs[Nat]("2 ^ w"),
									w,
									u,
									b.TermAs[Nat]("10 + 7 * s"))))
					})),
				Case(
					"at the root they are all the darts leaving below the slot key",
					Derive(func(b *Argument) {
						s := b.FixAs[Nat]("s")
						slot := b.Assume()
						root := b.Assume()
						below := b.TermAs[Fun[Nat, Bool]]("λk:num. k ≠ q(u) ∧ k < K(q(u), s)")
						same := b.Have(
							"counted by the key behind, they are the darts leaving below the slot key",
							"{d:prod(num, num) | "+
								"    d ∈ port_darts(V) ∧ q(fst(d)) = q(u) ∧ (q(fst(σ(d))) ≠ q(u) ∧ q(fst(σ(d))) < K(q(u), s))} = "+
								"«ending below»(q(u), K(q(u), s))",
							BySets())
						b.Show(
							"the root's total counts them vertex by vertex",
							By(
								root,
								same,
								slot,
								own,
								portMap,
								labelled.At(u),
								slots.At(s, u, q.Apply(u)),
								rooted.At(b.TermAs[Fun[Nat, Nat]]("«ports»(λk:num. k ≠ q(u) ∧ k < K(q(u), s))"), u),
								DartsByVertex.At(V, σ, q, below, q.Apply(u))))
					})),
				Case(
					"the leaving ports at the slot key are summed up the tree",
					Derive(func(b *Argument) {
						s := b.FixAs[Nat]("s")
						slot := b.Assume()
						fields := b.Have(
							"the depth, the parent port and the total of each record of the cluster",
							Statement{
								Binders:    "∀v:num.",
								Hypotheses: []string{"v ∈ «C»"},
								Conclusion: "«entry»(y(v), 2) = «level»(Z(q(u), v)) ∧ " +
									"«entry»(y(v), 3) = «parent»(Z(q(u), v)) ∧ " +
									"«entry»(y(v), 12 + 7 * s) = T(q(u), «ports»(λk:num. k ≠ q(u) ∧ k = K(q(u), s)), v)",
							},
							Derive(func(c *Argument) {
								v := c.FixAs[Nat]("v")
								inC := c.Assume()
								c.Show(
									"read off the key of the cluster",
									By(inC, slot, labelled.At(v), slots.At(s, v, q.Apply(u))))
							}))
						b.Do(GroupPremises(slot, keyAt.At(s)).Rw())
						b.Show(
							"field 12 + 7s is the subtree total",
							By(
								fields,
								vertex,
								portMap,
								keyAt.At(s),
								totals.At(b.TermAs[Fun[Nat, Nat]]("«ports»(λk:num. k ≠ q(u) ∧ k = K(q(u), s))")),
								count.At(b.TermAs[Fun[Nat, Bool]]("λk:num. k ≠ q(u) ∧ k = K(q(u), s)")),
								RoundSumsHold.At(
									V,
									σ,
									p,
									q,
									y,
									b.TermAs[Fun[Nat, Nat]]("Z(q(u))"),
									b.TermAs[Fun[Nat, Nat]]("T(q(u), «ports»(λk:num. k ≠ q(u) ∧ k = K(q(u), s)))"),
									b.TermAs[Fun[Nat, Nat]]("«ports»(λk:num. k ≠ q(u) ∧ k = K(q(u), s))"),
									b.TermAs[Nat]("2 ^ w"),
									w,
									u,
									b.TermAs[Nat]("12 + 7 * s"))))
					})),
				Case(
					"at the root they are all the darts leaving at the slot key",
					Derive(func(b *Argument) {
						s := b.FixAs[Nat]("s")
						slot := b.Assume()
						root := b.Assume()
						at := b.TermAs[Fun[Nat, Bool]]("λk:num. k ≠ q(u) ∧ k = K(q(u), s)")
						same := b.Have(
							"counted by the key behind, they are the darts leaving at the slot key",
							"{d:prod(num, num) | "+
								"    d ∈ port_darts(V) ∧ q(fst(d)) = q(u) ∧ (q(fst(σ(d))) ≠ q(u) ∧ q(fst(σ(d))) = K(q(u), s))} = "+
								"«ending at»(q(u), K(q(u), s))",
							BySets())
						b.Show(
							"the root's total counts them vertex by vertex",
							By(
								root,
								same,
								slot,
								own,
								portMap,
								labelled.At(u),
								slots.At(s, u, q.Apply(u)),
								rooted.At(b.TermAs[Fun[Nat, Nat]]("«ports»(λk:num. k ≠ q(u) ∧ k = K(q(u), s))"), u),
								DartsByVertex.At(V, σ, q, at, q.Apply(u))))
					})),
				Case(
					"the level of the slot is at least the darts below its key",
					slotRank("the slot key sits at the slot's rank")),
				Case(
					"and below the darts up to its key",
					slotRank("the slot key sits at the slot's rank")),
				Case(
					"with no leaving dart the slot key is 0",
					slotEmpty("so is its key")),
				Case(
					"its load is 0",
					slotEmpty("so is its load field")),
				Case(
					"its merged key is 0",
					slotEmpty("so is its merged key field")),
				Case(
					"the vertex behind a port to the slot key holds its load",
					slotNeighbour("the far record holds the load of its own key")),
				Case(
					"and its merged key",
					slotNeighbour("the far record holds the merged key of its own key")),
				Case(
					"some candidate slot holds the merged key",
					Derive(func(b *Argument) {
						some := b.Assume()
						s, candidate := b.UnpackAs[Nat](some)
						key := b.Have(
							"its key is a candidate",
							"«slot cand»(s)",
							By(candidate, candidates.At(s)))
						exists := b.Have(
							"some slot key is a candidate",
							"∃s:num. «slot cand»(s)",
							Derive(func(c *Argument) {
								c.Take(s)
								c.Show(
									"the slot s",
									By(key))
							}))
						t, chosen := b.UnpackAs[Nat](b.Have(
							"so a candidate slot key is the merged key",
							"∃s:num. «slot cand»(s) ∧ f(q(u)) = K(q(u), s)",
							By(exists, merged)))
						b.Take(t)
						b.Show(
							"the record's slot t holds it",
							By(chosen, candidates.At(t), atU[4], keyAt.At(t)))
					})),
				Case(
					"the merged key is at most every candidate slot key",
					Derive(func(b *Argument) {
						b.Assume()
						s := b.FixAs[Nat]("s")
						cand := b.Assume()
						key := b.Have(
							"its key is a candidate",
							"«slot cand»(s)",
							By(cand, candidates.At(s)))
						exists := b.Have(
							"some slot key is a candidate",
							"∃s:num. «slot cand»(s)",
							Derive(func(c *Argument) {
								c.Take(s)
								c.Show(
									"the slot s",
									By(key))
							}))
						least := b.Have(
							"so the merged key is the least candidate key",
							"∀s:num. «slot cand»(s) ⇒ f(q(u)) ≤ K(q(u), s)",
							By(exists, merged))
						b.Show(
							"the least candidate key is at most this one",
							By(key, least.At(s), atU[4], cand, keyAt.At(s)))
					})),
				Case(
					"with no candidate slot the key stays",
					By(candidates, atU[4], unmerged))))
	}),
})}
