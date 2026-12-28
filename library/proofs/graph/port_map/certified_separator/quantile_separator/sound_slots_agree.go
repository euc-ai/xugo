package quantile_separator

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/registry"
)

// SlotsAgree — two families of records that pass the round test everywhere
// and hold the merged keys of one map agree, at every vertex, on the seven
// fields of every slot. Where darts leave the cluster, both slot keys sit at
// the same rank among the leaving darts (SlotRank), so they are equal
// (RankStep), and both slots read the load and merged key of that
// key's cluster (SlotFarRecord, RecordLoad); where none leaves, both slots
// are empty. The counts are the true counts (ClusterLeavingCounts), and sums
// along the cluster's tree with one weight agree (ClusterSumsAgree).
var SlotsAgree = slotsAgreeThm{family.Add(registry.ProofEntry{
	Name: "SlotsAgree",
	Key:  "prop_e76802be55fd506",
	Build: family.Theorem(Statement{
		Binders: "∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀p q y z f:(num → num). " +
			"∀Q w u s:num.",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"injective_on(V, p)",
			"port_clusters(V, σ, q)",
			"∀v:num. v ∈ V ⇒ «round check»(q, y, v)",
			"∀v:num. v ∈ V ⇒ «round check»(q, z, v)",
			"∀v:num. v ∈ V ⇒ «entry»(y(v), 8) = f(q(v))",
			"∀v:num. v ∈ V ⇒ «entry»(z(v), 8) = f(q(v))",
			"u ∈ V",
			"s < 1024",
		},
		Conclusion: "«entry»(z(u), 9 + 7 * s) = «entry»(y(u), 9 + 7 * s) ∧ " +
			"«entry»(z(u), 10 + 7 * s) = «entry»(y(u), 10 + 7 * s) ∧ " +
			"«entry»(z(u), 11 + 7 * s) = «entry»(y(u), 11 + 7 * s) ∧ " +
			"«entry»(z(u), 12 + 7 * s) = «entry»(y(u), 12 + 7 * s) ∧ " +
			"«entry»(z(u), 13 + 7 * s) = «entry»(y(u), 13 + 7 * s) ∧ " +
			"«entry»(z(u), 14 + 7 * s) = «entry»(y(u), 14 + 7 * s) ∧ " +
			"«entry»(z(u), 15 + 7 * s) = «entry»(y(u), 15 + 7 * s)",
	}, func(
		a *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
		p, q, y, z, f *Arrow[Nat, Nat],
		Q, w, u, s *Expr[Nat],
		portMap, distinct, clustered, passesY, passesZ, mergedY, mergedZ, inV, slot Fact,
	) {
		home := a.TermAs[Nat]("q(u)")
		inC := a.Have(
			"u lies in its own cluster",
			"u ∈ «C»",
			By(inV))
		onY := a.Have(
			"y passes on every cluster",
			"∀v x:num. x ∈ {x:num | x ∈ V ∧ q(x) = q(v)} ⇒ «round check»(q, y, x)",
			By(passesY))
		onZ := a.Have(
			"z passes on every cluster",
			"∀v x:num. x ∈ {x:num | x ∈ V ∧ q(x) = q(v)} ⇒ «round check»(q, z, x)",
			By(passesZ))
		clusterY := a.Have(
			"y passes on the cluster of u",
			"∀v:num. v ∈ «C» ⇒ «round check»(q, y, v)",
			By(passesY))
		clusterZ := a.Have(
			"z passes on the cluster of u",
			"∀v:num. v ∈ «C» ⇒ «round check»(q, z, v)",
			By(passesZ))
		counts := a.Have(
			"for records that pass on the cluster, field 6 and the slot's "+
				"counts are the true counts, the slot key the same across the cluster",
			Statement{
				Binders:    "∀t:(num → num).",
				Hypotheses: []string{"∀v:num. v ∈ «C» ⇒ «round check»(q, t, v)"},
				Conclusion: "∀v:num. " +
					"    v ∈ «C» ⇒ " +
					"    «entry»(t(v), 6) = card(«leaving»(q(u))) ∧ " +
					"    «entry»(t(v), 9 + 7 * s) = «entry»(t(u), 9 + 7 * s) ∧ " +
					"    «entry»(t(v), 11 + 7 * s) = card(«ending below»(q(u), «entry»(t(u), 9 + 7 * s))) ∧ " +
					"    «entry»(t(v), 13 + 7 * s) = card(«ending at»(q(u), «entry»(t(u), 9 + 7 * s)))",
			},
			Derive(func(b *Argument) {
				t := b.FixAs[Fun[Nat, Nat]]("t")
				passes := b.Assume()
				b.Show(
					"the counts of the cluster",
					By(
						portMap,
						distinct,
						clustered,
						inV,
						passes,
						slot,
						ClusterLeavingCounts.At(V, σ, p, q, t, Q, w, u)))
			}))
		emptyY := slotParts(a, roundParts(a, clusterY, u, inC), s, slot)[10]
		emptyZ := slotParts(a, roundParts(a, clusterZ, u, inC), s, slot)[10]
		key := a.Have(
			"the slot keys agree",
			"«entry»(z(u), 9 + 7 * s) = «entry»(y(u), 9 + 7 * s)",
			Derive(func(b *Argument) {
				b.Cases(b.TermAs[Bool]("0 < card(«leaving»(q(u)))"))
				b.When(
					"where darts leave, both keys sit at rank s, and one rank lies in the run of one key",
					func(c *Argument, leaves Fact) {
						rankY := c.Have(
							"the slot key of y sits at rank s",
							"1024 * card(«ending below»(q(u), «entry»(y(u), 9 + 7 * s))) ≤ s * card(«leaving»(q(u))) ∧ "+
								"s * card(«leaving»(q(u))) < "+
								"1024 * "+
								"(card(«ending below»(q(u), «entry»(y(u), 9 + 7 * s))) + "+
								"    card(«ending at»(q(u), «entry»(y(u), 9 + 7 * s))))",
							By(
								portMap,
								distinct,
								clustered,
								inV,
								clusterY,
								slot,
								leaves,
								SlotRank.At(V, σ, p, q, y, Q, w, u, s)))
						rankZ := c.Have(
							"so does the slot key of z",
							"1024 * card(«ending below»(q(u), «entry»(z(u), 9 + 7 * s))) ≤ s * card(«leaving»(q(u))) ∧ "+
								"s * card(«leaving»(q(u))) < "+
								"1024 * "+
								"(card(«ending below»(q(u), «entry»(z(u), 9 + 7 * s))) + "+
								"    card(«ending at»(q(u), «entry»(z(u), 9 + 7 * s))))",
							By(
								portMap,
								distinct,
								clustered,
								inV,
								clusterZ,
								slot,
								leaves,
								SlotRank.At(V, σ, p, q, z, Q, w, u, s)))
						counts := c.Conjuncts(
							GroupPremises(portMap, LeavingCounts.At(V, σ, q, home)),
							"none end below 0",
							"ending below k + 1 adds ending at k",
							"no more than all leaving darts",
							"those ending at j ≠ κ are the multiplicity from κ to j",
							"those ending below j, summed key by key",
							"all of them, summed key by key")
						keyY := c.TermAs[Nat]("«entry»(y(u), 9 + 7 * s)")
						guard := c.Have(
							"the level lies below 1024 times the darts ending below the slot key of y, plus one",
							"s * card(«leaving»(q(u))) < 1024 * card(«ending below»(q(u), «entry»(y(u), 9 + 7 * s) + 1))",
							ByArith(rankY, counts[1].At(keyY)))
						oneRun := c.Have(
							"the level lies in the run of one key only (RankStep)",
							"∃!k:num. "+
								"    1024 * card(«ending below»(q(u), k)) ≤ s * card(«leaving»(q(u))) ∧ "+
								"    s * card(«leaving»(q(u))) < "+
								"    1024 * (card(«ending below»(q(u), k)) + card(«ending at»(q(u), k)))",
							By(
								guard,
								counts[0],
								counts[1],
								RankStep.At(
									c.TermAs[Fun[Nat, Nat]]("λk:num. card(«ending below»(q(u), k))"),
									c.TermAs[Fun[Nat, Nat]]("λk:num. card(«ending at»(q(u), k))"),
									c.TermAs[Nat]("1024"),
									c.TermAs[Nat]("s * card(«leaving»(q(u)))"),
									c.TermAs[Nat]("«entry»(y(u), 9 + 7 * s) + 1"))))
						_, only := c.ObtainAs[Nat](
							"the key whose run holds the level",
							"∃k:num. "+
								"    (1024 * card(«ending below»(q(u), k)) ≤ s * card(«leaving»(q(u))) ∧ "+
								"        s * card(«leaving»(q(u))) < "+
								"        1024 * (card(«ending below»(q(u), k)) + card(«ending at»(q(u), k)))) ∧ "+
								"    (∀l:num. "+
								"        1024 * card(«ending below»(q(u), l)) ≤ s * card(«leaving»(q(u))) ∧ "+
								"        s * card(«leaving»(q(u))) < "+
								"        1024 * (card(«ending below»(q(u), l)) + card(«ending at»(q(u), l))) ⇒ "+
								"        l = k)",
							By(oneRun))
						unique := c.Conjuncts(
							only,
							"its run starts at or below the level",
							"and ends above it",
							"and no other key's run holds it")
						c.Show(
							"so the two keys are one",
							By(unique[2].At(c.TermAs[Nat]("«entry»(z(u), 9 + 7 * s)")), unique[2].At(keyY), rankY, rankZ))
					})
				b.Otherwise(
					"where no dart leaves, both slots are empty",
					func(c *Argument, none Fact) {
						zero := c.Have(
							"no dart leaves",
							"card(«leaving»(q(u))) = 0",
							ByArith(none))
						c.Show(
							"both keys are 0",
							By(zero, inC, clusterY, clusterZ, counts.At(y, u), counts.At(z, u), emptyY, emptyZ))
					})
			}))
		far := a.Have(
			"the slots read one load and one merged key",
			"«entry»(z(u), 14 + 7 * s) = «entry»(y(u), 14 + 7 * s) ∧ "+
				"«entry»(z(u), 15 + 7 * s) = «entry»(y(u), 15 + 7 * s)",
			Derive(func(b *Argument) {
				b.Cases(b.TermAs[Bool]("0 < card(«leaving»(q(u)))"))
				b.When(
					"where darts leave, both read the cluster of the one slot key",
					func(c *Argument, leaves Fact) {
						v, farY := c.ObtainAs[Nat](
							"the slot of y reads the record of a vertex v with the slot key",
							"∃v:num. "+
								"    v ∈ V ∧ "+
								"    q(v) = «entry»(y(u), 9 + 7 * s) ∧ "+
								"    q(v) ≠ q(u) ∧ "+
								"    «entry»(y(v), 7) = «entry»(y(u), 14 + 7 * s) ∧ "+
								"    «entry»(y(v), 8) = «entry»(y(u), 15 + 7 * s)",
							By(
								portMap,
								distinct,
								clustered,
								inV,
								clusterY,
								slot,
								leaves,
								SlotFarRecord.At(V, σ, p, q, y, Q, w, u, s)))
						x, farZ := c.ObtainAs[Nat](
							"the slot of z reads the record of a vertex x with the slot key",
							"∃x:num. "+
								"    x ∈ V ∧ "+
								"    q(x) = «entry»(z(u), 9 + 7 * s) ∧ "+
								"    q(x) ≠ q(u) ∧ "+
								"    «entry»(z(x), 7) = «entry»(z(u), 14 + 7 * s) ∧ "+
								"    «entry»(z(x), 8) = «entry»(z(u), 15 + 7 * s)",
							By(
								portMap,
								distinct,
								clustered,
								inV,
								clusterZ,
								slot,
								leaves,
								SlotFarRecord.At(V, σ, p, q, z, Q, w, u, s)))
						loadY := c.Have(
							"v's record holds the load of its cluster",
							"«entry»(y(v), 7) = port_load(V, σ, q, Q, q(v))",
							By(portMap, distinct, clustered, farY, onY, RecordLoad.At(V, σ, p, q, y, Q, w, v)))
						loadZ := c.Have(
							"x's record holds the load of its cluster",
							"«entry»(z(x), 7) = port_load(V, σ, q, Q, q(x))",
							By(portMap, distinct, clustered, farZ, onZ, RecordLoad.At(V, σ, p, q, z, Q, w, x)))
						c.Show(
							"v and x share the slot key, so their loads and merged keys agree",
							By(farY, farZ, key, loadY, loadZ, mergedY.At(v), mergedZ.At(x)))
					})
				b.Otherwise(
					"where no dart leaves, both slots are empty",
					func(c *Argument, none Fact) {
						zero := c.Have(
							"no dart leaves",
							"card(«leaving»(q(u))) = 0",
							ByArith(none))
						c.Show(
							"both slots hold 0",
							By(zero, inC, clusterY, clusterZ, counts.At(y, u), counts.At(z, u), emptyY, emptyZ))
					})
			}))
		keyAt := a.Have(
			"on the cluster the slot key of y is the one at u",
			"∀v:num. v ∈ «C» ⇒ «entry»(y(v), 9 + 7 * s) = «entry»(y(u), 9 + 7 * s)",
			By(clusterY, counts.At(y)))
		keyAtZ := a.Have(
			"and the slot key of z is it too",
			"∀v:num. v ∈ «C» ⇒ «entry»(z(v), 9 + 7 * s) = «entry»(y(u), 9 + 7 * s)",
			By(clusterZ, counts.At(z), key))
		sums := a.Have(
			"fields 10 + 7s and 12 + 7s of passing records with the cluster's slot key are sums along the tree",
			Statement{
				Binders: "∀t:(num → num).",
				Hypotheses: []string{
					"∀v:num. v ∈ «C» ⇒ «round check»(q, t, v)",
					"∀v:num. v ∈ «C» ⇒ «entry»(t(v), 9 + 7 * s) = «entry»(y(u), 9 + 7 * s)",
				},
				Conclusion: "∀v:num. " +
					"    v ∈ «C» ⇒ " +
					"    «entry»(t(v), 10 + 7 * s) = " +
					"    sum({i:num | i < 4}, " +
					"        λi:num. " +
					"            COND(«port labels»(q, v, i) ≠ q(v) ∧ " +
					"                «port labels»(q, v, i) < «entry»(y(u), 9 + 7 * s), " +
					"                1, " +
					"                0)) + " +
					"    sum({i:num | i < 4}, " +
					"        λi:num. COND(«round child»(t, v, i), «entry»(«port labels»(t, v, i), 10 + 7 * s), 0)) ∧ " +
					"    «entry»(t(v), 12 + 7 * s) = " +
					"    sum({i:num | i < 4}, " +
					"        λi:num. " +
					"            COND(«port labels»(q, v, i) ≠ q(v) ∧ " +
					"                «port labels»(q, v, i) = «entry»(y(u), 9 + 7 * s), " +
					"                1, " +
					"                0)) + " +
					"    sum({i:num | i < 4}, " +
					"        λi:num. COND(«round child»(t, v, i), «entry»(«port labels»(t, v, i), 12 + 7 * s), 0))",
			},
			Derive(func(b *Argument) {
				b.FixAs[Fun[Nat, Nat]]("t")
				given := b.Conjuncts(
					b.Assume(),
					"the records pass on the cluster",
					"their slot key is the cluster's")
				v := b.FixAs[Nat]("v")
				inside := b.Assume()
				slotV := slotParts(b, roundParts(b, given[0], v, inside), s, slot)
				b.Show(
					"read slot s of the round test at v, whose slot key is the cluster's",
					By(GroupPremises(inside, given[1].At(v)), slotV[5], slotV[7]))
			}))
		belowSums := a.Have(
			"fields 10 + 7s agree, sums along one tree with one weight",
			"«entry»(z(u), 10 + 7 * s) = «entry»(y(u), 10 + 7 * s)",
			By(
				portMap,
				distinct,
				clustered,
				inV,
				clusterY,
				clusterZ,
				keyAt,
				keyAtZ,
				sums.At(y),
				sums.At(z),
				inC,
				ClusterSumsAgree.At(
					V,
					σ,
					p,
					q,
					y,
					z,
					a.TermAs[Fun[Nat, Nat]]("λv:num. "+
						"    sum({i:num | i < 4}, "+
						"        λi:num. "+
						"            COND(«port labels»(q, v, i) ≠ q(v) ∧ "+
						"                «port labels»(q, v, i) < «entry»(y(u), 9 + 7 * s), "+
						"                1, "+
						"                0))"),
					Q,
					w,
					u,
					a.TermAs[Nat]("10 + 7 * s"),
					u)))
		atSums := a.Have(
			"fields 12 + 7s agree, sums along one tree with one weight",
			"«entry»(z(u), 12 + 7 * s) = «entry»(y(u), 12 + 7 * s)",
			By(
				portMap,
				distinct,
				clustered,
				inV,
				clusterY,
				clusterZ,
				keyAt,
				keyAtZ,
				sums.At(y),
				sums.At(z),
				inC,
				ClusterSumsAgree.At(
					V,
					σ,
					p,
					q,
					y,
					z,
					a.TermAs[Fun[Nat, Nat]]("λv:num. "+
						"    sum({i:num | i < 4}, "+
						"        λi:num. "+
						"            COND(«port labels»(q, v, i) ≠ q(v) ∧ "+
						"                «port labels»(q, v, i) = «entry»(y(u), 9 + 7 * s), "+
						"                1, "+
						"                0))"),
					Q,
					w,
					u,
					a.TermAs[Nat]("12 + 7 * s"),
					u)))
		counted := a.Have(
			"one key has one count of leaving darts below it and at it",
			"card(«ending below»(q(u), «entry»(z(u), 9 + 7 * s))) = "+
				"card(«ending below»(q(u), «entry»(y(u), 9 + 7 * s))) ∧ "+
				"card(«ending at»(q(u), «entry»(z(u), 9 + 7 * s))) = "+
				"card(«ending at»(q(u), «entry»(y(u), 9 + 7 * s)))",
			key.Rw(),
			Basic())
		a.Show(
			"the keys, the counts at them, the sums and the far fields agree",
			By(inC, key, far, counted, clusterY, clusterZ, counts.At(y, u), counts.At(z, u), belowSums, atSums))
	}),
})}
