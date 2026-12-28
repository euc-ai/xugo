package quantile_separator

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/certified_separator/certified_separator"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/certified_separator/port_tree_label"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_div_mod"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

// RoundRecordComplete — the true quantile records of a merge round pass it: on a
// clustering by keys q into connected clusters, each key the name of a vertex of
// its cluster and each cluster's load below 2^w, with names below M and
// 4M + 4 ≤ 2^w, some records below 2^(7177w) pass port_round_test at every vertex.
// Each cluster has tree labels in base 2^w (ClusterTreeLabels), subtree totals of
// every weight (ClusterSums) and slot keys (QuantileSlotKeys); the record of a
// vertex packs its label, the totals of its leaving ports below and at each slot
// key, the cluster's counts, load and merged key, and the slot keys' loads and
// merged keys (SlotRecord). Every field is a name, a load or a count of at most
// 4M leaving darts, so it fits in w bits; and records holding the true values pass
// the test (TrueRecordsPass).
var RoundRecordComplete = roundRecordCompleteThm{family.Add(registry.ProofEntry{
	Name: "RoundRecordComplete",
	Key:  "prop_418f2b5c6e822f04",
	Reading: "On a clustering whose keys are member names and whose loads fit in w bits, " +
		"the true records of one quantile round fit in 7177 fields of w bits and pass its test.",
	Build: family.Theorem(Statement{
		Binders: "∀V:set(num). ∀σ:(prod(num, num) → prod(num, num)). ∀p q:(num → num). ∀Q w M:num.",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"port_names(V, M, p)",
			"port_clusters(V, σ, q)",
			"∀u:num. u ∈ V ⇒ ∃v:num. v ∈ V ∧ p(v) = q(u) ∧ q(v) = q(u)",
			"∀i:num. i ∈ image(q, V) ⇒ port_load(V, σ, q, Q, i) < 2 ^ w",
			"4 * M + 4 ≤ 2 ^ w",
		},
		Conclusion: "∃y:(num → num). ∀u:num. u ∈ V ⇒ y(u) < 2 ^ (7177 * w) ∧ «round check»(q, y, u)",
		Abbrev: Abbrev{
			{Name: "cluster map of", Text: "λκ:num. port_internal(«members»(κ), σ)"},
			{Name: "level", Text: "λx:num. rem(div(div(x, 2 ^ w), 2 ^ w), 2 ^ w)"},
			{Name: "parent", Text: "λx:num. rem(div(div(div(x, 2 ^ w), 2 ^ w), 2 ^ w), 2 ^ w)"},
			{Name: "cluster child", Text: "λz:(num → num). λκ v i:num. " +
				"    q(«far»(v, i)) = κ ∧ " +
				"    p(«far»(v, i)) ≠ p(v) ∧ " +
				"    «level»(z(«far»(v, i))) = «level»(z(v)) + 1 ∧ " +
				"    «parent»(z(«far»(v, i))) = snd(σ((v, i)))"},
			{Name: "ports", Text: "λR:(num → bool). λv:num. " +
				"    sum({i:num | i < 4}, λi:num. COND(R(q(«far»(v, i))), 1, 0))"},
			{Name: "slot cand", Text: "λf k:(num → num). λκ s:num. " +
				"    s < 1024 ∧ " +
				"    0 < card(«leaving»(κ)) ∧ " +
				"    f(k(s)) = k(s) ∧ " +
				"    («load»(κ) < «load»(k(s)) ∨ («load»(κ) = «load»(k(s)) ∧ k(s) < κ)) ∧ " +
				"    «load»(κ) < 1024 * Q * card(«ending at»(κ, k(s)))"},
		},
	}, func(
		a *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
		p, q *Arrow[Nat, Nat],
		Q, w, M *Expr[Nat],
		portMap, named, clusters, keyed, loads, room Fact,
	) {
		names := a.Conjuncts(
			a.Unfolded(named, port_tree_label.PortNamesDef),
			"the names are distinct",
			"the names are below M")
		keysBelow := a.Have(
			"every key is the name of a vertex, so below M",
			"∀v:num. v ∈ V ⇒ q(v) < M",
			Derive(func(b *Argument) {
				v := b.FixAs[Nat]("v")
				inV := b.Assume()
				b.Show(
					"the vertex it names",
					By(inV, keyed.At(v), names[1]))
			}))
		roomy := a.Have(
			"2^w exceeds the names and is at least 4",
			"M < 2 ^ w ∧ 4 ≤ 2 ^ w",
			ByArith(room))
		positive := a.Have(
			"2^w is positive",
			"0 < 2 ^ w",
			ByArith(nat_arith.PowTwoNonzero.At(w)))
		f, merge := a.ObtainAs[Fun[Nat, Nat]](
			"the merge map of the round",
			"∃f:(num → num). port_merge(V, σ, q, Q, f)",
			By(Normalized, portMap, certified_separator.HeavyStarChoice.At(V, σ, q, Q)))
		mergedNames := a.Have(
			"a merged key is a name, so below M",
			"∀v:num. v ∈ V ⇒ f(q(v)) < M",
			Derive(func(b *Argument) {
				v := b.FixAs[Nat]("v")
				inV := b.Assume()
				b.Show(
					"the vertex the merged key names",
					By(inV, merge, keyed, names[1], certified_separator.MergedKeysAreNames.At(V, σ, p, q, f, Q, v)))
			}))
		keyBounds := a.Have(
			"a key of V is below M, and so is its merged key, and its load fits",
			"∀k:num. k ∈ image(q, V) ⇒ k < M ∧ «load»(k) < 2 ^ w ∧ f(k) < M",
			Derive(func(b *Argument) {
				k := b.FixAs[Nat]("k")
				key := b.Assume()
				v, keyOf := b.UnpackAs[Nat](b.Have(
					"some vertex has key k",
					"∃v:num. k = q(v) ∧ v ∈ V",
					By(key, set_basic.InImage.At(q, V, k))))
				b.Show(
					"the bounds at that vertex",
					By(Normalized, keyOf, key, keysBelow.At(v), mergedNames.At(v), loads.At(k)))
			}))
		Z, labelled := a.ObtainAs[Fun2[Nat, Nat, Nat]](
			"tree labels of every cluster, in base 2^w",
			"∃Z:(num → num → num). ∀κ:num. "+
				"    κ ∈ image(q, V) ⇒ "+
				"    (∀v:num. "+
				"        v ∈ «members»(κ) ⇒ "+
				"        Z(κ, v) < (2 ^ w) ^ 5 ∧ "+
				"        rem(Z(κ, v), 2 ^ w) = card(«members»(κ)) ∧ "+
				"        port_tree_test(2 ^ w, "+
				"            p(v), "+
				"            Z(κ, v), "+
				"            λi:num. snd(«cluster map of»(κ, (v, i))), "+
				"            λi:num. p(fst(«cluster map of»(κ, (v, i)))), "+
				"            λi:num. Z(κ, fst(«cluster map of»(κ, (v, i))))))",
			By(a.Have(
				"each cluster has tree labels",
				Statement{
					Binders:    "∀κ:num.",
					Hypotheses: []string{"κ ∈ image(q, V)"},
					Conclusion: "∃z:(num → num). ∀v:num. " +
						"    v ∈ «members»(κ) ⇒ " +
						"    z(v) < (2 ^ w) ^ 5 ∧ " +
						"    rem(z(v), 2 ^ w) = card(«members»(κ)) ∧ " +
						"    port_tree_test(2 ^ w, " +
						"        p(v), " +
						"        z(v), " +
						"        λi:num. snd(«cluster map of»(κ, (v, i))), " +
						"        λi:num. p(fst(«cluster map of»(κ, (v, i)))), " +
						"        λi:num. z(fst(«cluster map of»(κ, (v, i)))))",
				},
				Derive(func(b *Argument) {
					κ := b.FixAs[Nat]("κ")
					key := b.Assume()
					v, keyOf := b.UnpackAs[Nat](b.Have(
						"some vertex has key κ",
						"∃v:num. κ = q(v) ∧ v ∈ V",
						By(key, set_basic.InImage.At(q, V, κ))))
					vertex := b.Conjuncts(
						keyOf,
						"κ is the key of v",
						"v is a vertex")
					b.Do(vertex[0].Rw())
					b.Show(
						"ClusterTreeLabels on the cluster of v",
						By(
							portMap,
							named,
							clusters,
							vertex[1],
							roomy,
							ClusterTreeLabels.At(V, σ, p, q, M, b.TermAs[Nat]("2 ^ w"), v)))
				}))))
		T, summed := a.ObtainAs[Fun2[Nat, Fun[Nat, Nat], Fun[Nat, Nat]]](
			"subtree totals of every weight on every cluster",
			"∃T:(num → (num → num) → num → num). ∀κ:num. ∀W:(num → num). "+
				"    κ ∈ image(q, V) ⇒ "+
				"    (∀v:num. "+
				"        v ∈ «members»(κ) ⇒ "+
				"        T(κ, W, v) = "+
				"        W(v) + "+
				"        sum({i:num | i < 4}, "+
				"            λi:num. COND(«cluster child»(Z(κ), κ, v, i), T(κ, W, «far»(v, i)), 0)) ∧ "+
				"        («level»(Z(κ, v)) = 0 ⇒ T(κ, W, v) = sum(«members»(κ), W)) ∧ "+
				"        T(κ, W, v) ≤ sum(«members»(κ), W))",
			By(a.Have(
				"each cluster has subtree totals of each weight",
				Statement{
					Binders:    "∀κ:num. ∀W:(num → num).",
					Hypotheses: []string{"κ ∈ image(q, V)"},
					Conclusion: "∃S:(num → num). ∀v:num. " +
						"    v ∈ «members»(κ) ⇒ " +
						"    S(v) = " +
						"    W(v) + " +
						"    sum({i:num | i < 4}, λi:num. COND(«cluster child»(Z(κ), κ, v, i), S(«far»(v, i)), 0)) ∧ " +
						"    («level»(Z(κ, v)) = 0 ⇒ S(v) = sum(«members»(κ), W)) ∧ " +
						"    S(v) ≤ sum(«members»(κ), W)",
				},
				Derive(func(b *Argument) {
					κ := b.FixAs[Nat]("κ")
					W := b.FixAs[Fun[Nat, Nat]]("W")
					key := b.Assume()
					u, keyOf := b.UnpackAs[Nat](b.Have(
						"some vertex has key κ",
						"∃u:num. κ = q(u) ∧ u ∈ V",
						By(key, set_basic.InImage.At(q, V, κ))))
					vertex := b.Conjuncts(
						keyOf,
						"κ is the key of u",
						"u is a vertex")
					own := b.Have(
						"the key of u is a key of V",
						"q(u) ∈ image(q, V)",
						By(vertex[1], set_image.FunInImage.At(q, V, u)))
					b.Do(vertex[0].Rw())
					tested := b.Have(
						"the labels of its cluster pass the tree test",
						Statement{
							Binders:    "∀v:num.",
							Hypotheses: []string{"v ∈ «members»(q(u))"},
							Conclusion: "port_tree_test(2 ^ w, " +
								"    p(v), " +
								"    Z(q(u), v), " +
								"    λi:num. snd(«cluster map of»(q(u), (v, i))), " +
								"    λi:num. p(fst(«cluster map of»(q(u), (v, i)))), " +
								"    λi:num. Z(q(u), fst(«cluster map of»(q(u), (v, i)))))",
						},
						Derive(func(c *Argument) {
							v := c.FixAs[Nat]("v")
							member := c.Assume()
							c.Show(
								"the labels at the key of u",
								By(own, member, labelled.At(q.Apply(u), v)))
						}))
					b.Show(
						"ClusterSums on the cluster of u",
						By(
							portMap,
							names[0],
							clusters,
							vertex[1],
							tested,
							ClusterSums.At(V, σ, p, q, b.TermAs[Fun[Nat, Nat]]("Z(q(u))"), W, b.TermAs[Nat]("2 ^ w"), u)))
				}))))
		K, slotted := a.ObtainAs[Fun2[Nat, Nat, Nat]](
			"the slot keys of every cluster",
			"∃K:(num → num → num). ∀κ:num. "+
				"    κ ∈ image(q, V) ⇒ "+
				"    (∀s:num. card(«leaving»(κ)) = 0 ⇒ K(κ, s) = 0) ∧ "+
				"    (∀s:num. "+
				"        s < 1024 ∧ 0 < card(«leaving»(κ)) ⇒ "+
				"        K(κ, s) ∈ image(q, V) ∧ "+
				"        1024 * card(«ending below»(κ, K(κ, s))) ≤ s * card(«leaving»(κ)) ∧ "+
				"        s * card(«leaving»(κ)) < "+
				"        1024 * (card(«ending below»(κ, K(κ, s))) + card(«ending at»(κ, K(κ, s))))) ∧ "+
				"    ((∃s:num. «slot cand»(f, K(κ), κ, s)) ⇒ "+
				"        (∃s:num. «slot cand»(f, K(κ), κ, s) ∧ f(κ) = K(κ, s)) ∧ "+
				"        (∀s:num. «slot cand»(f, K(κ), κ, s) ⇒ f(κ) ≤ K(κ, s))) ∧ "+
				"    (¬(∃s:num. «slot cand»(f, K(κ), κ, s)) ⇒ f(κ) = κ)",
			By(a.Have(
				"each cluster has slot keys",
				Statement{
					Binders:    "∀κ:num.",
					Hypotheses: []string{"κ ∈ image(q, V)"},
					Conclusion: "∃k:(num → num). " +
						"    (∀s:num. card(«leaving»(κ)) = 0 ⇒ k(s) = 0) ∧ " +
						"    (∀s:num. " +
						"        s < 1024 ∧ 0 < card(«leaving»(κ)) ⇒ " +
						"        k(s) ∈ image(q, V) ∧ " +
						"        1024 * card(«ending below»(κ, k(s))) ≤ s * card(«leaving»(κ)) ∧ " +
						"        s * card(«leaving»(κ)) < " +
						"        1024 * (card(«ending below»(κ, k(s))) + card(«ending at»(κ, k(s))))) ∧ " +
						"    ((∃s:num. «slot cand»(f, k, κ, s)) ⇒ " +
						"        (∃s:num. «slot cand»(f, k, κ, s) ∧ f(κ) = k(s)) ∧ " +
						"        (∀s:num. «slot cand»(f, k, κ, s) ⇒ f(κ) ≤ k(s))) ∧ " +
						"    (¬(∃s:num. «slot cand»(f, k, κ, s)) ⇒ f(κ) = κ)",
				},
				Derive(func(b *Argument) {
					κ := b.FixAs[Nat]("κ")
					key := b.Assume()
					b.Show(
						"QuantileSlotKeys at κ",
						By(portMap, keysBelow, merge, key, QuantileSlotKeys.At(V, σ, q, f, Q, M, κ)))
				}))))
		aDef := a.Let("A", a.Term("λκ v j:num. "+
			"    COND(j < 5, "+
			"        «entry»(Z(κ, v), j), "+
			"        COND(j = 5, "+
			"            T(κ, «ports»(λk:num. k ≠ κ), v), "+
			"            COND(j = 6, card(«leaving»(κ)), COND(j = 7, «load»(κ), f(κ)))))"))
		hDef := a.Let("H", a.Term("λκ v s t:num. "+
			"    COND(t = 0, "+
			"        K(κ, s), "+
			"        COND(t = 1, "+
			"            T(κ, «ports»(λk:num. k ≠ κ ∧ k < K(κ, s)), v), "+
			"            COND(t = 2, "+
			"                card(«ending below»(κ, K(κ, s))), "+
			"                COND(t = 3, "+
			"                    T(κ, «ports»(λk:num. k ≠ κ ∧ k = K(κ, s)), v), "+
			"                    COND(t = 4, "+
			"                        card(«ending at»(κ, K(κ, s))), "+
			"                        COND(t = 5, "+
			"                            COND(0 < card(«leaving»(κ)), «load»(K(κ, s)), 0), "+
			"                            COND(0 < card(«leaving»(κ)), f(K(κ, s)), 0)))))))"))
		recDef := a.Let("rec", a.Term("λκ v:num. "+
			"    sum({j:num | j < 7177}, "+
			"        λj:num. 2 ^ (w * j) * COND(j < 9, A(κ, v, j), H(κ, v, div(j - 9, 7), rem(j - 9, 7))))"))
		y, yDef := a.LetAs[Fun[Nat, Nat]]("y", "λv:num. rec(q(v), v)")
		packed := a.Have(
			"the record of a vertex of key κ fits in 7177 fields and holds A and H",
			Statement{
				Binders:    "∀κ v:num.",
				Hypotheses: []string{"v ∈ V ∧ q(v) = κ"},
				Conclusion: "rec(κ, v) < 2 ^ (w * 7177) ∧ " +
					"(∀j:num. j < 9 ⇒ «entry»(rec(κ, v), j) = A(κ, v, j)) ∧ " +
					"(∀s:num. " +
					"    s < 1024 ⇒ " +
					"    «entry»(rec(κ, v), 9 + 7 * s) = H(κ, v, s, 0) ∧ " +
					"    «entry»(rec(κ, v), 10 + 7 * s) = H(κ, v, s, 1) ∧ " +
					"    «entry»(rec(κ, v), 11 + 7 * s) = H(κ, v, s, 2) ∧ " +
					"    «entry»(rec(κ, v), 12 + 7 * s) = H(κ, v, s, 3) ∧ " +
					"    «entry»(rec(κ, v), 13 + 7 * s) = H(κ, v, s, 4) ∧ " +
					"    «entry»(rec(κ, v), 14 + 7 * s) = H(κ, v, s, 5) ∧ " +
					"    «entry»(rec(κ, v), 15 + 7 * s) = H(κ, v, s, 6))",
			},
			Derive(func(b *Argument) {
				κ := b.FixAs[Nat]("κ")
				v := b.FixAs[Nat]("v")
				inside := b.Assume()
				key := b.Have(
					"κ is a key of V",
					"κ ∈ image(q, V)",
					By(Normalized, inside, set_image.FunInImage.At(q, V, v)))
				member := b.Have(
					"v is a vertex of the cluster of κ",
					"v ∈ «members»(κ)",
					By(inside))
				totals := b.Have(
					"the totals of ports to other keys fit",
					"∀R:(num → bool). (∀k:num. R(k) ⇒ k ≠ κ) ⇒ T(κ, «ports»(R), v) < 2 ^ w",
					Derive(func(c *Argument) {
						R := c.FixAs[Fun[Nat, Bool]]("R")
						others := c.Assume()
						total := c.Have(
							"a total is at most the weight of the cluster",
							"T(κ, «ports»(R), v) ≤ sum(«members»(κ), «ports»(R))",
							By(key, member, summed.At(κ, c.TermAs[Fun[Nat, Nat]]("«ports»(R)"), v)))
						bound := c.Conjuncts(
							GroupPremises(portMap, named, others, LeavingBound.At(V, σ, p, q, R, M, κ)),
							"the ports to such keys are some of the leaving darts",
							"which are at most 4M")
						c.Show(
							"so below 2^w",
							ByArith(total, bound[0], bound[1], room))
					}))
				leavingFits := b.Have(
					"the leaving darts fit",
					"card(«leaving»(κ)) < 2 ^ w",
					ByArith(
						room,
						b.Have(
							"they are at most 4M",
							"card(«leaving»(κ)) ≤ 4 * M",
							By(portMap, named, LeavingBound.At(V, σ, p, q, b.TermAs[Fun[Nat, Bool]]("λk:num. k ≠ κ"), M, κ)))))
				own := b.Conjuncts(
					GroupPremises(key, keyBounds.At(κ)),
					"κ is below M",
					"its load fits",
					"its merged key is below M")
				mergedFits := b.Have(
					"the merged key of κ fits",
					"f(κ) < 2 ^ w",
					ByArith(own[2], room))
				totalFits := b.Have(
					"the total of the leaving ports fits",
					"T(κ, «ports»(λk:num. k ≠ κ), v) < 2 ^ w",
					By(totals.At(b.TermAs[Fun[Nat, Bool]]("λk:num. k ≠ κ"))))
				headers := b.Have(
					"every header field fits",
					"∀j:num. j < 9 ⇒ A(κ, v, j) < 2 ^ w",
					Derive(func(c *Argument) {
						c.FixAs[Nat]("j")
						c.Assume()
						field := c.Have(
							"a field of the label fits",
							"«entry»(Z(κ, v), j) < 2 ^ w",
							By(EntryBelow.At(w, c.TermAs[Nat]("Z(κ, v)"), c.TermAs[Nat]("j"))))
						c.Do(aDef.Rw())
						c.Show(
							"whichever field it is",
							By(field, totalFits, leavingFits, own[1], mergedFits))
					}))
				counts := b.Conjuncts(
					GroupPremises(portMap, LeavingCounts.At(V, σ, q, κ)),
					"none end below 0",
					"ending below k + 1 adds ending at k",
					"no more than all leaving darts",
					"those ending at j ≠ κ are the multiplicity from κ to j",
					"those ending below j, summed key by key",
					"all of them, summed key by key")
				slots := b.Conjuncts(
					GroupPremises(key, slotted.At(κ)),
					"with no leaving dart the slot keys are 0",
					"the slot keys rank the leaving darts",
					"a candidate slot holds the merged key",
					"with none the key stays")
				places := b.Have(
					"every slot field fits",
					"∀s t:num. s < 1024 ∧ t < 7 ⇒ H(κ, v, s, t) < 2 ^ w",
					Derive(func(c *Argument) {
						s := c.FixAs[Nat]("s")
						c.FixAs[Nat]("t")
						slot := c.Assume()
						slotKey := c.TermAs[Nat]("K(κ, s)")
						below := c.Have(
							"the darts below the slot key fit",
							"card(«ending below»(κ, K(κ, s))) < 2 ^ w",
							ByArith(counts[2].At(slotKey), leavingFits))
						at := c.Have(
							"the darts at the slot key fit",
							"card(«ending at»(κ, K(κ, s))) < 2 ^ w",
							ByArith(counts[1].At(slotKey), counts[2].At(c.TermAs[Nat]("K(κ, s) + 1")), leavingFits))
						belowTotal := c.Have(
							"the total of the leaving ports below it fits",
							"T(κ, «ports»(λk:num. k ≠ κ ∧ k < K(κ, s)), v) < 2 ^ w",
							By(totals.At(c.TermAs[Fun[Nat, Bool]]("λk:num. k ≠ κ ∧ k < K(κ, s)"))))
						atTotal := c.Have(
							"the total of the leaving ports at it fits",
							"T(κ, «ports»(λk:num. k ≠ κ ∧ k = K(κ, s)), v) < 2 ^ w",
							By(totals.At(c.TermAs[Fun[Nat, Bool]]("λk:num. k ≠ κ ∧ k = K(κ, s)"))))
						slotFits := c.Have(
							"the slot key, its load and its merged key fit",
							"K(κ, s) < 2 ^ w ∧ "+
								"COND(0 < card(«leaving»(κ)), «load»(K(κ, s)), 0) < 2 ^ w ∧ "+
								"COND(0 < card(«leaving»(κ)), f(K(κ, s)), 0) < 2 ^ w",
							Derive(func(d *Argument) {
								d.Cases(d.TermAs[Bool]("card(«leaving»(κ)) = 0"))
								d.When(
									"with no leaving dart all three are 0",
									func(e *Argument, none Fact) {
										e.Show(
											"0 fits",
											By(none, slots[0].At(s), positive, nat_order.LessThanIrrefl))
									})
								d.Otherwise(
									"with some, the slot key is a key of V",
									func(e *Argument, some Fact) {
										leaves := e.Have(
											"some dart leaves",
											"0 < card(«leaving»(κ))",
											ByArith(some))
										values := e.Conjuncts(
											GroupPremises(
												e.Have(
													"the slot key is a key of V",
													"K(κ, s) ∈ image(q, V)",
													By(slot, leaves, slots[1].At(s))),
												keyBounds.At(slotKey)),
											"the slot key is below M",
											"its load fits",
											"its merged key is below M")
										keyFits := e.Have(
											"the slot key fits",
											"K(κ, s) < 2 ^ w",
											ByArith(values[0], room))
										mergedKeyFits := e.Have(
											"its merged key fits",
											"f(K(κ, s)) < 2 ^ w",
											ByArith(values[2], room))
										e.Show(
											"each fits",
											By(leaves, values[1], keyFits, mergedKeyFits))
									})
							}))
						c.Do(hDef.Rw())
						c.Show(
							"whichever field it is",
							ByArith(slotFits, belowTotal, below, atTotal, at))
					}))
				b.Do(recDef.Rw())
				b.Show(
					"SlotRecord packs the fields",
					By(GroupPremises(headers, places, At(SlotRecord, w, b.Term("A(κ, v)"), b.Term("H(κ, v)")))))
			}))
		header := a.Have(
			"the record of a vertex holds its cluster's label, totals, counts, load and merged key",
			Statement{
				Binders:    "∀v κ:num.",
				Hypotheses: []string{"v ∈ V ∧ q(v) = κ"},
				Conclusion: "rem(y(v), 2 ^ (5 * w)) = Z(κ, v) ∧ " +
					"«entry»(y(v), 5) = T(κ, «ports»(λk:num. k ≠ κ), v) ∧ " +
					"«entry»(y(v), 6) = card(«leaving»(κ)) ∧ " +
					"«entry»(y(v), 7) = «load»(κ) ∧ " +
					"«entry»(y(v), 8) = f(κ)",
			},
			Derive(func(b *Argument) {
				v := b.FixAs[Nat]("v")
				κ := b.FixAs[Nat]("κ")
				inside := b.Assume()
				record := b.Conjuncts(
					GroupPremises(inside, packed.At(κ, v)),
					"the record fits",
					"its header fields",
					"its slot fields")
				same := b.Have(
					"y(v) is the record of v at its key",
					"y(v) = rec(κ, v)",
					By(inside, yDef))
				label := b.Conjuncts(
					GroupPremises(
						b.Have(
							"κ is a key of V",
							"κ ∈ image(q, V)",
							By(Normalized, inside, set_image.FunInImage.At(q, V, v))),
						b.Have(
							"v is a vertex of the cluster of κ",
							"v ∈ «members»(κ)",
							By(inside)),
						labelled.At(κ, v)),
					"the label is below (2^w)^5",
					"its size field",
					"it passes the tree test")
				five := b.Have(
					"2^(5w) is 2^(w·5)",
					"2 ^ (5 * w) = 2 ^ (w * 5)",
					By(Normalized, nat_arith.MulSym.At(b.TermAs[Nat]("5"), w)))
				residue := b.TermAs[Nat]("rem(y(v), 2 ^ (w * 5))")
				fields := b.Have(
					"the residue mod 2^(5w) has the label's five fields",
					"∀j:num. j < 5 ⇒ «entry»(rem(y(v), 2 ^ (w * 5)), j) = «entry»(Z(κ, v), j)",
					Derive(func(c *Argument) {
						j := c.FixAs[Nat]("j")
						low := c.Assume()
						inHeader := c.Have(
							"a field of the label is a header field",
							"j < 9",
							ByArith(low))
						c.Show(
							"field j of the record is field j of the label",
							By(
								low,
								same,
								aDef,
								record[1].At(j),
								inHeader,
								nat_div_mod.DigitMod.At(c.TermAs[Nat]("2 ^ w"), c.TermAs[Nat]("5"), c.TermAs[Nat]("y(v)"), j),
								nat_arith.PowPow.At(c.TermAs[Nat]("2"), w, c.TermAs[Nat]("5"))))
					}))
				tree := b.Have(
					"the residue is the label",
					"rem(y(v), 2 ^ (w * 5)) = Z(κ, v)",
					By(
						fields,
						b.Have(
							"the residue lies below 2^(5w)",
							"rem(y(v), 2 ^ (w * 5)) < 2 ^ (w * 5)",
							By(nat_div_mod.ModPowTwoLess.At(b.TermAs[Nat]("w * 5"), b.TermAs[Nat]("y(v)")))),
						b.Have(
							"so does the label",
							"Z(κ, v) < 2 ^ (w * 5)",
							By(label[0], nat_arith.PowPow.At(b.TermAs[Nat]("2"), w, b.TermAs[Nat]("5")))),
						nat_arith.PowPow.At(b.TermAs[Nat]("2"), w, b.TermAs[Nat]("5")),
						nat_div_mod.DigitsDetermine.At(
							b.TermAs[Nat]("2 ^ w"), b.TermAs[Nat]("5"), residue, b.TermAs[Nat]("Z(κ, v)"))))
				headerFields := b.Have(
					"fields 5 to 8 are header fields",
					"5 < 9 ∧ 6 < 9 ∧ 7 < 9 ∧ 8 < 9",
					ByArith())
				values := b.Have(
					"A holds the total, the leaving darts, the load and the merged key in fields 5 to 8",
					"A(κ, v, 5) = T(κ, «ports»(λk:num. k ≠ κ), v) ∧ "+
						"A(κ, v, 6) = card(«leaving»(κ)) ∧ "+
						"A(κ, v, 7) = «load»(κ) ∧ "+
						"A(κ, v, 8) = f(κ)",
					Derive(func(c *Argument) {
						c.Do(aDef.Rw())
						c.Show(
							"the numerals decide the cases",
							ByArith())
					}))
				b.Show(
					"field by field",
					By(
						tree,
						five,
						headerFields,
						same,
						values,
						record[1].At(b.TermAs[Nat]("5")),
						record[1].At(b.TermAs[Nat]("6")),
						record[1].At(b.TermAs[Nat]("7")),
						record[1].At(b.TermAs[Nat]("8"))))
			}))
		slots := a.Have(
			"the record of a vertex holds each slot's key, totals, counts, load and merged key",
			Statement{
				Binders:    "∀s v κ:num.",
				Hypotheses: []string{"s < 1024 ∧ v ∈ V ∧ q(v) = κ"},
				Conclusion: "«entry»(y(v), 9 + 7 * s) = K(κ, s) ∧ " +
					"«entry»(y(v), 10 + 7 * s) = T(κ, «ports»(λk:num. k ≠ κ ∧ k < K(κ, s)), v) ∧ " +
					"«entry»(y(v), 11 + 7 * s) = card(«ending below»(κ, K(κ, s))) ∧ " +
					"«entry»(y(v), 12 + 7 * s) = T(κ, «ports»(λk:num. k ≠ κ ∧ k = K(κ, s)), v) ∧ " +
					"«entry»(y(v), 13 + 7 * s) = card(«ending at»(κ, K(κ, s))) ∧ " +
					"«entry»(y(v), 14 + 7 * s) = COND(0 < card(«leaving»(κ)), «load»(K(κ, s)), 0) ∧ " +
					"«entry»(y(v), 15 + 7 * s) = COND(0 < card(«leaving»(κ)), f(K(κ, s)), 0)",
			},
			Derive(func(b *Argument) {
				s := b.FixAs[Nat]("s")
				v := b.FixAs[Nat]("v")
				κ := b.FixAs[Nat]("κ")
				inside := b.Assume()
				record := b.Conjuncts(
					GroupPremises(inside, packed.At(κ, v)),
					"the record fits",
					"its header fields",
					"its slot fields")
				same := b.Have(
					"y(v) is the record of v at its key",
					"y(v) = rec(κ, v)",
					By(inside, yDef))
				values := b.Have(
					"H holds the slot key, its totals and counts, its load and its merged key in places 0 to 6",
					"H(κ, v, s, 0) = K(κ, s) ∧ "+
						"H(κ, v, s, 1) = T(κ, «ports»(λk:num. k ≠ κ ∧ k < K(κ, s)), v) ∧ "+
						"H(κ, v, s, 2) = card(«ending below»(κ, K(κ, s))) ∧ "+
						"H(κ, v, s, 3) = T(κ, «ports»(λk:num. k ≠ κ ∧ k = K(κ, s)), v) ∧ "+
						"H(κ, v, s, 4) = card(«ending at»(κ, K(κ, s))) ∧ "+
						"H(κ, v, s, 5) = COND(0 < card(«leaving»(κ)), «load»(K(κ, s)), 0) ∧ "+
						"H(κ, v, s, 6) = COND(0 < card(«leaving»(κ)), f(K(κ, s)), 0)",
					Derive(func(c *Argument) {
						c.Do(hDef.Rw())
						c.Show(
							"the numerals decide the cases",
							ByArith())
					}))
				b.Show(
					"the seven places of slot s",
					By(inside, same, values, record[2].At(s)))
			}))
		a.Take(y)
		u := a.FixAs[Nat]("u")
		vertex := a.Assume()
		key := a.Have(
			"q(u) is a key of V",
			"q(u) ∈ image(q, V)",
			By(vertex, set_image.FunInImage.At(q, V, u)))
		member := a.Have(
			"u is a vertex of its cluster",
			"u ∈ V ∧ q(u) = q(u)",
			By(vertex))
		label := a.Conjuncts(
			GroupPremises(key, member, labelled.At(q.Apply(u), u)),
			"the label of u is below (2^w)^5",
			"its size field",
			"it passes the tree test")
		totals := a.Have(
			"the totals on the cluster of u add up the tree",
			Statement{
				Binders:    "∀W:(num → num). ∀v:num.",
				Hypotheses: []string{"v ∈ «members»(q(u))"},
				Conclusion: "T(q(u), W, v) = " +
					"W(v) + " +
					"sum({i:num | i < 4}, " +
					"    λi:num. COND(«cluster child»(Z(q(u)), q(u), v, i), T(q(u), W, «far»(v, i)), 0))",
			},
			Derive(func(b *Argument) {
				W := b.FixAs[Fun[Nat, Nat]]("W")
				v := b.FixAs[Nat]("v")
				inside := b.Assume()
				b.Show(
					"ClusterSums' totals at the key of u",
					By(key, inside, summed.At(q.Apply(u), W, v)))
			}))
		rooted := a.Have(
			"a vertex of depth 0 holds the whole weight",
			Statement{
				Binders:    "∀W:(num → num). ∀v:num.",
				Hypotheses: []string{"v ∈ «members»(q(u))", "«level»(Z(q(u), v)) = 0"},
				Conclusion: "T(q(u), W, v) = sum(«members»(q(u)), W)",
			},
			Derive(func(b *Argument) {
				W := b.FixAs[Fun[Nat, Nat]]("W")
				v := b.FixAs[Nat]("v")
				inside := b.Assume()
				b.Show(
					"ClusterSums' root at the key of u",
					By(key, inside, summed.At(q.Apply(u), W, v)))
			}))
		slotKeys := a.Conjuncts(
			GroupPremises(key, slotted.At(q.Apply(u))),
			"with no leaving dart the slot keys are 0",
			"the slot keys rank the leaving darts",
			"a candidate slot holds the merged key",
			"with none the key stays")
		a.Show(
			"the record of u fits, and the true records pass the round test",
			SplitConj(
				Case(
					"it fits in 7177 fields",
					By(member, yDef, packed.At(q.Apply(u), u), nat_arith.MulSym.At(a.TermAs[Nat]("7177"), w))),
				Case(
					"it passes",
					By(
						portMap,
						vertex,
						label[1],
						label[2],
						totals,
						rooted,
						slotKeys[0],
						slotKeys[1],
						slotKeys[2],
						slotKeys[3],
						header,
						slots,
						TrueRecordsPass.At(V, σ, p, q, f, y, Z, K, T, Q, w, u)))))
	}),
})}
