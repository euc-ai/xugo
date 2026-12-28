package quantile_separator

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/certified_separator/certified_separator"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/port_map"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

// QuantileSlotKeys — the slot keys of the cluster of key κ: with D darts
// leaving it, slot s < 1024 holds the key at rank ⌊s·D/1024⌋ among them ordered
// by key (RankStep; all zero when D = 0), a key of V; and the merged key f(κ)
// is the least slot key that is a candidate, or κ when no slot is one. Every
// candidate of κ sits at some slot (QuantileSlots), the slot whose rank run
// holds the level, which RankStep makes the slot of that key; and a
// slot that is a candidate holds a candidate, so the least candidate, which
// the merge rule picks, is the least such slot key.
var QuantileSlotKeys = quantileSlotKeysThm{family.Add(registry.ProofEntry{
	Name: "QuantileSlotKeys",
	Key:  "prop_9c6f51357f1fb396",
	Build: family.Theorem(Statement{
		Binders: "∀V:set(num). ∀σ:(prod(num, num) → prod(num, num)). ∀q f:(num → num). ∀Q M κ:num.",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"∀v:num. v ∈ V ⇒ q(v) < M",
			"port_merge(V, σ, q, Q, f)",
			"κ ∈ image(q, V)",
		},
		Conclusion: "∃k:(num → num). " +
			"    (∀s:num. card(«leaving»(κ)) = 0 ⇒ k(s) = 0) ∧ " +
			"    (∀s:num. " +
			"        s < 1024 ∧ 0 < card(«leaving»(κ)) ⇒ " +
			"        k(s) ∈ image(q, V) ∧ " +
			"        1024 * card(«ending below»(κ, k(s))) ≤ s * card(«leaving»(κ)) ∧ " +
			"        s * card(«leaving»(κ)) < " +
			"        1024 * (card(«ending below»(κ, k(s))) + card(«ending at»(κ, k(s))))) ∧ " +
			"    ((∃s:num. «slot cand»(k, s)) ⇒ " +
			"        (∃s:num. «slot cand»(k, s) ∧ f(κ) = k(s)) ∧ " +
			"        (∀s:num. «slot cand»(k, s) ⇒ f(κ) ≤ k(s))) ∧ " +
			"    (¬(∃s:num. «slot cand»(k, s)) ⇒ f(κ) = κ)",
		Abbrev: Abbrev{
			{Name: "slot cand", Text: "λk:(num → num). λs:num. " +
				"    s < 1024 ∧ " +
				"    0 < card(«leaving»(κ)) ∧ " +
				"    f(k(s)) = k(s) ∧ " +
				"    («load»(κ) < «load»(k(s)) ∨ («load»(κ) = «load»(k(s)) ∧ k(s) < κ)) ∧ " +
				"    «load»(κ) < 1024 * Q * card(«ending at»(κ, k(s)))"},
			{Name: "rank", Text: "λt k:num. " +
				"    1024 * card(«ending below»(κ, k)) ≤ t ∧ " +
				"    t < 1024 * (card(«ending below»(κ, k)) + card(«ending at»(κ, k)))"},
			{Name: "merge candidates", Text: "port_candidates(V, σ, q, Q, f, κ)"},
		},
	}, func(
		a *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
		q, f *Arrow[Nat, Nat],
		Q, M, κ *Expr[Nat],
		portMap, keysBelow, isMerge, key Fact,
	) {
		counts := a.Conjuncts(
			GroupPremises(portMap, LeavingCounts.At(V, σ, q, κ)),
			"none end below 0",
			"ending below k + 1 adds ending at k",
			"no more than all leaving darts",
			"those ending at j ≠ κ are the multiplicity from κ to j",
			"those ending below j, summed key by key",
			"all of them, summed key by key")
		farEnd := a.Have(
			"the far end of a dart is a vertex",
			"∀d:prod(num, num). d ∈ port_darts(V) ⇒ fst(σ(d)) ∈ V",
			By(portMap, port_map.PortMapOnDef, port_map.PortDartMember))
		allBelow := a.Have(
			"every leaving dart ends below M, as every key is below M",
			"«ending below»(κ, M) = «leaving»(κ)",
			BySets(keysBelow, farEnd))
		ranked := a.Have(
			"each slot has a key at its level, zero when no dart leaves",
			"∀s:num. ∃k:num. "+
				"    (card(«leaving»(κ)) = 0 ⇒ k = 0) ∧ "+
				"    (s < 1024 ∧ 0 < card(«leaving»(κ)) ⇒ «rank»(s * card(«leaving»(κ)), k))",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("s")
				b.Cases(b.TermAs[Bool]("s < 1024 ∧ 0 < card(«leaving»(κ))"))
				b.When(
					"the level s·D lies below 1024·D, in the run of one key",
					func(c *Argument, level Fact) {
						below := c.Have(
							"s·D is below 1024 times the darts ending below M",
							"s * card(«leaving»(κ)) < 1024 * card(«ending below»(κ, M))",
							ByArith(allBelow, level))
						k, rank := c.UnpackAs[Nat](c.Have(
							"RankStep at the counts by key",
							"∃k:num. «rank»(s * card(«leaving»(κ)), k)",
							By(
								counts[0],
								counts[1],
								below,
								RankStep.At(
									c.TermAs[Fun[Nat, Nat]]("λk:num. card(«ending below»(κ, k))"),
									c.TermAs[Fun[Nat, Nat]]("λk:num. card(«ending at»(κ, k))"),
									c.TermAs[Nat]("1024"),
									c.TermAs[Nat]("s * card(«leaving»(κ))"),
									M))))
						c.Take(k)
						c.Show(
							"that key",
							SplitConj(
								Case(
									"some dart leaves",
									ByArith(level)),
								Case(
									"its run holds the level",
									By(rank))))
					})
				b.Otherwise(
					"take 0",
					func(c *Argument, out Fact) {
						c.Take(c.TermAs[Nat]("0"))
						c.Show(
							"nothing is asked of the slot",
							By(out))
					})
			}))
		k, slots := a.ObtainAs[Fun[Nat, Nat]](
			"the slot keys",
			"∃k:(num → num). ∀s:num. "+
				"    (card(«leaving»(κ)) = 0 ⇒ k(s) = 0) ∧ "+
				"    (s < 1024 ∧ 0 < card(«leaving»(κ)) ⇒ «rank»(s * card(«leaving»(κ)), k(s)))",
			By(ranked))
		reached := a.Have(
			"a key some leaving dart ends at is another key of V",
			"∀j:num. 0 < card(«ending at»(κ, j)) ⇒ j ∈ image(q, V) ∧ j ≠ κ",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("j")
				some := b.Assume()
				nonempty := b.Have(
					"some dart ends at j",
					"«ending at»(κ, j) ≠ ∅",
					By(some, cardinality.CardClauses, nat_order.LessThanIrrefl))
				_, dart := b.UnpackAs[Prod[Nat, Nat]](b.Have(
					"take one",
					"∃d:prod(num, num). d ∈ «ending at»(κ, j)",
					By(nonempty, set_basic.MemberNotEmpty)))
				b.Show(
					"its far end is a vertex of key j",
					BySets(farEnd, dart, set_image.FunInImage))
			}))
		unique := a.Have(
			"a level lies in the run of one key only, the slot's",
			"∀s j:num. s < 1024 ∧ 0 < card(«leaving»(κ)) ∧ «rank»(s * card(«leaving»(κ)), j) ⇒ k(s) = j",
			Derive(func(b *Argument) {
				s := b.FixAs[Nat]("s")
				j := b.FixAs[Nat]("j")
				given := b.Assume()
				own := b.Have(
					"the slot key's run holds the level",
					"«rank»(s * card(«leaving»(κ)), k(s))",
					By(given, slots.At(s)))
				guard := b.Have(
					"the level lies below 1024 times the darts ending below j + 1",
					"s * card(«leaving»(κ)) < 1024 * card(«ending below»(κ, j + 1))",
					ByArith(given, counts[1].At(j)))
				oneRun := b.Have(
					"RankStep at the counts by key: the level lies in one run only",
					"∃!k:num. «rank»(s * card(«leaving»(κ)), k)",
					By(
						guard,
						counts[0],
						counts[1],
						RankStep.At(
							b.TermAs[Fun[Nat, Nat]]("λk:num. card(«ending below»(κ, k))"),
							b.TermAs[Fun[Nat, Nat]]("λk:num. card(«ending at»(κ, k))"),
							b.TermAs[Nat]("1024"),
							b.TermAs[Nat]("s * card(«leaving»(κ))"),
							b.TermAs[Nat]("j + 1"))))
				_, only := b.ObtainAs[Nat](
					"the key whose run holds the level",
					"∃k:num. «rank»(s * card(«leaving»(κ)), k) ∧ (∀l:num. «rank»(s * card(«leaving»(κ)), l) ⇒ l = k)",
					By(oneRun))
				unique := b.Conjuncts(
					only,
					"its run starts at or below the level",
					"and ends above it",
					"and no other key's run holds it")
				b.Show(
					"the slot key and j are that key",
					By(unique[2].At(b.TermAs[Nat]("k(s)")), unique[2].At(j), own, given))
			}))
		toSlot := a.Have(
			"every candidate sits at a slot that is a candidate",
			"∀j:num. j ∈ «merge candidates» ⇒ ∃s:num. «slot cand»(k, s) ∧ k(s) = j",
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				chosen := b.Assume()
				cand := b.Have(
					"what a candidate is",
					"j ∈ image(q, V) ∧ "+
						"f(j) = j ∧ "+
						"(«load»(κ) < «load»(j) ∨ («load»(κ) = «load»(j) ∧ j < κ)) ∧ "+
						"«load»(κ) < 1024 * Q * port_multiplicity(V, σ, q, κ, j) ∧ "+
						"j ≠ κ",
					BySets(b.Simplified(chosen, Fwd(certified_separator.PortCandidatesDef)), nat_order.LessThanIrrefl))
				parts := b.Conjuncts(
					cand,
					"j is a key",
					"f fixes j",
					"j is loaded at least as much",
					"κ sends j many darts",
					"j is another key")
				s, level := b.UnpackAs[Nat](b.Have(
					"QuantileSlots puts j at a slot",
					"∃s:num. s < 1024 ∧ «rank»(s * card(«leaving»(κ)), j)",
					By(portMap, parts[3], parts[4], QuantileSlots.At(V, σ, q, Q, κ, j))))
				many := b.Have(
					"κ sends j some darts",
					"0 < port_multiplicity(V, σ, q, κ, j)",
					ByArith(parts[3]))
				some := b.Have(
					"so some dart leaves",
					"0 < card(«leaving»(κ))",
					ByArith(many, parts[4], counts[3].At(j), counts[1].At(j), counts[2].At(b.TermAs[Nat]("j + 1"))))
				at := b.Have(
					"the slot's key is j",
					"k(s) = j",
					By(unique.At(s, j), some, level))
				b.Take(s)
				b.Show(
					"the slot holds the candidate j",
					By(counts[3].At(j), parts[4], some, at, level, cand))
			}))
		fromSlot := a.Have(
			"a slot that is a candidate holds a candidate",
			"∀s:num. «slot cand»(k, s) ⇒ k(s) ∈ «merge candidates»",
			Derive(func(b *Argument) {
				s := b.FixAs[Nat]("s")
				slot := b.Assume()
				rank := b.Have(
					"its key's run holds its level",
					"«rank»(s * card(«leaving»(κ)), k(s))",
					By(slot, slots.At(s)))
				some := b.Have(
					"so some dart ends at its key",
					"0 < card(«ending at»(κ, k(s)))",
					ByArith(rank))
				other := b.Have(
					"its key is another key of V",
					"k(s) ∈ image(q, V) ∧ k(s) ≠ κ",
					By(some, reached.At(b.TermAs[Nat]("k(s)"))))
				darts := b.Have(
					"the darts ending at it are the multiplicity from κ",
					"card(«ending at»(κ, k(s))) = port_multiplicity(V, σ, q, κ, k(s))",
					By(other, counts[3].At(b.TermAs[Nat]("k(s)"))))
				b.Show(
					"and a candidate of κ",
					Simp(Fwd(certified_separator.PortCandidatesDef)),
					By(slot, other, darts))
			}))
		merge := a.Unfolded(isMerge, certified_separator.PortMergeDef)
		least := a.Have(
			"with candidates, f(κ) is the least of them",
			"«merge candidates» ≠ ∅ ⇒ f(κ) ∈ «merge candidates» ∧ (∀h:num. h ∈ «merge candidates» ⇒ f(κ) ≤ h)",
			Derive(func(b *Argument) {
				nonempty := b.Assume()
				exists := b.Have(
					"the candidates have a least element",
					"∃j:num. j ∈ «merge candidates» ∧ (∀h:num. h ∈ «merge candidates» ⇒ j ≤ h)",
					By(nonempty, set_basic.MemberNotEmpty, nat_order.WellOrdering, nat_order.NotLessThan))
				b.Show(
					"the merge rule picks it",
					By(HilbertDenoted, merge.At(κ), exists, key, nonempty))
			}))
		a.Take(k)
		a.Show(
			"the slot keys and the merged key",
			SplitConjAll(
				Case(
					"all zero when no dart leaves",
					a.ForEach(func(s *Expr[Nat]) Action {
						return By(slots.At(s))
					})),
				Case(
					"a key of V at each slot's level",
					Derive(func(b *Argument) {
						s := b.FixAs[Nat]("s")
						level := b.Assume()
						rank := b.Have(
							"its run holds the level",
							"«rank»(s * card(«leaving»(κ)), k(s))",
							By(level, slots.At(s)))
						some := b.Have(
							"some dart ends at its key",
							"0 < card(«ending at»(κ, k(s)))",
							ByArith(rank))
						b.Show(
							"so its key is a key of V",
							By(rank, some, reached.At(b.TermAs[Nat]("k(s)"))))
					})),
				Case(
					"with a candidate slot, f(κ) is the least candidate slot key",
					Derive(func(b *Argument) {
						s, slot := b.UnpackAs[Nat](b.Assume())
						held := b.Have(
							"its key is a candidate",
							"k(s) ∈ «merge candidates»",
							By(slot, fromSlot.At(s)))
						nonempty := b.Have(
							"so κ has a candidate",
							"«merge candidates» ≠ ∅",
							BySets(held))
						picked := b.Conjuncts(
							b.Have(
								"so f(κ) is the least candidate",
								"f(κ) ∈ «merge candidates» ∧ (∀h:num. h ∈ «merge candidates» ⇒ f(κ) ≤ h)",
								By(nonempty, least)),
							"f(κ) is a candidate",
							"and the least")
						b.Show(
							"its slot, and below every candidate slot",
							SplitConj(
								Case(
									"f(κ) sits at a candidate slot",
									By(picked[0], toSlot.At(f.Apply(κ)))),
								Case(
									"no candidate slot key is smaller",
									By(fromSlot, picked[1]))))
					})),
				Case(
					"with no candidate slot, κ has no candidate and stays",
					Derive(func(b *Argument) {
						none := b.Assume()
						empty := b.Have(
							"κ has no candidate",
							"«merge candidates» = ∅",
							Derive(func(c *Argument) {
								some := c.SupposeNot()
								j, held := c.UnpackAs[Nat](c.Have(
									"take one",
									"∃j:num. j ∈ «merge candidates»",
									By(some, set_basic.MemberNotEmpty)))
								c.Show(
									"it sits at a candidate slot",
									By(none, held, toSlot.At(j)))
							}))
						b.Show(
							"the merge rule keeps κ",
							By(merge.At(κ), empty))
					}))))
	}),
})}
