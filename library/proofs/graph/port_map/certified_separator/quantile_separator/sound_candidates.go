package quantile_separator

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/certified_separator/certified_separator"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

// SlotsAreCandidates — on records that pass the round test everywhere, read
// with a map f that sends each key to the merged key its records hold, the
// candidates of a cluster are exactly the keys of its candidate slots. A slot
// with leaving darts reads, off the cluster of its key, that key's load and
// image under f (SlotFarRecord, RecordLoad), and its count field is the
// multiplicity towards that key; so a candidate slot's key is a candidate.
// Conversely a candidate j sits at some slot rank (QuantileSlots), the slot
// key at that rank is j (RankStep), and the slot is a candidate.
var SlotsAreCandidates = slotsAreCandidatesThm{family.Add(registry.ProofEntry{
	Name: "SlotsAreCandidates",
	Key:  "prop_43a7bfbcdbc83b0f",
	Build: family.Theorem(Statement{
		Binders: "∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀p q y f:(num → num). " +
			"∀Q w u j:num.",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"injective_on(V, p)",
			"port_clusters(V, σ, q)",
			"∀v:num. v ∈ V ⇒ «round check»(q, y, v)",
			"∀v:num. v ∈ V ⇒ f(q(v)) = «entry»(y(v), 8)",
			"u ∈ V",
		},
		Conclusion: "j ∈ port_candidates(V, σ, q, Q, f, q(u)) ⇔ " +
			"(∃s:num. s < 1024 ∧ «cand»(s) ∧ «slot key»(s) = j)",
		Abbrev: Abbrev{
			{Name: "cand", Text: "λs:num. " +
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
		p, q, y, f *Arrow[Nat, Nat],
		Q, w, u, j *Expr[Nat],
		portMap, distinct, clustered, passes, merged, inV Fact,
	) {
		home := a.TermAs[Nat]("q(u)")
		onClusters := a.Have(
			"the records pass on every cluster",
			"∀v x:num. x ∈ {x:num | x ∈ V ∧ q(x) = q(v)} ⇒ «round check»(q, y, x)",
			By(passes))
		fields := a.Have(
			"at u the fields 6 and 7 are the leaving darts and the load",
			"«entry»(y(u), 6) = card(«leaving»(q(u))) ∧ «entry»(y(u), 7) = port_load(V, σ, q, Q, q(u))",
			By(
				portMap,
				distinct,
				clustered,
				inV,
				onClusters,
				ClusterLeavingCounts.At(V, σ, p, q, y, Q, w, u),
				RecordLoad.At(V, σ, p, q, y, Q, w, u)))
		reads := a.Have(
			"a slot with leaving darts reads its key's load, image under f and multiplicity",
			Statement{
				Binders: "∀s:num.",
				Hypotheses: []string{
					"s < 1024",
					"0 < card(«leaving»(q(u)))",
				},
				Conclusion: "«slot key»(s) ∈ image(q, V) ∧ " +
					"«slot key»(s) ≠ q(u) ∧ " +
					"«entry»(y(u), 14 + 7 * s) = port_load(V, σ, q, Q, «slot key»(s)) ∧ " +
					"«entry»(y(u), 15 + 7 * s) = f(«slot key»(s)) ∧ " +
					"«entry»(y(u), 13 + 7 * s) = port_multiplicity(V, σ, q, q(u), «slot key»(s))",
			},
			Derive(func(b *Argument) {
				s := b.FixAs[Nat]("s")
				given := b.Assume()
				v, far := b.ObtainAs[Nat](
					"the slot reads the record of a vertex v of the cluster of its key",
					"∃v:num. "+
						"    v ∈ V ∧ "+
						"    q(v) = «slot key»(s) ∧ "+
						"    q(v) ≠ q(u) ∧ "+
						"    «entry»(y(v), 7) = «entry»(y(u), 14 + 7 * s) ∧ "+
						"    «entry»(y(v), 8) = «entry»(y(u), 15 + 7 * s)",
					By(
						portMap,
						distinct,
						clustered,
						inV,
						onClusters,
						given,
						SlotFarRecord.At(V, σ, p, q, y, Q, w, u, s)))
				load := b.Have(
					"v's record holds its cluster's load",
					"«entry»(y(v), 7) = port_load(V, σ, q, Q, q(v))",
					By(portMap, distinct, clustered, far, onClusters, RecordLoad.At(V, σ, p, q, y, Q, w, v)))
				count := b.Have(
					"the slot counts the darts ending at its key",
					"«entry»(y(u), 13 + 7 * s) = card(«ending at»(q(u), «slot key»(s)))",
					By(
						portMap,
						distinct,
						clustered,
						inV,
						onClusters,
						given,
						ClusterLeavingCounts.At(V, σ, p, q, y, Q, w, u)))
				darts := b.Have(
					"the darts ending at the slot key are the darts from "+
						"the cluster to it, the key not being the cluster's",
					"«ending at»(q(u), «slot key»(s)) = "+
						"{d:prod(num, num) | d ∈ port_darts(V) ∧ q(fst(d)) = q(u) ∧ q(fst(σ(d))) = «slot key»(s)}",
					BySets(far))
				b.Show(
					"the slot's fields are the key's load, image and multiplicity",
					Simp(Fwd(certified_separator.PortMultiplicityDef)),
					By(far, load, count, darts, merged.At(v), set_image.FunInImage.At(q, V, v)))
			}))
		a.Iff()
		a.Forward(
			"a candidate sits at a slot whose key it is",
			func(b *Argument, candidate Fact) {
				terms := b.Simplified(candidate, Fwd(certified_separator.PortCandidatesDef))
				other := b.Have(
					"a candidate is not the cluster's own key",
					"j ≠ q(u)",
					ByArith(terms))
				s, ranked := b.ObtainAs[Nat](
					"j sits at some slot rank among the leaving darts",
					"∃s:num. "+
						"    s < 1024 ∧ "+
						"    1024 * card(«ending below»(q(u), j)) ≤ s * card(«leaving»(q(u))) ∧ "+
						"    s * card(«leaving»(q(u))) < "+
						"    1024 * (card(«ending below»(q(u), j)) + card(«ending at»(q(u), j)))",
					By(portMap, terms, other, QuantileSlots.At(V, σ, q, Q, home, j)))
				counts := b.Conjuncts(
					GroupPremises(portMap, LeavingCounts.At(V, σ, q, home)),
					"none end below 0",
					"ending below k + 1 adds ending at k",
					"no more than all leaving darts",
					"those ending at j ≠ κ are the multiplicity from κ to j",
					"those ending below j, summed key by key",
					"all of them, summed key by key")
				someAtJ := b.Have(
					"some dart goes towards j",
					"0 < port_multiplicity(V, σ, q, q(u), j)",
					ByArith(terms))
				leaves := b.Have(
					"so darts leave the cluster",
					"0 < card(«leaving»(q(u)))",
					ByArith(someAtJ, other, counts[3].At(j), counts[1].At(j), counts[2].At(b.TermAs[Nat]("j + 1"))))
				slotRank := b.Have(
					"the slot key of s sits at the same rank",
					"1024 * card(«ending below»(q(u), «slot key»(s))) ≤ s * card(«leaving»(q(u))) ∧ "+
						"s * card(«leaving»(q(u))) < "+
						"1024 * (card(«ending below»(q(u), «slot key»(s))) + card(«ending at»(q(u), «slot key»(s))))",
					By(
						portMap,
						distinct,
						clustered,
						inV,
						onClusters,
						ranked,
						leaves,
						SlotRank.At(V, σ, p, q, y, Q, w, u, s)))
				guard := b.Have(
					"the level lies below 1024 times the darts ending below j + 1",
					"s * card(«leaving»(q(u))) < 1024 * card(«ending below»(q(u), j + 1))",
					ByArith(ranked, counts[1].At(j)))
				oneRun := b.Have(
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
							b.TermAs[Fun[Nat, Nat]]("λk:num. card(«ending below»(q(u), k))"),
							b.TermAs[Fun[Nat, Nat]]("λk:num. card(«ending at»(q(u), k))"),
							b.TermAs[Nat]("1024"),
							b.TermAs[Nat]("s * card(«leaving»(q(u)))"),
							b.TermAs[Nat]("j + 1"))))
				_, only := b.ObtainAs[Nat](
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
				unique := b.Conjuncts(
					only,
					"its run starts at or below the level",
					"and ends above it",
					"and no other key's run holds it")
				key := b.Have(
					"so the slot key is j",
					"«slot key»(s) = j",
					By(unique[2].At(b.TermAs[Nat]("«slot key»(s)")), unique[2].At(j), slotRank, ranked))
				b.Take(s)
				b.Show(
					"the slot reads j's load, image and multiplicity, so it is a candidate",
					By(ranked, terms, fields, leaves, key, reads.At(s)))
			})
		a.Backward(
			"the key of a candidate slot is a candidate",
			func(b *Argument, slot Fact) {
				s, candidate := b.UnpackAs[Nat](slot, "s")
				leaves := b.Have(
					"darts leave the cluster",
					"0 < card(«leaving»(q(u)))",
					By(candidate, fields))
				b.Show(
					"the slot's key, load and multiplicity meet the candidate conditions",
					Simp(Fwd(certified_separator.PortCandidatesDef)),
					By(candidate, fields, leaves, reads.At(s)))
			})
	}),
})}
