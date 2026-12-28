package quantile_separator

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/port_map"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_product"
	"github.com/euc-ai/xugo/library/registry"
)

// SlotRank — where darts leave a cluster, slot s of a passing record holds
// the key k_s at which the leaving darts, ordered by the key they end at,
// reach rank s·D/1024 for D the number of leaving darts: the darts ending
// below k_s are at most that many and those ending at most k_s more. The
// round test checks the rank condition on the slot's count fields, and these
// are the true counts (ClusterLeavingCounts).
var SlotRank = slotRankThm{family.Add(registry.ProofEntry{
	Name: "SlotRank",
	Key:  "prop_d5ec6d31a0cdae52",
	Build: family.Theorem(Statement{
		Binders: "∀V:set(num). ∀σ:(prod(num, num) → prod(num, num)). ∀p q y:(num → num). ∀Q w u s:num.",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"injective_on(V, p)",
			"port_clusters(V, σ, q)",
			"u ∈ V",
			"∀v:num. v ∈ «C» ⇒ «round check»(q, y, v)",
			"s < 1024",
			"0 < card(«leaving»(q(u)))",
		},
		Conclusion: "1024 * card(«ending below»(q(u), «slot key»(s))) ≤ s * card(«leaving»(q(u))) ∧ " +
			"s * card(«leaving»(q(u))) < " +
			"1024 * (card(«ending below»(q(u), «slot key»(s))) + card(«ending at»(q(u), «slot key»(s))))",
	}, func(
		a *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
		p, q, y *Arrow[Nat, Nat],
		Q, w, u, s *Expr[Nat],
		portMap, distinct, clustered, inV, passes, slot, leaves Fact,
	) {
		inC := a.Have(
			"u lies in its own cluster",
			"u ∈ «C»",
			By(inV))
		counts := a.Have(
			"at u the fields 6, 11 + 7s and 13 + 7s are the leaving darts and the slot's counts",
			"«entry»(y(u), 6) = card(«leaving»(q(u))) ∧ "+
				"«entry»(y(u), 11 + 7 * s) = card(«ending below»(q(u), «slot key»(s))) ∧ "+
				"«entry»(y(u), 13 + 7 * s) = card(«ending at»(q(u), «slot key»(s)))",
			By(
				portMap,
				distinct,
				clustered,
				inV,
				passes,
				inC,
				slot,
				ClusterLeavingCounts.At(V, σ, p, q, y, Q, w, u)))
		positive := a.Have(
			"so darts leave by the record's own count",
			"0 < «entry»(y(u), 6)",
			By(counts, leaves))
		slotU := slotParts(a, roundParts(a, passes, u, inC), s, slot)
		rank := a.Have(
			"the round test checks the slot's rank on its count fields",
			"1024 * «entry»(y(u), 11 + 7 * s) ≤ s * «entry»(y(u), 6) ∧ "+
				"s * «entry»(y(u), 6) < 1024 * («entry»(y(u), 11 + 7 * s) + «entry»(y(u), 13 + 7 * s))",
			By(slotU[9], positive))
		a.Show(
			"the count fields are the true counts",
			By(rank, counts))
	}),
})}

// SlotFarRecord — where darts leave a cluster, slot s of a passing record reads
// a record of the cluster of its key k_s: some vertex v with key k_s, not the
// cluster's own, has as load and merged key the slot's fields 14 + 7s and
// 15 + 7s. The slot's rank leaves a dart from the cluster to k_s (SlotRank);
// the round test at its tail reads both fields off the record behind it, and
// both are the same across the cluster (RecordConstants).
var SlotFarRecord = slotFarRecordThm{family.Add(registry.ProofEntry{
	Name: "SlotFarRecord",
	Key:  "prop_ed520383c03c5fea",
	Build: family.Theorem(Statement{
		Binders: "∀V:set(num). ∀σ:(prod(num, num) → prod(num, num)). ∀p q y:(num → num). ∀Q w u s:num.",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"injective_on(V, p)",
			"port_clusters(V, σ, q)",
			"u ∈ V",
			"∀v:num. v ∈ «C» ⇒ «round check»(q, y, v)",
			"s < 1024",
			"0 < card(«leaving»(q(u)))",
		},
		Conclusion: "∃v:num. " +
			"    v ∈ V ∧ " +
			"    q(v) = «slot key»(s) ∧ " +
			"    q(v) ≠ q(u) ∧ " +
			"    «entry»(y(v), 7) = «entry»(y(u), 14 + 7 * s) ∧ " +
			"    «entry»(y(v), 8) = «entry»(y(u), 15 + 7 * s)",
	}, func(
		a *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
		p, q, y *Arrow[Nat, Nat],
		Q, w, u, s *Expr[Nat],
		portMap, distinct, clustered, inV, passes, slot, leaves Fact,
	) {
		toKey := a.TermAs[Set[Prod[Nat, Nat]]]("«ending at»(q(u), «slot key»(s))")
		rank := a.Have(
			"the slot's rank among the leaving darts",
			"1024 * card(«ending below»(q(u), «slot key»(s))) ≤ s * card(«leaving»(q(u))) ∧ "+
				"s * card(«leaving»(q(u))) < "+
				"1024 * (card(«ending below»(q(u), «slot key»(s))) + card(«ending at»(q(u), «slot key»(s))))",
			By(portMap, distinct, clustered, inV, passes, slot, leaves, SlotRank.At(V, σ, p, q, y, Q, w, u, s)))
		some := a.Have(
			"so some leaving dart ends at the slot key",
			"0 < card(«ending at»(q(u), «slot key»(s)))",
			ByArith(rank))
		none := a.Have(
			"no dart would count none",
			"«ending at»(q(u), «slot key»(s)) = ∅ ⇒ card(«ending at»(q(u), «slot key»(s))) = 0",
			By(cardinality.CardClauses))
		nonEmpty := a.Have(
			"the darts to the slot key are not none",
			"«ending at»(q(u), «slot key»(s)) ≠ ∅",
			ByArith(some, none))
		d, dIn := a.ObtainAs[Prod[Nat, Nat]](
			"take a dart d from the cluster to the slot key",
			"∃d:prod(num, num). d ∈ «ending at»(q(u), «slot key»(s))",
			By(nonEmpty, set_basic.MemberNotEmpty.At(toKey)))
		v, i, isPair := a.Unpack2As[Nat, Nat](pairs.PairSurjective.At(d), "v", "i")
		dart := a.Have(
			"d is the dart (v, i)",
			"(v, i) ∈ «ending at»(q(u), «slot key»(s))",
			By(dIn, isPair))
		tail := a.Have(
			"so v lies in the cluster, i is a port, and the key behind it is the slot key",
			"v ∈ «C» ∧ i < 4 ∧ q(«far»(v, i)) ≠ q(u) ∧ q(«far»(v, i)) = «slot key»(s)",
			By(
				Normalized,
				a.Simplified(dart, Fwd(port_map.PortDartsDef), Fwd(set_product.InCrossProjections)),
				pairs.Fst,
				pairs.Snd))
		vKey := a.Have(
			"v's slot key is the cluster's",
			"«entry»(y(v), 9 + 7 * s) = «slot key»(s)",
			By(
				portMap,
				distinct,
				clustered,
				inV,
				passes,
				tail,
				slot,
				ClusterLeavingCounts.At(V, σ, p, q, y, Q, w, u)))
		slotV := slotParts(a, roundParts(a, passes, v, tail), s, slot)
		far := a.Have(
			"the round test at v reads the slot's load and merged key off the record behind port i",
			"«entry»(y(«far»(v, i)), 7) = «entry»(y(v), 14 + 7 * s) ∧ "+
				"«entry»(y(«far»(v, i)), 8) = «entry»(y(v), 15 + 7 * s)",
			By(slotV[11], tail, vKey))
		same := a.Have(
			"both fields are the same across the cluster",
			"«entry»(y(v), 14 + 7 * s) = «entry»(y(u), 14 + 7 * s) ∧ "+
				"«entry»(y(v), 15 + 7 * s) = «entry»(y(u), 15 + 7 * s)",
			By(distinct, clustered, inV, passes, tail, slot, RecordConstants.At(V, σ, p, q, y, Q, w, u)))
		farIn := a.Have(
			"the vertex behind port i lies in V",
			"«far»(v, i) ∈ V",
			By(portMap, tail, port_map.PortMapDart.At(V, σ, v, i)))
		a.Take(a.TermAs[Nat]("«far»(v, i)"))
		a.Show(
			"the vertex behind port i is the one",
			By(farIn, tail, far, same))
	}),
})}
