package quantile_separator

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/certified_separator/certified_separator"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/port_map"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

// LeavingCounts — the darts leaving the cluster of key κ, counted by the key
// they end at: none end below 0, those ending below k + 1 are those ending
// below k and those ending at k, and none of them more than all leaving darts.
// Counted per key, the darts ending at j ≠ κ are the multiplicity from κ to j,
// so those ending below j and all of them are sums of multiplicities over the
// keys (MultiplicitySum).
var LeavingCounts = leavingCountsThm{family.Add(registry.ProofEntry{
	Name: "LeavingCounts",
	Key:  "prop_20a974c9d2c4258c",
	Build: family.Theorem(Statement{
		Binders:    "∀V:set(num). ∀σ:(prod(num, num) → prod(num, num)). ∀q:(num → num). ∀κ:num.",
		Hypotheses: []string{"port_map_on(V, σ)"},
		Conclusion: "card(«ending below»(κ, 0)) = 0 ∧ " +
			"(∀k:num. " +
			"    card(«ending below»(κ, k + 1)) = card(«ending below»(κ, k)) + card(«ending at»(κ, k))) ∧ " +
			"(∀k:num. card(«ending below»(κ, k)) ≤ card(«leaving»(κ))) ∧ " +
			"(∀j:num. j ≠ κ ⇒ card(«ending at»(κ, j)) = port_multiplicity(V, σ, q, κ, j)) ∧ " +
			"(∀j:num. " +
			"    card(«ending below»(κ, j)) = " +
			"    nat_sum({k:num | k ∈ image(q, V) ∧ k ≠ κ ∧ k < j}, port_multiplicity(V, σ, q, κ))) ∧ " +
			"card(«leaving»(κ)) = nat_sum(image(q, V) ∖ {κ}, port_multiplicity(V, σ, q, κ))",
		Abbrev: Abbrev{
			{Name: "towards", Text: "λK:set(num). " +
				"    {d:prod(num, num) | d ∈ port_darts(V) ∧ q(fst(d)) = κ ∧ q(fst(σ(d))) ∈ K}"},
		},
	}, func(
		a *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
		q *Arrow[Nat, Nat],
		κ *Expr[Nat],
		portMap Fact,
	) {
		darts := a.TermAs[Set[Prod[Nat, Nat]]]("port_darts(V)")
		finiteDarts := a.Have(
			"V has finitely many darts",
			"finite(port_darts(V))",
			By(portMap, port_map.PortMapOnDef, port_map.PortDartsFinite))
		farEnd := a.Have(
			"the far end of a dart is a vertex",
			"∀d:prod(num, num). d ∈ port_darts(V) ⇒ fst(σ(d)) ∈ V",
			By(portMap, port_map.PortMapOnDef, port_map.PortDartMember))
		inDarts := a.Have(
			"the darts ending below k are darts of V",
			"∀k:num. «ending below»(κ, k) ⊆ port_darts(V)",
			BySets())
		finiteLeaving := a.Have(
			"the leaving darts are finitely many",
			"finite(«leaving»(κ))",
			By(
				finiteDarts,
				finite_set.FiniteRestrict.At(
					darts,
					a.TermAs[Fun[Prod[Nat, Nat], Bool]]("λd:prod(num, num). q(fst(d)) = κ ∧ q(fst(σ(d))) ≠ κ"))))
		none := a.Have(
			"no dart ends below 0",
			"«ending below»(κ, 0) = ∅",
			BySets(nat_order.LessThanZeroClause))
		step := a.Have(
			"ending below k + 1 is ending below k or at k, not both",
			"∀k:num. "+
				"    «ending below»(κ, k) ∪ «ending at»(κ, k) = «ending below»(κ, k + 1) ∧ "+
				"    «ending below»(κ, k) ∩ «ending at»(κ, k) = ∅",
			BySets(nat_order.LessThanSucClause, nat_order.LessThanIrrefl, nat_arith.Add1))
		some := a.Have(
			"those ending below k are some of the leaving darts",
			"∀k:num. «ending below»(κ, k) ⊆ «leaving»(κ)",
			BySets())
		atKey := a.Have(
			"for j ≠ κ, the darts ending at j are the darts from κ to j",
			Statement{
				Binders:    "∀j:num.",
				Hypotheses: []string{"j ≠ κ"},
				Conclusion: "«ending at»(κ, j) = " +
					"{d:prod(num, num) | d ∈ port_darts(V) ∧ q(fst(d)) = κ ∧ q(fst(σ(d))) = j}",
			},
			BySets())
		keys := a.TermAs[Set[Nat]]("image(q, V) ∖ {κ}")
		leavingKeys := a.Have(
			"a leaving dart ends at another key of V",
			"«leaving»(κ) = «towards»(image(q, V) ∖ {κ})",
			BySets(farEnd, set_image.FunInImage))
		belowKeys := a.Have(
			"a dart ending below j ends at another key of V below j",
			"∀j:num. «ending below»(κ, j) = «towards»({k:num | k ∈ image(q, V) ∧ k ≠ κ ∧ k < j})",
			BySets(farEnd, set_image.FunInImage))
		a.Show(
			"each count",
			SplitConjAll(
				Case(
					"none end below 0",
					By(none, cardinality.CardClauses)),
				Case(
					"ending below k + 1 adds ending at k",
					Derive(func(b *Argument) {
						k := b.FixAs[Nat]("k")
						b.Show(
							"the two parts are disjoint and finite",
							By(
								step.At(k),
								finiteDarts,
								inDarts.At(b.TermAs[Nat]("k + 1")),
								finite_set.FiniteSubset.At(b.TermAs[Set[Prod[Nat, Nat]]]("«ending below»(κ, k + 1)"), darts),
								cardinality.CardOfDisjointParts.At(
									b.TermAs[Set[Prod[Nat, Nat]]]("«ending below»(κ, k)"),
									b.TermAs[Set[Prod[Nat, Nat]]]("«ending at»(κ, k)"),
									b.TermAs[Set[Prod[Nat, Nat]]]("«ending below»(κ, k + 1)"))))
					})),
				Case(
					"no more than all leaving darts",
					By(finiteLeaving, some, cardinality.CardSubset)),
				Case(
					"those ending at j ≠ κ are the multiplicity from κ to j",
					Derive(func(b *Argument) {
						j := b.FixAs[Nat]("j")
						other := b.Assume()
						b.Show(
							"the darts from κ to j",
							By(other, atKey.At(j), certified_separator.PortMultiplicityDef.At(V, σ, q, κ, j)))
					})),
				Case(
					"those ending below j, summed key by key",
					Derive(func(b *Argument) {
						j := b.FixAs[Nat]("j")
						b.Show(
							"MultiplicitySum over the keys below j",
							By(
								belowKeys.At(j),
								portMap,
								MultiplicitySum.At(V, σ, q, b.TermAs[Set[Nat]]("{k:num | k ∈ image(q, V) ∧ k ≠ κ ∧ k < j}"), κ)))
					})),
				Case(
					"all of them, summed key by key",
					By(leavingKeys, portMap, MultiplicitySum.At(V, σ, q, keys, κ)))))
	}),
})}
