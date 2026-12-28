package disk_bundle_round

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_compression/disk_knit"
	"github.com/euc-ai/xugo/library/proofs/iterate/int/int_bounds"
	"github.com/euc-ai/xugo/library/proofs/iterate/int/int_sum"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/registry"
)

// BundleTupleAbove — an accepted tuple of lower configurations of nonzero weight lies under an
// accepted tuple of upper ones: if at every occurrence i a map Φ(i) sends the upper
// configurations X(i) into the lower ones O(i), keeping the exponent and every gate charge of a
// configuration, and the weight ω(i, T) of a lower configuration T is the sum of the weights of
// the upper configurations that Φ(i) sends to T, then an accepted tuple Y of lower configurations
// whose weights have a nonzero product is, occurrence by occurrence, Φ of an accepted tuple C of
// upper configurations. No weight ω(i, Y(i)) is zero, so the sum it stands for is not empty: some
// upper configuration is sent to Y(i). One chosen at every occurrence makes a tuple C whose sums
// at an occurrence are those of Y, so the gate G reads on C what it reads on Y.
var BundleTupleAbove = bundleTupleAboveThm{family.Add(registry.ProofEntry{
	Name: "BundleTupleAbove",
	Key:  "prop_2f26aacafbbccd84",
	Reading: "J is the set of occurrences of a bundle, b its exterior exponent and G its gate, " +
		"as in BundleRegrouping: an upper configuration is a set of records with exponents e, " +
		"weights g and gate charges c, a lower one a set of records with exponents e' and charges c'.",
	Build: family.Theorem(Statement{
		Binders: "∀J:set(num). " +
			"∀X:(num → set(set(E))). " +
			"∀O:(num → set(set(D))). " +
			"∀Φ:(num → set(E) → set(D)). " +
			"∀e g:(num → E → int). " +
			"∀c:(num → E → num → int). " +
			"∀e':(num → D → int). " +
			"∀c':(num → D → num → int). " +
			"∀ω:(num → set(D) → int). " +
			"∀G:disk_gate. " +
			"∀b:int. " +
			"∀Y:(num → set(D)).",
		Hypotheses: []string{
			"finite(J)",
			"∀i:num. ∀S:set(E). " +
				"    i ∈ J ∧ S ∈ X(i) ⇒ " +
				"    Φ(i, S) ∈ O(i) ∧ " +
				"    Σ_{q∈Φ(i, S)} e'(i, q) = Σ_{j∈S} e(i, j) ∧ " +
				"    (∀k:num. k < G.size ⇒ Σ_{q∈Φ(i, S)} c'(i, q, k) = Σ_{j∈S} c(i, j, k))",
			"∀i:num. ∀T:set(D). " +
				"    i ∈ J ∧ T ∈ O(i) ⇒ ω(i, T) = Σ_{S∈{S:set(E) | S ∈ X(i) ∧ Φ(i, S) = T}} Π_{j∈S} g(i, j)",
			"Y ∈ disk_accepted_tuples(J, O, e', c', G, b)",
			"Π_{i∈J} ω(i, Y(i)) ≠ &0",
		},
		Conclusion: "∃C:(num → set(E)). " +
			"    C ∈ disk_accepted_tuples(J, X, e, c, G, b) ∧ " +
			"    (∀i:num. i ∈ J ⇒ C(i) ∈ X(i) ∧ Φ(i, C(i)) = Y(i))",
	},
		func(
			arg *Argument,
			J *Expr[Set[Nat]],
			X *Arrow[Nat, Set[Set[E]]],
			O *Arrow[Nat, Set[Set[D]]],
			Φ *Arrow2[Nat, Set[E], Set[D]],
			e, g *Arrow2[Nat, E, Int],
			c *Expr[Fun3[Nat, E, Nat, Int]],
			eʹ *Arrow2[Nat, D, Int],
			cʹ *Expr[Fun3[Nat, D, Nat, Int]],
			ω *Arrow2[Nat, Set[D], Int],
			G *Expr[disk_knit.DiskGate],
			b *Expr[Int],
			Y *Arrow[Nat, Set[D]],
			finite, kept, weights, accepted, nonzero Fact,
		) {
			lower := arg.Conjuncts(
				arg.Unfolded(accepted, disk_knit.DiskAcceptedTuplesDef),
				"Y is a tuple of lower configurations",
				"its charges pass the gate",
				"and its exponent is at most 0")
			lowerTuple, lowerGate, lowerExponent := lower[0], lower[1], lower[2]
			fibres := arg.Have(
				"at every occurrence some upper configuration is sent to the configuration of Y",
				"∀i:num. i ∈ J ⇒ ∃S:set(E). S ∈ X(i) ∧ Φ(i, S) = Y(i)",
				Derive(func(p *Argument) {
					i := p.FixAs[Nat]("i")
					occurs := p.Assume()
					factor := p.Have(
						"a factor of a nonzero product, the weight of Y(i) is not zero",
						"ω(i, Y(i)) ≠ &0",
						By(
							finite,
							nonzero,
							occurs,
							int_bounds.IntProductZero.At(J, i, p.TermAs[Fun[Nat, Int]]("λi:num. ω(i, Y(i))"))))
					p.Show(
						"and it is the sum over the upper configurations sent to Y(i), which vanishes when there is none",
						By(
							factor,
							lowerTuple,
							occurs,
							indexed_functions.IndexedFunctionsCoordinate.At(
								J, p.TermAs[Fun[Nat, Set[D]]]("λi:num. ∅"), O, i, Y),
							weights.At(i, p.TermAs[Set[D]]("Y(i)")),
							int_sum.Vanish.At(
								p.TermAs[Set[Set[E]]]("{S:set(E) | S ∈ X(i) ∧ Φ(i, S) = Y(i)}"),
								p.TermAs[Fun[Set[E], Int]]("λS:set(E). Π_{j∈S} g(i, j)"))))
				}))
			C, chosen := arg.ObtainAs[Fun[Nat, Set[E]]](
				"choose one at every occurrence: a tuple C of upper configurations",
				"∃C:(num → set(E)). C ∈ indexed_functions(J, λi:num. ∅, X) ∧ (∀i:num. i ∈ J ⇒ Φ(i, C(i)) = Y(i))",
				By(
					fibres,
					indexed_functions.IndexedChoice.At(
						J,
						arg.TermAs[Fun[Nat, Set[E]]]("λi:num. ∅"),
						X,
						arg.TermAs[Fun2[Nat, Set[E], Bool]]("λi:num. λS:set(E). Φ(i, S) = Y(i)"))))
			upper := arg.Conjuncts(
				chosen,
				"C is a tuple of upper configurations",
				"and Φ sends it to Y occurrence by occurrence")
			upperTuple, sentToY := upper[0], upper[1]
			coordinates := arg.Have(
				"at an occurrence C is an upper configuration sent to that of Y",
				"∀i:num. i ∈ J ⇒ C(i) ∈ X(i) ∧ Φ(i, C(i)) = Y(i)",
				By(sentToY, upperTuple, indexed_functions.IndexedFunctionsCoordinate))
			each := arg.Have(
				"so at an occurrence C has the exponent and the gate charges of Y",
				Statement{
					Binders: "∀i:num.",
					Hypotheses: []string{
						"i ∈ J",
					},
					Conclusion: "Σ_{j∈C(i)} e(i, j) = Σ_{q∈Y(i)} e'(i, q) ∧ " +
						"(∀k:num. k < G.size ⇒ Σ_{j∈C(i)} c(i, j, k) = Σ_{q∈Y(i)} c'(i, q, k))",
				},
				By(coordinates, kept))
			exponent := arg.Have(
				"a sum over the occurrences is taken occurrence by occurrence: the exponent of C is that of Y",
				"Σ_{i∈J} Σ_{j∈C(i)} e(i, j) = Σ_{i∈J} Σ_{q∈Y(i)} e'(i, q)",
				By(
					each,
					int_sum.Congruence.At(
						J,
						arg.TermAs[Fun[Nat, Int]]("λi:num. Σ_{j∈C(i)} e(i, j)"),
						arg.TermAs[Fun[Nat, Int]]("λi:num. Σ_{q∈Y(i)} e'(i, q)"))))
			charges := arg.Have(
				"and so is each gate charge",
				"∀k:num. k < G.size ⇒ Σ_{i∈J} Σ_{j∈C(i)} c(i, j, k) = Σ_{i∈J} Σ_{q∈Y(i)} c'(i, q, k)",
				Derive(func(p *Argument) {
					p.FixAs[Nat]("k")
					below := p.Assume()
					p.Show(
						"the charge k",
						By(
							below,
							each,
							int_sum.Congruence.At(
								J,
								p.TermAs[Fun[Nat, Int]]("λi:num. Σ_{j∈C(i)} c(i, j, k)"),
								p.TermAs[Fun[Nat, Int]]("λi:num. Σ_{q∈Y(i)} c'(i, q, k)"))))
				}))
			gate := arg.Have(
				"so the charges of C pass the gate as those of Y do",
				"disk_gate_passes(G, b, λk:num. Σ_{i∈J} Σ_{j∈C(i)} c(i, j, k))",
				Unfold(disk_knit.DiskGatePassesDef),
				By(charges, lowerGate))
			arg.Take(C)
			arg.Show(
				"C is accepted, with the exponent of Y, and lies over Y",
				Unfold(disk_knit.DiskAcceptedTuplesDef),
				By(upperTuple, gate, exponent, lowerExponent, coordinates))
		}),
})}
