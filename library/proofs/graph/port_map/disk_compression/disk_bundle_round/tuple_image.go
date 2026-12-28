package disk_bundle_round

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_compression/disk_knit"
	"github.com/euc-ai/xugo/library/proofs/iterate/int/int_sum"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/registry"
)

// BundleTupleImage — an accepted tuple of upper configurations lies over an accepted tuple of
// lower ones: if at every occurrence i a map Φ(i) sends the upper configurations X(i) into the
// lower ones O(i), keeping the exponent and every gate charge of a configuration, then applying
// Φ occurrence by occurrence to a tuple C that the gate G accepts gives a tuple Y of lower
// configurations that G accepts, with the exponent of C. Off the occurrences Y is empty, as a
// tuple is; at an occurrence its sums are those of C, so a sum over the occurrences is taken
// occurrence by occurrence and the gate reads on Y what it reads on C.
var BundleTupleImage = bundleTupleImageThm{family.Add(registry.ProofEntry{
	Name: "BundleTupleImage",
	Key:  "prop_70442b37fedb9d0d",
	Reading: "J is the set of occurrences of a bundle, b its exterior exponent and G its " +
		"gate, as in BundleRegrouping: an upper configuration is a set of records with exponents " +
		"e and gate charges c, a lower one a set of records with exponents e' and charges c'.",
	Build: family.Theorem(Statement{
		Binders: "∀J:set(num). " +
			"∀X:(num → set(set(E))). " +
			"∀O:(num → set(set(D))). " +
			"∀Φ:(num → set(E) → set(D)). " +
			"∀e:(num → E → int). " +
			"∀c:(num → E → num → int). " +
			"∀e':(num → D → int). " +
			"∀c':(num → D → num → int). " +
			"∀G:disk_gate. " +
			"∀b:int. " +
			"∀C:(num → set(E)).",
		Hypotheses: []string{
			"∀i:num. ∀S:set(E). " +
				"    i ∈ J ∧ S ∈ X(i) ⇒ " +
				"    Φ(i, S) ∈ O(i) ∧ " +
				"    Σ_{q∈Φ(i, S)} e'(i, q) = Σ_{j∈S} e(i, j) ∧ " +
				"    (∀k:num. k < G.size ⇒ Σ_{q∈Φ(i, S)} c'(i, q, k) = Σ_{j∈S} c(i, j, k))",
			"C ∈ disk_accepted_tuples(J, X, e, c, G, b)",
		},
		Conclusion: "∃Y:(num → set(D)). " +
			"    Y ∈ disk_accepted_tuples(J, O, e', c', G, b) ∧ " +
			"    (∀i:num. i ∈ J ⇒ Y(i) = Φ(i, C(i)) ∧ C(i) ∈ X(i)) ∧ " +
			"    Σ_{i∈J} Σ_{q∈Y(i)} e'(i, q) = Σ_{i∈J} Σ_{j∈C(i)} e(i, j)",
	},
		func(
			arg *Argument,
			J *Expr[Set[Nat]],
			X *Arrow[Nat, Set[Set[E]]],
			O *Arrow[Nat, Set[Set[D]]],
			Φ *Arrow2[Nat, Set[E], Set[D]],
			e *Arrow2[Nat, E, Int],
			c *Expr[Fun3[Nat, E, Nat, Int]],
			eʹ *Arrow2[Nat, D, Int],
			cʹ *Expr[Fun3[Nat, D, Nat, Int]],
			G *Expr[disk_knit.DiskGate],
			b *Expr[Int],
			C *Arrow[Nat, Set[E]],
			kept, accepted Fact,
		) {
			upper := arg.Conjuncts(
				arg.Unfolded(accepted, disk_knit.DiskAcceptedTuplesDef),
				"C is a tuple of upper configurations",
				"whose charges pass the gate",
				"and whose exponent is at most 0")
			upperTuple, upperGate, upperExponent := upper[0], upper[1], upper[2]
			Y, image := arg.LetAs[Fun[Nat, Set[D]]]("Y", "λi:num. COND(i ∈ J, Φ(i, C(i)), ∅)")
			coordinates := arg.Have(
				"at an occurrence Y is Φ of the configuration of C there",
				"∀i:num. i ∈ J ⇒ Y(i) = Φ(i, C(i)) ∧ C(i) ∈ X(i)",
				By(image, upperTuple, indexed_functions.IndexedFunctionsCoordinate))
			each := arg.Have(
				"so at an occurrence Y has the exponent and the gate charges of C",
				Statement{
					Binders: "∀i:num.",
					Hypotheses: []string{
						"i ∈ J",
					},
					Conclusion: "Σ_{q∈Y(i)} e'(i, q) = Σ_{j∈C(i)} e(i, j) ∧ " +
						"(∀k:num. k < G.size ⇒ Σ_{q∈Y(i)} c'(i, q, k) = Σ_{j∈C(i)} c(i, j, k))",
				},
				By(coordinates, kept))
			exponent := arg.Have(
				"a sum over the occurrences is taken occurrence by occurrence: the exponent of Y is that of C",
				"Σ_{i∈J} Σ_{q∈Y(i)} e'(i, q) = Σ_{i∈J} Σ_{j∈C(i)} e(i, j)",
				By(
					each,
					int_sum.Congruence.At(
						J,
						arg.TermAs[Fun[Nat, Int]]("λi:num. Σ_{q∈Y(i)} e'(i, q)"),
						arg.TermAs[Fun[Nat, Int]]("λi:num. Σ_{j∈C(i)} e(i, j)"))))
			charges := arg.Have(
				"and so is each gate charge",
				"∀k:num. k < G.size ⇒ Σ_{i∈J} Σ_{q∈Y(i)} c'(i, q, k) = Σ_{i∈J} Σ_{j∈C(i)} c(i, j, k)",
				Derive(func(q *Argument) {
					q.FixAs[Nat]("k")
					below := q.Assume()
					q.Show(
						"the charge k",
						By(
							each,
							below,
							int_sum.Congruence.At(
								J,
								q.TermAs[Fun[Nat, Int]]("λi:num. Σ_{q∈Y(i)} c'(i, q, k)"),
								q.TermAs[Fun[Nat, Int]]("λi:num. Σ_{j∈C(i)} c(i, j, k)"))))
				}))
			onJ := arg.Have(
				"at an occurrence Y is a lower configuration",
				"∀i:num. i ∈ J ⇒ Y(i) ∈ O(i)",
				By(coordinates, kept))
			offJ := arg.Have(
				"off the occurrences Y is empty",
				"∀i:num. ¬(i ∈ J) ⇒ Y(i) = ∅",
				By(image))
			tuple := arg.Have(
				"so Y is a tuple of lower configurations",
				"Y ∈ indexed_functions(J, λi:num. ∅, O)",
				Simp(Fwd(indexed_functions.IndexedFunctionsDef)),
				By(offJ, onJ))
			gate := arg.Have(
				"the charges of Y pass the gate",
				"disk_gate_passes(G, b, λk:num. Σ_{i∈J} Σ_{q∈Y(i)} c'(i, q, k))",
				Unfold(disk_knit.DiskGatePassesDef),
				By(charges, upperGate))
			arg.Take(Y)
			arg.Show(
				"Y is accepted, lies under C and has its exponent",
				SplitConjAll(
					Case(
						"Y is a tuple of lower configurations passing the gate with an exponent at most 0",
						Unfold(disk_knit.DiskAcceptedTuplesDef),
						By(tuple, gate, exponent, upperExponent)),
					Case(
						"at an occurrence it is Φ of the configuration of C",
						By(coordinates)),
					Case(
						"and its exponent is that of C",
						By(exponent))))
		}),
})}
