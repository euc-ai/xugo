// labels.go — the labels themselves: which place of a pair of labels holds
// which entry of the two labels it pairs, how many labels the number labels
// below Q and the pairs drawn from two finite sets are, and the numbering of
// a finite set of labels by the number labels below its size.

package site_tensor

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_div_mod"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_parity"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

// LabelPairEval — the first label sits at the even places of a pair and the
// second at the odd, each place carrying the entry of the label at its half:
// opened by its definition, 2k is even and 2k + 1 is odd, and both halve
// to k.
var LabelPairEval = labelPairEvalThm{family.Add(registry.ProofEntry{
	Name: "LabelPairEval",
	Key:  "prop_6fd152b889499746",
	Build: family.Theorem("∀u v:(num → num). ∀k:num. "+
		"    label_pair(u, v, 2 * k) = u(k) ∧ label_pair(u, v, 2 * k + 1) = v(k)",
		func(a *Argument, u, v *Arrow[Nat, Nat], k *Expr[Nat]) {
			a.Do(Unfold(LabelPairDef), SplitConj(
				Case(
					"2k is even, and halving it gives back k",
					By(Normalized, nat_parity.EvenDouble.At(k), nat_div_mod.DivMult.At(a.TermAs[Nat]("2"), k))),
				Case(
					"2k + 1 is odd, and halving it drops the remainder 1 to give k",
					ByArith()),
			))
		}),
})}

// PairLabelProjections — a pair of a label in L and a label in K splits into its even coordinates, a label in
// L, and its odd coordinates, a label in K, which pair back to it.
var PairLabelProjections = pairLabelProjectionsThm{family.Add(registry.ProofEntry{
	Name: "PairLabelProjections",
	Key:  "prop_b8ed19edbd7f5671",
	Build: family.Theorem(Statement{
		Binders: "∀L K:set(num → num). ∀x:(num → num).",
		Hypotheses: []string{
			"x ∈ {label_pair(u, v):num → num | u:num → num, v:num → num | u ∈ L ∧ v ∈ K}",
		},
		Conclusion: "(λk:num. x(2 * k)) ∈ L ∧ " +
			"(λk:num. x(2 * k + 1)) ∈ K ∧ " +
			"x = label_pair(λk:num. x(2 * k), λk:num. x(2 * k + 1))",
	},
		func(a *Argument, L, K *Expr[Set[Fun[Nat, Nat]]], x *Arrow[Nat, Nat], pairLabel Fact) {
			u, v, paired := a.Obtain2As[Fun[Nat, Nat], Fun[Nat, Nat]](
				"x pairs a label u of L with a label v of K",
				"∃u v:(num → num). u ∈ L ∧ v ∈ K ∧ x = label_pair(u, v)",
				BySets(pairLabel),
			)
			pairedParts := a.Conjuncts(
				paired,
				"u is a label of L",
				"v is a label of K",
				"x is their pair")
			evens := a.Have(
				"the even coordinates of x are u",
				"∀k:num. x(2 * k) = u(k)",
				By(Normalized, pairedParts[2], At(LabelPairEval, u, v)),
			)
			odds := a.Have(
				"the odd coordinates of x are v",
				"∀k:num. x(2 * k + 1) = v(k)",
				By(Normalized, pairedParts[2], At(LabelPairEval, u, v)),
			)
			a.Show(
				"so the even and odd coordinates of x are u and v",
				By(Normalized, pairedParts[0], pairedParts[1], pairedParts[2], evens, odds),
			)
		}),
})}

// LabelPairInjective — a pair of labels determines both labels: two equal
// pairs agree at every even place, where they hold their first labels, and
// at every odd place, where they hold their second; the converse is
// congruence.
var LabelPairInjective = labelPairInjectiveThm{family.Add(registry.ProofEntry{
	Name: "LabelPairInjective",
	Key:  "prop_38369c9f8f9f2c18",
	Build: family.Theorem("∀u v p q:(num → num). label_pair(u, v) = label_pair(p, q) ⇔ u = p ∧ v = q",
		func(a *Argument, u, v, p, q *Arrow[Nat, Nat]) {
			a.Iff()
			a.Forward(
				"equal pairs hold equal labels at their even and at their odd places",
				func(b *Argument, same Fact) {
					places := b.ForEach(func(k *Expr[Nat]) Action {
						return By(same, At(LabelPairEval, u, v, k), At(LabelPairEval, p, q, k))
					})
					b.Show(
						"both labels agree",
						SplitConj(
							Case(
								"the place 2k of the two pairs holds u(k) and p(k)",
								Funext(),
								places),
							Case(
								"the place 2k + 1 of the two pairs holds v(k) and q(k)",
								Funext(),
								places)))
				})
			a.Backward(
				"equal labels pair to equal pairs",
				func(b *Argument, both Fact) {
					b.Show(
						"pairing respects equality",
						By(both))
				})
		}),
})}

// LabelPairZero — the pair of the zero label with itself is the zero label:
// at every place both branches of the pair's definition read the zero label,
// so the place holds 0.
var LabelPairZero = labelPairZeroThm{family.Add(registry.ProofEntry{
	Name: "LabelPairZero",
	Key:  "prop_5ccb4b15429ea992",
	Build: family.Theorem("label_pair(λk:num. 0, λk:num. 0) = λk:num. 0",
		func(a *Argument) {
			a.Do(Funext(), Unfold(LabelPairDef))
		}),
})}

// NumberLabelsCard — the numbers below Q, read as labels, are Q distinct
// labels, so finitely many: a number label holds its number at place 0, so
// two of them agree only where their numbers do, and the labels are then the
// one-to-one image of the Q numbers below Q.
var NumberLabelsCard = numberLabelsCardThm{family.Add(registry.ProofEntry{
	Name: "NumberLabelsCard",
	Key:  "prop_bd0aa5efd449c2b8",
	Build: family.Theorem("∀Q:num. finite(number_labels(Q)) ∧ card(number_labels(Q)) = Q",
		func(a *Argument, Q *Expr[Nat]) {
			zero := a.TermAs[Nat]("0")
			oneToOne := a.Have(
				"number_label is one-to-one on the numbers below Q",
				"injective_on({k:num | k < Q}, number_label)",
				Unfold(functions.InjectiveOnDef),
				Derive(func(b *Argument) {
					x, y := b.FixAs[Nat](), b.FixAs[Nat]()
					same := b.Assume()
					b.Show(
						"at place 0 the two equal labels hold x and y, so x = y",
						By(same, NumberLabelDef.At(x, zero), NumberLabelDef.At(y, zero)))
				}))
			label := a.TermAs[Fun[Nat, Fun[Nat, Nat]]]("number_label")
			below := a.TermAs[Set[Nat]]("{k:num | k < Q}")
			a.Show(
				"the labels are the image of the Q numbers below Q under a one-to-one map",
				Unfold(NumberLabelsDef),
				By(
					oneToOne,
					set_image.SimpleImage.At(label, below),
					num_segment.HasSizeBelowStrict.At(Q),
					cardinality.HasSizeImageInj.At(label, below, Q),
					cardinality.HasSizeDef.At(
						a.TermAs[Set[Fun[Nat, Nat]]]("image(number_label, {k:num | k < Q})"), Q)))
		}),
})}

// NumberLabelsBijection — a finite set of labels is numbered by the numbers
// below its size: the number labels below card(L) and the labels of L
// correspond one to one, by two maps inverse to each other. Both sets are
// finite, and there are as many number labels as labels.
var NumberLabelsBijection = numberLabelsBijectionThm{family.Add(registry.ProofEntry{
	Name: "NumberLabelsBijection",
	Key:  "prop_b32a749138b0ae66",
	Build: family.Theorem(Statement{
		Binders: "∀L:set(num → num).",
		Hypotheses: []string{
			"finite(L)",
		},
		Conclusion: "∃e d:((num → num) → num → num). " +
			"    (∀v:(num → num). v ∈ number_labels(card(L)) ⇒ e(v) ∈ L ∧ d(e(v)) = v) ∧ " +
			"    (∀u:(num → num). u ∈ L ⇒ d(u) ∈ number_labels(card(L)) ∧ e(d(u)) = u)",
	}, func(a *Argument, L *Expr[Set[Fun[Nat, Nat]]], finite Fact) {
		count := a.TermAs[Nat]("card(L)")
		a.Show(
			"there are finitely many number labels below card(L), as many as L has labels",
			By(
				finite,
				At(NumberLabelsCard, count),
				cardinality.CardEqMutualInverses.At(a.TermAs[Set[Fun[Nat, Nat]]]("number_labels(card(L))"), L)))
	}),
})}

// LabelPairsCard — pairing the labels of two finite sets gives as many
// labels as the product of their sizes: a pair of labels determines the two
// labels it pairs, so the pairs drawn one from each set are the values of a
// map that tells the points of the rectangle apart, and there are as many of
// them as the rectangle has points.
var LabelPairsCard = labelPairsCardThm{family.Add(registry.ProofEntry{
	Name: "LabelPairsCard",
	Key:  "prop_44d4402a85f63d33",
	Build: family.Theorem(
		Statement{
			Binders:    "∀L K:set(num → num).",
			Hypotheses: []string{"finite(L)", "finite(K)"},
			Conclusion: "card({label_pair(u, v) | u, v | u ∈ L ∧ v ∈ K}) = card(L) * card(K)",
		},
		func(a *Argument, L, K *Expr[Set[Fun[Nat, Nat]]], finite Fact) {
			apart := a.Have(
				"a pair of labels drawn from L and K determines the two labels it pairs",
				Statement{
					Binders:    "∀u p v q:(num → num).",
					Hypotheses: []string{"u ∈ L", "v ∈ K", "p ∈ L", "q ∈ K", "label_pair(u, v) = label_pair(p, q)"},
					Conclusion: "u = p ∧ v = q",
				},
				By(LabelPairInjective))
			a.Show(
				"the pairs are the values of label_pair on the card(L) · card(K) points of L × K, told apart",
				By(
					finite,
					apart,
					cardinality.FiniteHasSize,
					cardinality.HasSizeProductImage.At(
						a.TermAs[Fun2[Fun[Nat, Nat], Fun[Nat, Nat], Fun[Nat, Nat]]]("label_pair"),
						L,
						K,
						a.TermAs[Nat]("card(L)"),
						a.TermAs[Nat]("card(K)")),
					cardinality.CardOfSized))
		}),
})}
