// packing.go — the laws of packed labels: what label_pack(y) holds at each
// place, read through the pairing of numbers, the pack of the family of zero
// labels, the unpacking of a pair whose first half is a pack, and the packed
// letters: the number labels of some letters, the empty label elsewhere,
// packed together, tell those letters apart and nothing else.

package index_placement

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/datatypes/datatype_universe"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/registry"
)

// LabelPackEval — the packed label holds the place j of the label of the
// index i at the place num_pair(i, j): no pair is encoded by 0, so the
// packing reads y at the two projections of num_pair(i, j), which are i
// and j.
var LabelPackEval = labelPackEvalThm{family.Add(registry.ProofEntry{
	Name: "LabelPackEval",
	Key:  "prop_f8b7b11719c8d48e",
	Build: family.Theorem(
		"∀y:(num → num → num). ∀i j:num. label_pack(y, num_pair(i, j)) = y(i, j)",
		func(a *Argument, y *Arrow2[Nat, Nat, Nat], i, j *Expr[Nat]) {
			a.Do(Unfold(LabelPackDef))
			a.Show(
				"num_pair(i, j) is not 0, and its projections are i and j",
				By(Normalized, datatype_universe.NumPairNonzero, datatype_universe.NumPairProjections))
		}),
})}

// LabelPackZero — the family of empty labels packs to the empty label: at
// the place 0 the pack holds 0, and at every other place it reads a zero
// label, which holds 0.
var LabelPackZero = labelPackZeroThm{family.Add(registry.ProofEntry{
	Name: "LabelPackZero",
	Key:  "prop_522e41bad3eba47d",
	Build: family.Theorem("label_pack(λi:num. λk:num. 0) = λk:num. 0",
		func(a *Argument) {
			a.Do(Funext(), Unfold(LabelPackDef))
		}),
})}

// LabelUnpackPair — the unpacking of the pair of the pack of t with any
// label w is t: the even place 2 · num_pair(i, j) of the pair holds the place
// num_pair(i, j) of the pack, which holds t(i, j).
var LabelUnpackPair = labelUnpackPairThm{family.Add(registry.ProofEntry{
	Name: "LabelUnpackPair",
	Key:  "prop_ef8faab0e9b900c2",
	Build: family.Theorem(
		"∀t:(num → num → num). ∀w:(num → num). label_unpack(label_pair(label_pack(t), w)) = t",
		func(a *Argument, t *Arrow2[Nat, Nat, Nat], w *Arrow[Nat, Nat]) {
			a.Show(
				"the even places of the pair read the pack, and the pack at num_pair(i, j) reads t(i, j)",
				Simp(Fwd(LabelUnpackDef), Fwd(site_tensor.LabelPairEval), Fwd(LabelPackEval)),
				Basic())
		}),
})}

// PackedLetters — the packs of the number labels of x(i) and of y(i), at the
// places i where P holds and the empty label elsewhere, are one label exactly
// when x and y agree where P holds. The pack reads back at the place of i and
// 0 the entry at 0 of the label of i, which is the letter there.
var PackedLetters = packedLettersThm{family.Add(registry.ProofEntry{
	Name: "PackedLetters",
	Key:  "prop_8f83925b4f88d5e1",
	Build: family.Theorem("∀P:(num → bool). ∀x y:(num → num). "+
		"    label_pack(λi:num. COND(P(i), number_label(x(i)), λk:num. 0)) = "+
		"    label_pack(λi:num. COND(P(i), number_label(y(i)), λk:num. 0)) ⇔ "+
		"    ∀i:num. P(i) ⇒ x(i) = y(i)",
		func(a *Argument, P *Expr[Set[Nat]], x, y *Arrow[Nat, Nat]) {
			a.Iff()
			a.Forward(
				"equal packs read back the same letter at each place where P holds",
				func(b *Argument, same Fact) {
					i := b.FixAs[Nat]("i")
					active := b.Assume()
					zero := b.TermAs[Nat]("0")
					b.Show(
						"the pack holds at the place of i and 0 the letter of i",
						By(
							active,
							same,
							LabelPackEval.At(b.TermAs[Op[Nat]]("λi:num. COND(P(i), number_label(x(i)), λk:num. 0)"), i, zero),
							LabelPackEval.At(b.TermAs[Op[Nat]]("λi:num. COND(P(i), number_label(y(i)), λk:num. 0)"), i, zero),
							site_tensor.NumberLabelDef))
				})
			a.Backward(
				"letters that agree where P holds pack to one label",
				func(b *Argument, agree Fact) {
					placewise := b.Have(
						"the labels packed at each place agree",
						"∀i:num. COND(P(i), number_label(x(i)), λk:num. 0) = COND(P(i), number_label(y(i)), λk:num. 0)",
						By(Normalized, agree))
					b.Show(
						"so do their packs",
						By(placewise))
				})
		}),
})}
