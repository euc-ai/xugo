package word_bits

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_div_mod"
	"github.com/euc-ai/xugo/library/proofs/words/machine_word"
	"github.com/euc-ai/xugo/library/registry"
)

// LowWordBit — below w, the bits of the low word rem(x, 2^w) are those of x.
var LowWordBit = lowWordBitThm{family.Add(registry.ProofEntry{
	Name: "LowWordBit",
	Key:  "prop_5f618da95822920",
	Build: family.Theorem(Statement{
		Binders:    "∀w x j:num.",
		Hypotheses: []string{"j < w"},
		Conclusion: "word_bit(j, rem(x, 2 ^ w)) ⇔ word_bit(j, x)",
	}, func(a *Argument, w, x, j *Expr[Nat], below Fact) {
		a.Show(
			"a residue keeps the bits below the modulus",
			By(below, BitWord, machine_word.WordBitDef))
	}),
})}

// HighWordBit — bit j of the high word div(x, 2^w) is bit w + j of x.
var HighWordBit = highWordBitThm{family.Add(registry.ProofEntry{
	Name: "HighWordBit",
	Key:  "prop_b251f5d3f1bda6a1",
	Build: family.Theorem(
		"∀w x j:num. word_bit(j, div(x, 2 ^ w)) ⇔ word_bit(w + j, x)",
		func(a *Argument, w, x, j *Expr[Nat]) {
			a.Show(
				"dividing by 2^w and then by 2^j divides by 2^(w + j)",
				By(machine_word.WordBitDef, nat_div_mod.DivDiv, nat_arith.PowAdd))
		}),
})}

// LowBitsSplit — the low k + 1 bits of x are its low k bits plus bit k at weight 2^k.
var LowBitsSplit = lowBitsSplitThm{family.Add(registry.ProofEntry{
	Name: "LowBitsSplit",
	Key:  "prop_fc2de8bd3965c9c0",
	Build: family.Theorem(
		"∀x k:num. rem(x, 2 ^ (k + 1)) = rem(x, 2 ^ k) + 2 ^ k * bit_value(word_bit(k, x))",
		func(a *Argument, x, k *Expr[Nat]) {
			weight := a.TermAs[Nat]("2 ^ k")
			doubled := a.Have(
				"the next weight is this one doubled",
				"2 ^ (k + 1) = 2 ^ k * 2",
				ByArith(nat_arith.PowAdd.At(a.TermAs[Nat]("2"), k, a.TermAs[Nat]("1"))))
			a.Do(doubled.Rw(), Unfold(machine_word.WordBitDef))
			a.Show(
				"the residue modulo twice a weight splits into the digit at that weight and the residue below it",
				ByArith(
					nat_arith.PowTwoNonzero.At(k),
					nat_div_mod.ModDoubleSplit.At(weight, x),
					BitValueOfOdd.At(a.TermAs[Nat]("div(x, 2 ^ k)"))))
		}),
})}
