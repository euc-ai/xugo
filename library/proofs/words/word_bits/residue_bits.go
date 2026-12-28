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

// ConcatenationBit — the bits of x + 2^m·z, for x below 2^m, are the m bits of x followed by
// the bits of z: x is the remainder of the sum by 2^m and z its quotient.
var ConcatenationBit = concatenationBitThm{family.Add(registry.ProofEntry{
	Name: "ConcatenationBit",
	Key:  "prop_916f177be99ab099",
	Build: family.Theorem(Statement{
		Binders:    "∀m x z t:num.",
		Hypotheses: []string{"x < 2 ^ m"},
		Conclusion: "word_bit(t, x + 2 ^ m * z) ⇔ COND(t < m, word_bit(t, x), word_bit(t - m, z))",
	}, func(a *Argument, m, x, z, t *Expr[Nat], small Fact) {
		joined := a.TermAs[Nat]("x + 2 ^ m * z")
		parts := a.Have(
			"z is the quotient of x + 2^m·z by 2^m and x the remainder",
			"div(x + 2 ^ m * z, 2 ^ m) = z ∧ rem(x + 2 ^ m * z, 2 ^ m) = x",
			ByArith(small, nat_div_mod.DivModUniq.At(joined, a.TermAs[Nat]("2 ^ m"), z, x)))
		a.Cases(a.TermAs[Bool]("t < m"))
		a.When(
			"below m the bit is a bit of the remainder x",
			func(b *Argument, low Fact) {
				b.Show(
					"bit t of x",
					By(low, parts, LowWordBit.At(m, joined, t)))
			})
		a.Otherwise(
			"from m on the bit is a bit of the quotient z",
			func(b *Argument, high Fact) {
				b.Show(
					"bit t − m of z",
					ByArith(high, parts, HighWordBit.At(m, joined, b.TermAs[Nat]("t - m"))))
			})
	}),
})}
