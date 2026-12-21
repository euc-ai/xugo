package bit_set

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/words/machine_word"
	"github.com/euc-ai/xugo/library/proofs/words/word_bits"
	"github.com/euc-ai/xugo/library/registry"
)

// WordOfLowBit — a word whose only possible bit is bit 0 is the value of that bit.
var WordOfLowBit = wordOfLowBitThm{family.Add(registry.ProofEntry{
	Name: "WordOfLowBit",
	Key:  "prop_fb2b28a49b01fa40",
	Build: family.Theorem(Statement{
		Binders:    "∀n:num. ∀b:bool.",
		Hypotheses: []string{"0 < n"},
		Conclusion: "word_of_bits(n, {k:num | k = 0 ∧ b}) = bit_value(b)",
	}, func(a *Argument, n *Expr[Nat], b *Expr[Bool], positive Fact) {
		bits := a.Have(
			"bit_value(b) has bit 0 set exactly when b, and no other bit",
			"∀i:num. word_bit(i, bit_value(b)) ⇔ i = 0 ∧ b",
			By(machine_word.BitValueDef, word_bits.BitWordOne, word_bits.BitWordZero))
		small := a.Have(
			"bit_value(b) fits in n bits",
			"bit_value(b) < 2 ^ n",
			ByArith(positive, word_bits.BitValueBound.At(b), nat_order.LessThanPowTwoSelf.At(n)))
		a.Show(
			"a word below 2^n is the word of its bits",
			By(small, bits, WordOfBitSet.At(n, a.TermAs[Nat]("bit_value(b)"))))
	}),
})}

// WordByBits — a value below 2^w whose bits below w are the members of s is the word of s.
var WordByBits = wordByBitsThm{family.Add(registry.ProofEntry{
	Name: "WordByBits",
	Key:  "prop_41312d60ef163041",
	Build: family.Theorem(Statement{
		Binders: "∀w v:num. ∀s:set(num).",
		Hypotheses: []string{
			"v < 2 ^ w",
			"∀k:num. k < w ⇒ (word_bit(k, v) ⇔ k ∈ s)",
		},
		Conclusion: "word_of_bits(w, s) = v",
	}, func(a *Argument, w, v *Expr[Nat], s *Expr[Set[Nat]], small, bits Fact) {
		agree := a.Have(
			"the bits of v and s agree below w",
			"∀k:num. k < w ⇒ (k ∈ {i:num | word_bit(i, v)} ⇔ k ∈ s)",
			BySets(bits))
		a.Show(
			"v is the word of its own bits",
			By(small, agree, WordOfBitSet.At(w, v), EqByBitSetBelow))
	}),
})}
