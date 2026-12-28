package gate_program

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_div_mod"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/words/word_bits"
	"github.com/euc-ai/xugo/library/registry"
)

// WordOfBitsField — the word of the p bits of y from bit m on is the field of y at m: both
// are words of p bits whose bit k is bit m + k of y.
var WordOfBitsField = wordOfBitsFieldThm{family.Add(registry.ProofEntry{
	Name: "WordOfBitsField",
	Key:  "prop_a1673f6e8ae974d9",
	Build: family.Theorem(
		"∀m p y:num. word_of_bits(p, λj:num. word_bit(m + j, y)) = rem(div(y, 2 ^ m), 2 ^ p)",
		func(a *Argument, m, p, y *Expr[Nat]) {
			quotient := a.TermAs[Nat]("div(y, 2 ^ m)")
			read := a.TermAs[Set[Nat]]("λj:num. word_bit(m + j, y)")
			small := a.Have(
				"the field is a word of p bits",
				"rem(div(y, 2 ^ m), 2 ^ p) < 2 ^ p",
				By(nat_arith.PowTwoNonzero.At(p), nat_div_mod.Division.At(quotient, a.TermAs[Nat]("2 ^ p"))))
			agree := a.Have(
				"below p both words carry bit m + k of y",
				Statement{
					Binders:    "∀k:num.",
					Hypotheses: []string{"k < p"},
					Conclusion: "word_bit(k, word_of_bits(p, λj:num. word_bit(m + j, y))) ⇔ " +
						"word_bit(k, rem(div(y, 2 ^ m), 2 ^ p))",
				},
				Derive(func(b *Argument) {
					k := b.FixAs[Nat]("k")
					below := b.Assume()
					b.Show(
						"bit k of the field is bit k of the quotient, bit m + k of y",
						By(
							below,
							word_bits.BitOfBitSet.At(p, k, read),
							set_basic.SetMemberDef,
							word_bits.LowWordBit.At(p, quotient, k),
							word_bits.HighWordBit.At(m, y, k)))
				}))
			a.Show(
				"two words of p bits with the same bits",
				By(
					agree,
					small,
					word_bits.WordOfBitsBound.At(p, read),
					word_bits.BitsEqBounded.At(
						p,
						a.TermAs[Nat]("word_of_bits(p, λj:num. word_bit(m + j, y))"),
						a.TermAs[Nat]("rem(div(y, 2 ^ m), 2 ^ p)"))))
		}),
})}

// WordOfLowBits — the word of the first p bits of y is y modulo 2^p: the field of y at 0.
var WordOfLowBits = wordOfLowBitsThm{family.Add(registry.ProofEntry{
	Name: "WordOfLowBits",
	Key:  "prop_9ff53353c2fe6c3a",
	Build: family.Theorem(
		"∀p y:num. word_of_bits(p, λj:num. word_bit(j, y)) = rem(y, 2 ^ p)",
		func(a *Argument, p, y *Expr[Nat]) {
			a.Show(
				"the field of y at 0",
				ByArith(At(WordOfBitsField, a.TermAs[Nat]("0"), p, y), nat_div_mod.DivOne.At(y)))
		}),
})}

// StackedWordBound — a word of p bits with a word of q bits stacked above it is a word of
// p + q bits: a + 2^p·b is below 2^p·(b + 1), and b + 1 is at most 2^q.
var StackedWordBound = stackedWordBoundThm{family.Add(registry.ProofEntry{
	Name: "StackedWordBound",
	Key:  "prop_273d6d7489858605",
	Build: family.Theorem(Statement{
		Binders: "∀p q a b:num.",
		Hypotheses: []string{
			"a < 2 ^ p",
			"b < 2 ^ q",
		},
		Conclusion: "a + 2 ^ p * b < 2 ^ (p + q)",
	}, func(arg *Argument, p, q, a, b *Expr[Nat], low, high Fact) {
		scaled := arg.Have(
			"2^p·(b + 1) is at most 2^p·2^q",
			"2 ^ p * (b + 1) ≤ 2 ^ p * 2 ^ q",
			ByArith(high))
		arg.Show(
			"a + 2^p·b is below 2^p·(b + 1)",
			ByArith(low, scaled, nat_arith.PowAdd.At(arg.TermAs[Nat]("2"), p, q)))
	}),
})}

// StackedWordParts — a word a of m bits with b stacked above it divides by 2^m into b, with
// remainder a.
var StackedWordParts = stackedWordPartsThm{family.Add(registry.ProofEntry{
	Name: "StackedWordParts",
	Key:  "prop_c9c5cd3140da795",
	Build: family.Theorem(Statement{
		Binders:    "∀m a b:num.",
		Hypotheses: []string{"a < 2 ^ m"},
		Conclusion: "div(a + 2 ^ m * b, 2 ^ m) = b ∧ rem(a + 2 ^ m * b, 2 ^ m) = a",
	}, func(arg *Argument, m, a, b *Expr[Nat], small Fact) {
		arg.Show(
			"a + 2^m·b is b times 2^m and a",
			ByArith(
				small,
				nat_div_mod.DivModUniq.At(arg.TermAs[Nat]("a + 2 ^ m * b"), arg.TermAs[Nat]("2 ^ m"), b, a)))
	}),
})}

// NestedField — a field of a field is a field: the l₂ bits from offset o₂ of the l₁-bit field
// of X at offset o₁ are the l₂ bits of X from offset o₁ + o₂, as long as the inner field lies
// inside the outer one. Write 2^l₁ as 2^o₂·2^l₂·2^e; dividing the outer remainder by 2^o₂
// reduces the quotient by 2^o₂ instead, the remainder by 2^l₂ forgets the wider one, and the
// two quotients are one quotient by 2^(o₁ + o₂).
var NestedField = nestedFieldThm{family.Add(registry.ProofEntry{
	Name: "NestedField",
	Key:  "prop_d04f0595b7aec79b",
	Build: family.Theorem(Statement{
		Binders:    "∀X o₁ l₁ o₂ l₂:num.",
		Hypotheses: []string{"o₂ + l₂ ≤ l₁"},
		Conclusion: "rem(div(rem(div(X, 2 ^ o₁), 2 ^ l₁), 2 ^ o₂), 2 ^ l₂) = " +
			"rem(div(X, 2 ^ (o₁ + o₂)), 2 ^ l₂)",
	}, func(arg *Argument, X, o1, l1, o2, l2 *Expr[Nat], inside Fact) {
		two := arg.TermAs[Nat]("2")
		e, gap := arg.ObtainAs[Nat](
			"the outer field runs e bits past the inner one",
			"∃e:num. l₁ = o₂ + l₂ + e",
			Witness(arg.TermAs[Nat]("l₁ - (o₂ + l₂)")),
			ByArith(inside))
		split := arg.Have(
			"so 2^l₁ is 2^o₂ times 2^l₂ times 2^e",
			"2 ^ l₁ = 2 ^ o₂ * (2 ^ l₂ * 2 ^ e)",
			ByArith(
				gap,
				nat_arith.PowAdd.At(two, o2, arg.TermAs[Nat]("l₂ + e")),
				nat_arith.PowAdd.At(two, l2, e),
				nat_arith.AddAssoc.At(o2, l2, e)))
		outer := arg.TermAs[Nat]("div(X, 2 ^ o₁)")
		arg.Show(
			"the quotient of the remainder is the remainder of the quotient, the "+
				"narrower remainder forgets the wider one, and the two quotients are one",
			By(
				split,
				nat_div_mod.DivMod.At(outer, arg.TermAs[Nat]("2 ^ o₂"), arg.TermAs[Nat]("2 ^ l₂ * 2 ^ e")),
				nat_div_mod.ModMod.At(arg.TermAs[Nat]("div(div(X, 2 ^ o₁), 2 ^ o₂)"), arg.TermAs[Nat]("2 ^ l₂"),
					arg.TermAs[Nat]("2 ^ e")),
				nat_div_mod.DivDiv.At(X, arg.TermAs[Nat]("2 ^ o₁"), arg.TermAs[Nat]("2 ^ o₂")),
				nat_arith.PowAdd.At(two, o1, o2)))
	}),
})}
