package bit_arith

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_div_mod"
	"github.com/euc-ai/xugo/library/proofs/words/machine_word"
	"github.com/euc-ai/xugo/library/proofs/words/word_bits"
	"github.com/euc-ai/xugo/library/registry"
)

// FullAdder — adding u and v, bit k of the sum is the parity of bits k of u and v and the
// carry into place k, and the carry out of place k is their majority; the carry into place
// k is 2^k ≤ rem(u, 2^k) + rem(v, 2^k). Each of the eight cases of the three bits is a
// linear computation with the low residues.
var FullAdder = fullAdderThm{family.Add(registry.ProofEntry{
	Name: "FullAdder",
	Key:  "prop_29c6a57d194b7b13",
	Build: family.Theorem(Statement{
		Binders: "∀u v k:num.",
		Conclusion: "(word_bit(k, u + v) ⇔ ((word_bit(k, u) ⇔ word_bit(k, v)) ⇔ «carry»(k))) ∧ " +
			"(«carry»(k + 1) ⇔ " +
			"    word_bit(k, u) ∧ word_bit(k, v) ∨ (word_bit(k, u) ∨ word_bit(k, v)) ∧ «carry»(k))",
		Abbrev: Abbrev{
			{Name: "carry", Text: "λi:num. 2 ^ i ≤ rem(u, 2 ^ i) + rem(v, 2 ^ i)"},
		},
	}, func(a *Argument, u, v, k *Expr[Nat]) {
		next := a.TermAs[Nat]("k + 1")
		powers := a.Have(
			"the next weight is twice this one, and neither is zero",
			"2 ^ (k + 1) = 2 * 2 ^ k ∧ 2 ^ k ≠ 0 ∧ 2 ^ (k + 1) ≠ 0",
			ByArith(
				nat_arith.PowAdd.At(a.TermAs[Nat]("2"), k, a.TermAs[Nat]("1")),
				nat_arith.PowTwoNonzero.At(k),
				nat_arith.PowTwoNonzero.At(next)))
		uBit := a.TermAs[Bool]("word_bit(k, u)")
		vBit := a.TermAs[Bool]("word_bit(k, v)")
		sum := a.TermAs[Nat]("u + v")
		weight := a.TermAs[Nat]("2 ^ k")
		doubleWeight := a.TermAs[Nat]("2 ^ (k + 1)")
		column := func(b *Argument, held ...Fact) {
			premises := append([]any{powers}, anyFacts(held)...)
			premises = append(premises,
				word_bits.BitValMod.At(sum, k),
				At(nat_div_mod.ModAddCases, u, v, doubleWeight),
				At(word_bits.LowBitsSplit, u, k),
				At(word_bits.LowBitsSplit, v, k),
				nat_div_mod.Division.At(u, weight),
				nat_div_mod.Division.At(v, weight),
				machine_word.BitValueDef.At(uBit),
				machine_word.BitValueDef.At(vBit))
			b.Show(
				"place k adds the two digits and the carry",
				ByArith(premises...))
		}
		byCarry := func(b *Argument, held ...Fact) {
			b.Cases(b.TermAs[Bool]("2 ^ k ≤ rem(u, 2 ^ k) + rem(v, 2 ^ k)"))
			b.When(
				"a carry comes in",
				func(c *Argument, in Fact) { column(c, append(held, in)...) })
			b.Otherwise(
				"no carry comes in",
				func(c *Argument, none Fact) { column(c, append(held, none)...) })
		}
		a.Cases(uBit)
		a.When(
			"bit k of u is set",
			func(b *Argument, uSet Fact) {
				b.Cases(vBit)
				b.When(
					"bit k of v is set",
					func(c *Argument, vSet Fact) { byCarry(c, uSet, vSet) })
				b.Otherwise(
					"bit k of v is clear",
					func(c *Argument, vClear Fact) { byCarry(c, uSet, vClear) })
			})
		a.Otherwise(
			"bit k of u is clear",
			func(b *Argument, uClear Fact) {
				b.Cases(vBit)
				b.When(
					"bit k of v is set",
					func(c *Argument, vSet Fact) { byCarry(c, uClear, vSet) })
				b.Otherwise(
					"bit k of v is clear",
					func(c *Argument, vClear Fact) { byCarry(c, uClear, vClear) })
			})
	}),
})}

// anyFacts lists facts as premises.
func anyFacts(facts []Fact) []any {
	out := make([]any, len(facts))
	for i, f := range facts {
		out[i] = f
	}
	return out
}

// BitComparator — comparing the low k + 1 bits of u and v: those of u are below those of v
// exactly when bit k is set only in v, or bit k agrees and the low k bits of u are below; and
// they are equal exactly when bit k and the low k bits agree.
var BitComparator = bitComparatorThm{family.Add(registry.ProofEntry{
	Name: "BitComparator",
	Key:  "prop_a087153ce7274cc9",
	Build: family.Theorem(
		"∀u v k:num. "+
			"    (rem(u, 2 ^ (k + 1)) < rem(v, 2 ^ (k + 1)) ⇔ "+
			"        ¬word_bit(k, u) ∧ word_bit(k, v) ∨ "+
			"        (word_bit(k, u) ⇔ word_bit(k, v)) ∧ rem(u, 2 ^ k) < rem(v, 2 ^ k)) ∧ "+
			"    (rem(u, 2 ^ (k + 1)) = rem(v, 2 ^ (k + 1)) ⇔ "+
			"        (word_bit(k, u) ⇔ word_bit(k, v)) ∧ rem(u, 2 ^ k) = rem(v, 2 ^ k))",
		func(a *Argument, u, v, k *Expr[Nat]) {
			weight := a.TermAs[Nat]("2 ^ k")
			low := a.Have(
				"both low residues are below 2^k",
				"rem(u, 2 ^ k) < 2 ^ k ∧ rem(v, 2 ^ k) < 2 ^ k",
				By(
					nat_div_mod.Division.At(u, weight),
					nat_div_mod.Division.At(v, weight),
					nat_arith.PowTwoNonzero.At(k)))
			uBit := a.TermAs[Bool]("word_bit(k, u)")
			vBit := a.TermAs[Bool]("word_bit(k, v)")
			column := func(b *Argument, uCase, vCase Fact) {
				b.Show(
					"bit k weighs more than all the bits below it",
					ByArith(
						uCase,
						vCase,
						low,
						At(word_bits.LowBitsSplit, u, k),
						At(word_bits.LowBitsSplit, v, k),
						machine_word.BitValueDef.At(uBit),
						machine_word.BitValueDef.At(vBit)))
			}
			a.Cases(uBit)
			a.When(
				"bit k of u is set",
				func(b *Argument, uSet Fact) {
					b.Cases(vBit)
					b.When(
						"bit k of v is set",
						func(c *Argument, vSet Fact) { column(c, uSet, vSet) })
					b.Otherwise(
						"bit k of v is clear",
						func(c *Argument, vClear Fact) { column(c, uSet, vClear) })
				})
			a.Otherwise(
				"bit k of u is clear",
				func(b *Argument, uClear Fact) {
					b.Cases(vBit)
					b.When(
						"bit k of v is set",
						func(c *Argument, vSet Fact) { column(c, uClear, vSet) })
					b.Otherwise(
						"bit k of v is clear",
						func(c *Argument, vClear Fact) { column(c, uClear, vClear) })
				})
		}),
})}

// DifferenceBit — below the width, bit k of a − b is the parity of bits k of a and b and of
// the borrow rem(a, 2^k) < rem(b, 2^k): adding b back to the difference gives a, and the
// carry into place k of that sum is the borrow.
var DifferenceBit = differenceBitThm{family.Add(registry.ProofEntry{
	Name: "DifferenceBit",
	Key:  "prop_ca42c6a220bfbae4",
	Build: family.Theorem(Statement{
		Binders: "∀w a b k:num.",
		Hypotheses: []string{
			"a < 2 ^ w",
			"k < w",
		},
		Conclusion: "word_bit(k, word_sub(w, a, b)) ⇔ " +
			"((word_bit(k, a) ⇔ word_bit(k, b)) ⇔ rem(a, 2 ^ k) < rem(b, 2 ^ k))",
	}, func(arg *Argument, w, a, b, k *Expr[Nat], small, below Fact) {
		difference := arg.TermAs[Nat]("word_sub(w, a, b)")
		restored := arg.TermAs[Nat]("word_sub(w, a, b) + b")
		weight := arg.TermAs[Nat]("2 ^ k")
		back := arg.Have(
			"adding b back to the difference gives a",
			"rem(word_sub(w, a, b) + b, 2 ^ w) = a",
			By(
				small,
				machine_word.CongSub.At(w, a, b),
				machine_word.WordEq.At(w, restored, a),
				nat_div_mod.ModLessThan.At(a, arg.TermAs[Nat]("2 ^ w"))))
		lowBack := arg.Have(
			"so it gives the low k bits of a as well",
			"rem(word_sub(w, a, b) + b, 2 ^ k) = rem(a, 2 ^ k)",
			ByArith(
				back,
				below,
				nat_arith.PowAdd.At(arg.TermAs[Nat]("2"), k, arg.TermAs[Nat]("w - k")),
				nat_div_mod.ModMod.At(restored, weight, arg.TermAs[Nat]("2 ^ (w - k)"))))
		borrow := arg.Have(
			"the carry into place k of the difference plus b is the borrow of a − b",
			"2 ^ k ≤ rem(word_sub(w, a, b), 2 ^ k) + rem(b, 2 ^ k) ⇔ rem(a, 2 ^ k) < rem(b, 2 ^ k)",
			ByArith(
				lowBack,
				nat_arith.PowTwoNonzero.At(k),
				At(nat_div_mod.ModAddCases, difference, b, weight),
				nat_div_mod.Division.At(difference, weight),
				nat_div_mod.Division.At(b, weight)))
		arg.Show(
			"bit k of a is the sum bit of the difference and b",
			By(below, borrow, back, At(word_bits.LowWordBit, w, restored, k), At(FullAdder, difference, b, k)))
	}),
})}
