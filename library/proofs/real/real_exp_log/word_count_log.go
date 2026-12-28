// word_count_log.go — the logarithm of the number of words over a finite
// family of places, each place with its own length and finite alphabet.

package real_exp_log

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_product"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_product"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_pow"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/registry"
)

// LogWordCount — the words over a finite set of places S, each place P
// carrying L(P) letters from a finite nonempty alphabet R(P), are finitely
// many, and the logarithm of their number is Σ_P L(P)·log|R(P)|: the block
// at one place has |R(P)|^L(P) words, the blocks at distinct places are
// chosen independently so their counts multiply, and the logarithm turns
// that product into a sum.
var LogWordCount = logWordCountThm{family.Add(registry.ProofEntry{
	Name: "LogWordCount",
	Key:  "prop_2e0b525c3a424a4e",
	Build: family.Theorem(Statement{
		Binders: "∀S:set(B). ∀R:(B → set(A)). ∀L:(B → num). ∀z:A.",
		Hypotheses: []string{
			"finite(S)",
			"∀P:B. P ∈ S ⇒ finite(R(P)) ∧ R(P) ≠ ∅",
		},
		Conclusion: "finite(«words») ∧ log(&card(«words»)) = Σ_{P∈S} &L(P) * log(&card(R(P)))",
		Abbrev: Abbrev{
			{Name: "block", Text: "λP:B. indexed_functions({i:num | i < L(P)}, λi:num. z, λi:num. R(P))"},
			{Name: "words", Text: "indexed_functions(S, λP:B. λj:num. z, «block»)"},
		},
	}, func(
		a *Argument,
		S *Expr[Set[B]],
		R *Arrow[B, Set[A]],
		L *Arrow[B, Nat],
		z *Expr[A],
		finiteS, alphabets Fact,
	) {
		blocks := a.Have(
			"At each place every digit can be chosen independently",
			"∀P:B. P ∈ S ⇒ finite(«block»(P)) ∧ card(«block»(P)) = card(R(P)) ^ L(P)",
			Derive(func(b *Argument) {
				P := b.FixAs[B]("P")
				place := b.Assume()
				length := b.TermAs[Nat]("L(P)")
				b.Show(
					"There are L(P) positions, each with alphabet R(P)",
					By(
						alphabets.At(P),
						place,
						indexed_functions.WordCount.At(
							b.TermAs[Set[Nat]]("{i:num | i < L(P)}"), b.TermAs[Set[A]]("R(P)"), z),
						num_segment.FiniteBelowStrict.At(length),
						num_segment.CardBelowStrict.At(length)))
			}))
		logs := a.Have(
			"Each block count is positive and its logarithm is linear in the length",
			"∀P:B. P ∈ S ⇒ &0 < &card(«block»(P)) ∧ log(&card(«block»(P))) = &L(P) * log(&card(R(P)))",
			Derive(func(b *Argument) {
				P := b.FixAs[B]("P")
				place := b.Assume()
				size := b.TermAs[Nat]("card(R(P))")
				positive := b.Have(
					"The finite alphabet is nonempty",
					"&0 < &card(R(P))",
					By(
						Normalized,
						alphabets.At(P),
						place,
						cardinality.CardEqZero.At(b.TermAs[Set[A]]("R(P)")),
						nat_order.PosIffNonzero.At(size),
						real_order_ring.OfNumLessThan.At(b.TermAs[Nat]("0"), size)))
				base := b.TermAs[Real]("&card(R(P))")
				length := b.TermAs[Nat]("L(P)")
				b.Show(
					"Take the logarithm of the power of the alphabet size",
					By(
						blocks.At(P),
						positive,
						place,
						real_pow.OfNumPow.At(size, length),
						real_pow.PowPos.At(base, length),
						LogPow.At(base, length)))
			}))
		words := a.Have(
			"Choose one block at each place to obtain a word",
			"finite(«words») ∧ card(«words») = Π_{P∈S} card(«block»(P))",
			By(
				finiteS,
				blocks,
				nat_product.HasSizeIndexedFunctions.At(
					S, a.TermAs[Fun2[B, Nat, A]]("λP:B. λj:num. z"), a.TermAs[Fun[B, Set[Fun[Nat, A]]]]("«block»")),
				cardinality.HasSizeDef.At(
					a.TermAs[Set[Fun2[B, Nat, A]]]("«words»"), a.TermAs[Nat]("Π_{P∈S} card(«block»(P))"))))
		a.Show(
			"The logarithm of the product adds the contributions of the places",
			By(
				finiteS,
				logs,
				words,
				real_product.RealOfNatProduct.At(S, a.TermAs[Fun[B, Nat]]("λP:B. card(«block»(P))")),
				LogProduct.At(S, a.TermAs[Fun[B, Real]]("λP:B. &card(«block»(P))")),
				real_sum.Congruence.At(
					S,
					a.TermAs[Fun[B, Real]]("λP:B. log(&card(«block»(P)))"),
					a.TermAs[Fun[B, Real]]("λP:B. &L(P) * log(&card(R(P)))"))))
	}),
})}
