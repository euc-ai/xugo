package diagonal_host

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/relations/graph/simple_graph"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/words/bit_arith"
	"github.com/euc-ai/xugo/library/proofs/words/machine_word"
	"github.com/euc-ai/xugo/library/proofs/words/word_bits"
	"github.com/euc-ai/xugo/library/registry"
)

// CubeCables — an L-bit address has exactly L neighbours along the cables of the L-cube,
// the cable at a bit pairs the address with a partner and back, and the slot opposite the
// opposite slot of a cable is the slot itself: the neighbours of x are its flips at the L
// bits, and flips at distinct bits differ at either bit, so they are counted by the bits.
var CubeCables = cubeCablesThm{family.Add(registry.ProofEntry{
	Name: "CubeCables",
	Key:  "prop_28afd6c7fd23f735",
	Reading: "Each L-bit processor address has L neighbouring cables. " +
		"Cable flips and the pairing of opposite cable slots are involutions.",
	Build: family.Theorem(Statement{
		Binders: "∀L n d j x:num.",
		Hypotheses: []string{
			"x < 2 ^ L",
			"d < L",
			"j < n",
		},
		Conclusion: "graph_degree(«addresses», «cables», x) = L ∧ " +
			"cable_flip(L, d, cable_flip(L, d, x)) = x ∧ " +
			"n - 1 - (n - 1 - j) = j",
		Abbrev: Abbrev{
			{Name: "addresses", Text: "{y:num | y < 2 ^ L}"},
			{Name: "cables", Text: "λy z:num. ∃i:num. i < L ∧ z = cable_flip(L, i, y)"},
		},
	}, func(a *Argument, L, n, d, j, x *Expr[Nat], inside, dBelow, jBelow Fact) {
		stays := a.Have(
			"a flip at one of the L bits is again an L-bit address",
			"∀k:num. k < L ⇒ cable_flip(L, k, x) < 2 ^ L",
			Derive(func(b *Argument) {
				k := b.FixAs[Nat]("k")
				kBelow := b.Assume()
				b.Show(
					"the cable at k stays below 2^L",
					By(inside, kBelow, CableFlipInvolution.At(L, k, x)))
			}))
		sameMembers := a.Have(
			"an address is a neighbour of x exactly when it is x flipped at one of the L bits",
			"∀y:num. "+
				"    y ∈ graph_neighbours(«addresses», «cables», x) ⇔ "+
				"    y ∈ image(λk:num. cable_flip(L, k, x), {k:num | k < L})",
			Simp(Fwd(simple_graph.NeighboursDef), Fwd(set_basic.InImage)),
			By(stays))
		neighbours := a.Have(
			"so the neighbours of x are its flips at the L bits",
			"graph_neighbours(«addresses», «cables», x) = image(λk:num. cable_flip(L, k, x), {k:num | k < L})",
			By(sameMembers, set_basic.Extension))
		distinct := a.Have(
			"flips at distinct bits are distinct addresses",
			"injective_on({k:num | k < L}, λk:num. cable_flip(L, k, x))",
			Simp(Fwd(functions.InjectiveOnDef)),
			Derive(func(b *Argument) {
				i, k := b.FixAs[Nat]("i"), b.FixAs[Nat]("k")
				same := b.Assume()
				differ := b.SupposeNot()
				flips := b.Have(
					"below L the flips at i and at k are the xors with 2^i and 2^k",
					"cable_flip(L, i, x) = word_xor(x, 2 ^ i) ∧ cable_flip(L, k, x) = word_xor(x, 2 ^ k)",
					By(same, CableFlipDef.At(L, i, x), CableFlipDef.At(L, k, x)))
				b.Show(
					"the flip at i changes bit i of x, the flip at k does not",
					By(
						Normalized,
						same,
						differ,
						flips,
						word_bits.BitOfXor.At(x, b.TermAs[Nat]("2 ^ i"), i),
						word_bits.BitOfXor.At(x, b.TermAs[Nat]("2 ^ k"), i),
						word_bits.BitPowTwo.At(i, i),
						word_bits.BitPowTwo.At(k, i)))
			}))
		a.Do(SplitConjAll(
			Case(
				"x has as many neighbours as there are bits, L",
				By(
					neighbours,
					distinct,
					simple_graph.DegreeDef,
					cardinality.CardImageInj,
					num_segment.FiniteBelowStrict.At(L),
					num_segment.CardBelowStrict.At(L))),
			Case(
				"the cable at d is an involution",
				By(inside, dBelow, CableFlipInvolution.At(L, d, x))),
			Case(
				"the slot opposite the opposite slot of j is j",
				ByArith(jBelow))))
	}),
})}

// CableFlipInvolution — on b-bit addresses the cable at a bit below b pairs every address
// with a different address below 2^b, and pairing twice gives the address back: the flip
// is the xor with 2^d, whose bits lie below b.
var CableFlipInvolution = cableFlipInvolutionThm{family.Add(registry.ProofEntry{
	Name: "CableFlipInvolution",
	Key:  "prop_84543589ff574145",
	Build: family.Theorem(Statement{
		Binders: "∀b d j:num.",
		Hypotheses: []string{
			"d < b",
			"j < 2 ^ b",
		},
		Conclusion: "cable_flip(b, d, j) < 2 ^ b ∧ " +
			"cable_flip(b, d, cable_flip(b, d, j)) = j ∧ " +
			"cable_flip(b, d, j) ≠ j",
	}, func(a *Argument, b, d, j *Expr[Nat], dBelow, jBelow Fact) {
		power := a.TermAs[Nat]("2 ^ d")
		flipped := a.TermAs[Nat]("word_xor(j, 2 ^ d)")
		toggle := a.Have(
			"below b, the flip at d is the xor with 2^d",
			"∀x:num. cable_flip(b, d, x) = word_xor(x, 2 ^ d)",
			By(dBelow, CableFlipDef))
		highClear := a.Have(
			"the flip has no bit at b or above: neither j nor 2^d has one",
			"∀i:num. ¬(b ≤ i) ∨ ¬word_bit(i, word_xor(j, 2 ^ d))",
			Derive(func(c *Argument) {
				i := c.FixAs[Nat]("i")
				notD := c.Have(
					"a bit at b or above is not bit d",
					"b ≤ i ⇒ i ≠ d",
					ByArith(dBelow))
				c.Show(
					"bit i of the xor is bit i of j against bit i of 2^d",
					By(
						notD,
						jBelow,
						word_bits.BitOfXor.At(j, power, i),
						word_bits.BitTrivial.At(b, j, i),
						word_bits.BitPowTwo.At(d, i)))
			}))
		twice := a.Have(
			"xor with 2^d twice restores every bit",
			"∀i:num. word_bit(i, word_xor(word_xor(j, 2 ^ d), 2 ^ d)) ⇔ word_bit(i, j)",
			a.ForEach(func(i *Expr[Nat]) Action {
				return By(word_bits.BitOfXor.At(flipped, power, i), word_bits.BitOfXor.At(j, power, i))
			}))
		a.Show(
			"the flip stays below 2^b, undoes itself, and moves j",
			Simp(Fwd(toggle)),
			By(
				highClear,
				twice,
				word_bits.BitsEqAll,
				word_bits.ClearBitsBound.At(a.TermAs[Nat]("j + 2 ^ d"), flipped, b),
				machine_word.WordXorDef.At(j, power),
				word_bits.BitwiseBinaryBound,
				word_bits.BitOfXor.At(j, power, d),
				word_bits.BitPowTwo.At(d, d)))
	}),
})}

// CableFlipHalves — the top cable of a (k+1)-bit cube joins j to j + 2^k, and every lower
// cable acts on each half as the cable of the k-bit cube, shifted by 2^k on the upper half.
var CableFlipHalves = cableFlipHalvesThm{family.Add(registry.ProofEntry{
	Name: "CableFlipHalves",
	Key:  "prop_abd735a485fccc83",
	Build: family.Theorem(Statement{
		Binders: "∀k j:num.",
		Hypotheses: []string{
			"j < 2 ^ k",
		},
		Conclusion: "cable_flip(k + 1, k, j) = j + 2 ^ k ∧ " +
			"cable_flip(k + 1, k, j + 2 ^ k) = j ∧ " +
			"(∀d:num. " +
			"    d < k ⇒ " +
			"    cable_flip(k + 1, d, j) = cable_flip(k, d, j) ∧ " +
			"    cable_flip(k + 1, d, j + 2 ^ k) = cable_flip(k, d, j) + 2 ^ k)",
	}, func(a *Argument, k, j *Expr[Nat], jBelow Fact) {
		top := a.TermAs[Nat]("2 ^ k")
		addsTop := a.Have(
			"below 2^k, xor with 2^k adds 2^k: the two share no bit",
			"∀x:num. x < 2 ^ k ⇒ word_xor(x, 2 ^ k) = x + 2 ^ k",
			Derive(func(c *Argument) {
				x := c.FixAs[Nat]("x")
				xBelow := c.Assume()
				disjoint := c.Have(
					"x and 2^k share no bit",
					"∀i:num. word_bit(i, word_and(x, 2 ^ k)) ⇔ word_bit(i, 0)",
					c.ForEach(func(i *Expr[Nat]) Action {
						return By(
							xBelow,
							word_bits.BitOfAnd.At(x, top, i),
							word_bits.BitPowTwo.At(k, i),
							word_bits.BitWordZero.At(i),
							word_bits.BitTrivial.At(k, x, i),
							nat_order.LessEqRefl)
					}))
				c.Show(
					"x + 2^k is twice the meet plus the xor",
					ByArith(
						disjoint,
						word_bits.BitsEqAll.At(c.TermAs[Nat]("word_and(x, 2 ^ k)"), c.TermAs[Nat]("0")),
						bit_arith.AddAndXor.At(x, top)))
			}))
		doubled := a.Have(
			"2^(k+1) is twice 2^k",
			"2 ^ (k + 1) = 2 * 2 ^ k",
			ByArith(nat_arith.PowAdd.At(a.TermAs[Nat]("2"), k, a.TermAs[Nat]("1"))))
		upward := a.Have(
			"the top cable sends j up by 2^k",
			"cable_flip(k + 1, k, j) = j + 2 ^ k",
			ByArith(jBelow, addsTop.At(j), CableFlipDef.At(a.TermAs[Nat]("k + 1"), k, j)))
		a.Do(SplitConjAll(
			Case(
				"the top cable sends j up by 2^k",
				By(upward)),
			Case(
				"and brings j + 2^k back down, being an involution",
				ByArith(jBelow, doubled, upward, CableFlipInvolution.At(a.TermAs[Nat]("k + 1"), k, j))),
			Case(
				"a lower cable is the k-bit cable on each half",
				Derive(func(c *Argument) {
					d := c.FixAs[Nat]("d")
					dBelow := c.Assume()
					same := c.Have(
						"below k both cables at d are the xor with 2^d",
						"∀x:num. cable_flip(k + 1, d, x) = word_xor(x, 2 ^ d) ∧ cable_flip(k, d, x) = word_xor(x, 2 ^ d)",
						c.ForEach(func(x *Expr[Nat]) Action {
							return ByArith(dBelow, CableFlipDef.At(c.TermAs[Nat]("k + 1"), d, x), CableFlipDef.At(k, d, x))
						}))
					lowFlip := c.TermAs[Nat]("word_xor(j, 2 ^ d)")
					commute := c.Have(
						"xor with 2^k and with 2^d commute",
						"∀i:num. "+
							"    word_bit(i, word_xor(word_xor(j, 2 ^ k), 2 ^ d)) ⇔ "+
							"    word_bit(i, word_xor(word_xor(j, 2 ^ d), 2 ^ k))",
						c.ForEach(func(i *Expr[Nat]) Action {
							power := c.TermAs[Nat]("2 ^ d")
							return By(
								word_bits.BitOfXor.At(c.TermAs[Nat]("word_xor(j, 2 ^ k)"), power, i),
								word_bits.BitOfXor.At(j, top, i),
								word_bits.BitOfXor.At(lowFlip, top, i),
								word_bits.BitOfXor.At(j, power, i))
						}))
					stays := c.Have(
						"the lower flip of j stays below 2^k",
						"word_xor(j, 2 ^ d) < 2 ^ k",
						By(Normalized, same.At(j), jBelow, dBelow, CableFlipInvolution.At(k, d, j)))
					c.Show(
						"on the upper half the flip at d is shifted by 2^k",
						Simp(Fwd(same)),
						By(
							commute,
							stays,
							jBelow,
							addsTop.At(j),
							addsTop.At(lowFlip),
							word_bits.BitsEqAll.At(
								c.TermAs[Nat]("word_xor(word_xor(j, 2 ^ k), 2 ^ d)"),
								c.TermAs[Nat]("word_xor(word_xor(j, 2 ^ d), 2 ^ k)"))))
				})),
		))
	}),
})}

// CableVoteHalves — a vote at a cable below k on a (k+1)-bit cube is the k-bit vote on the
// lower half, and on the upper half the k-bit vote of the signal and directions shifted
// down by 2^k.
var CableVoteHalves = cableVoteHalvesThm{family.Add(registry.ProofEntry{
	Name: "CableVoteHalves",
	Key:  "prop_dfa8653d653c547d",
	Build: family.Theorem(Statement{
		Binders: "∀k d:num. ∀s q:(num → bool). ∀j:num.",
		Hypotheses: []string{
			"d < k",
			"j < 2 ^ k",
		},
		Conclusion: "(cable_vote(k + 1, d, s, q, j) ⇔ cable_vote(k, d, s, q, j)) ∧ " +
			"(cable_vote(k + 1, d, s, q, j + 2 ^ k) ⇔ " +
			"    cable_vote(k, d, λi:num. s(i + 2 ^ k), λi:num. q(i + 2 ^ k), j))",
	}, func(a *Argument, k, d *Expr[Nat], s, q *Expr[Set[Nat]], j *Expr[Nat], dBelow, jBelow Fact) {
		a.Show(
			"each vote reads its partner, and the partners match half by half",
			Simp(Fwd(CableVoteDef)),
			By(dBelow, jBelow, CableFlipHalves.At(k, j)))
	}),
})}
