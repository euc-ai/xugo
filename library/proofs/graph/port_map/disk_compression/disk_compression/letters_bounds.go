package disk_compression

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_compression/disk_knit"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/words/word_bits"
	"github.com/euc-ai/xugo/library/registry"
)

// LetterBounds — a record with four distinct sockets, in a slab whose sockets are coded
// one-to-one beside their reverses, has socket and terminal letters of absolute value at most 1,
// and at most nine of them are not zero. The socket letter at a code counts the ports of the
// record whose socket has that code, less those whose reversed socket has it: each count is at
// most one (cardinality.CardFibreInj), and the letter vanishes off the eight codes of the
// record's sockets and reverses. The terminal letter is an indicator, of the one position that
// the record's terminal label and bit name.
var LetterBounds = letterBoundsThm{family.Add(registry.ProofEntry{
	Name: "LetterBounds",
	Key:  "prop_b329d5123a44be0",
	Reading: "The slab has n terminals and the records j < r, with terminal labels τ, bits β " +
		"and sockets κ; ν codes its sockets and their reverses by numbers, whose letters are " +
		"socket_letter(κ, ν, j, ℓ) at the code ℓ and terminal_letter(τ, β, j, k) at the position k.",
	Build: family.Theorem(Statement{
		Binders: "∀W n r:num. " +
			"∀τ β:(num → num). " +
			"∀κ:(num → num → prod(B, B)). " +
			"∀ν:(prod(B, B) → num). " +
			"∀j:num.",
		Hypotheses: []string{
			"j < r",
			"injective_on({p:num | p < 4}, κ(j))",
			"injective_on({κ(i, p) | i:num, p:num | i < r ∧ p < 4} ∪ " +
				"    {pair_swap(κ(i, p)) | i:num, p:num | i < r ∧ p < 4}, " +
				"    ν)",
		},
		Conclusion: "(∀ℓ:num. |socket_letter(κ, ν, j, ℓ)| ≤ int_of_num(1)) ∧ " +
			"(∀k:num. |terminal_letter(τ, β, j, k)| ≤ int_of_num(1)) ∧ " +
			"card({ℓ:num | ℓ < 2 ^ W ∧ socket_letter(κ, ν, j, ℓ) ≠ int_of_num(0)}) + " +
			"card({k:num | k < 2 * n ∧ terminal_letter(τ, β, j, k) ≠ int_of_num(0)}) ≤ " +
			"9",
	}, func(
		a *Argument,
		W, n, r *Expr[Nat],
		τ, β *Arrow[Nat, Nat],
		κ *Arrow2[Nat, Nat, Prod[B, B]],
		ν *Arrow[Prod[B, B], Nat],
		j *Expr[Nat],
		record, distinct, coded Fact,
	) {
		four := a.TermAs[Nat]("4")
		ports := a.TermAs[Set[Nat]]("{p:num | p < 4}")
		code := a.TermAs[Fun[Nat, Nat]]("λp:num. ν(κ(j, p))")
		reverseCode := a.TermAs[Fun[Nat, Nat]]("λp:num. ν(pair_swap(κ(j, p)))")
		_, socketsDef := a.LetAs[Set[Prod[B, B]]](
			"K",
			"{κ(i, p) | i:num, p:num | i < r ∧ p < 4} ∪ {pair_swap(κ(i, p)) | i:num, p:num | i < r ∧ p < 4}")
		carried := a.Have(
			"the sockets of j and their reverses are among the coded sockets K",
			"∀p:num. p < 4 ⇒ κ(j, p) ∈ K ∧ pair_swap(κ(j, p)) ∈ K",
			BySets(record, socketsDef))
		apart := a.Unfolded(distinct, functions.InjectiveOnDef)
		faithful := a.Unfolded(coded, functions.InjectiveOnDef)
		codes := a.Have(
			"the codes of the sockets of j are distinct",
			"injective_on({p:num | p < 4}, λp:num. ν(κ(j, p)))",
			Simp(Fwd(functions.InjectiveOnDef)),
			Derive(func(b *Argument) {
				x := b.FixAs[Nat]("x")
				y := b.FixAs[Nat]("y")
				equal := b.Assume()
				b.Show(
					"equal codes are of equal sockets, at one port",
					By(
						equal,
						carried.At(x),
						carried.At(y),
						apart.At(x, y),
						faithful.At(b.TermAs[Prod[B, B]]("κ(j, x)"), b.TermAs[Prod[B, B]]("κ(j, y)"))))
			}))
		reverses := a.Have(
			"and so are the codes of their reverses",
			"injective_on({p:num | p < 4}, λp:num. ν(pair_swap(κ(j, p))))",
			Simp(Fwd(functions.InjectiveOnDef)),
			Derive(func(b *Argument) {
				x := b.FixAs[Nat]("x")
				y := b.FixAs[Nat]("y")
				equal := b.Assume()
				b.Show(
					"equal codes are of equal reverses, so of equal sockets, at one port",
					By(
						equal,
						carried.At(x),
						carried.At(y),
						apart.At(x, y),
						faithful.At(
							b.TermAs[Prod[B, B]]("pair_swap(κ(j, x))"),
							b.TermAs[Prod[B, B]]("pair_swap(κ(j, y))")),
						pairs.PairSwapEq))
			}))
		small := a.Have(
			"a socket letter is the difference of two counts that are at most 1",
			"∀ℓ:num. |socket_letter(κ, ν, j, ℓ)| ≤ int_of_num(1)",
			a.ForEach(func(ℓ *Expr[Nat]) Action {
				return ByArith(
					At(disk_knit.SocketLetterDef, κ, ν, j, ℓ),
					reverses,
					codes,
					cardinality.CardFibreInj.At(ports, code, ℓ),
					cardinality.CardFibreInj.At(ports, reverseCode, ℓ))
			}))
		bits := a.Have(
			"a terminal letter is an indicator",
			"∀k:num. |terminal_letter(τ, β, j, k)| ≤ int_of_num(1)",
			Derive(func(b *Argument) {
				k := b.FixAs[Nat]("k")
				b.Show(
					"which is 0 or 1",
					ByArith(
						At(disk_knit.TerminalLetterDef, τ, β, j, k),
						word_bits.BitValueBound.At(b.TermAs[Bool]("τ(j) = div(k, 2) + 1 ∧ β(j) = rem(k, 2)"))))
			}))
		hit := a.Have(
			"a socket letter that is not zero is at the code of a socket of j or of a reverse",
			Statement{
				Binders: "∀ℓ:num.",
				Hypotheses: []string{
					"socket_letter(κ, ν, j, ℓ) ≠ int_of_num(0)",
				},
				Conclusion: "(∃p:num. p < 4 ∧ ν(κ(j, p)) = ℓ) ∨ (∃p:num. p < 4 ∧ ν(pair_swap(κ(j, p))) = ℓ)",
			},
			Derive(func(b *Argument) {
				ℓ := b.FixAs[Nat]("ℓ")
				nonzero := b.Assume()
				counted := b.Have(
					"one of its two counts is not zero",
					"card({p:num | p < 4 ∧ ν(κ(j, p)) = ℓ}) ≠ 0 ∨ "+
						"card({p:num | p < 4 ∧ ν(pair_swap(κ(j, p))) = ℓ}) ≠ 0",
					ByArith(nonzero, At(disk_knit.SocketLetterDef, κ, ν, j, ℓ)))
				b.Show(
					"and the set it counts has a port",
					By(
						counted,
						cardinality.CardNonzeroHasPoint.At(b.TermAs[Set[Nat]]("{p:num | p < 4 ∧ ν(κ(j, p)) = ℓ}")),
						cardinality.CardNonzeroHasPoint.At(
							b.TermAs[Set[Nat]]("{p:num | p < 4 ∧ ν(pair_swap(κ(j, p))) = ℓ}"))))
			}))
		letters, lettersDef := a.LetAs[Set[Nat]](
			"L",
			"image(λp:num. ν(κ(j, p)), {p:num | p < 4}) ∪ "+
				"image(λp:num. ν(pair_swap(κ(j, p))), {p:num | p < 4})")
		direct := a.TermAs[Set[Nat]]("image(λp:num. ν(κ(j, p)), {p:num | p < 4})")
		reversed := a.TermAs[Set[Nat]](
			"image(λp:num. ν(pair_swap(κ(j, p))), {p:num | p < 4})")
		inside := a.Have(
			"so the socket letters vanish off the codes L of the sockets of j and of their reverses",
			"{ℓ:num | ℓ < 2 ^ W ∧ socket_letter(κ, ν, j, ℓ) ≠ int_of_num(0)} ⊆ L",
			BySets(hit, lettersDef))
		few := a.Have(
			"four ports give at most eight such codes",
			"finite(L) ∧ card(L) ≤ 8",
			ByArith(
				lettersDef,
				cardinality.CardUnionLe.At(direct, reversed),
				cardinality.CardImageLe.At(code, ports),
				cardinality.CardImageLe.At(reverseCode, ports),
				finite_set.FiniteImage.At(code, ports),
				finite_set.FiniteImage.At(reverseCode, ports),
				finite_set.FiniteUnion.At(direct, reversed),
				num_segment.FiniteBelowStrict.At(four),
				num_segment.CardBelowStrict.At(four)))
		own := a.Have(
			"a terminal letter that is not zero is at the terminal label and bit of j",
			"∀k:num. terminal_letter(τ, β, j, k) ≠ int_of_num(0) ⇒ τ(j) = div(k, 2) + 1 ∧ β(j) = rem(k, 2)",
			Derive(func(b *Argument) {
				k := b.FixAs[Nat]("k")
				nonzero := b.Assume()
				lit := b.Have(
					"its indicator is not zero",
					"bit_value(τ(j) = div(k, 2) + 1 ∧ β(j) = rem(k, 2)) ≠ 0",
					ByArith(nonzero, At(disk_knit.TerminalLetterDef, τ, β, j, k)))
				b.Show(
					"so the condition it indicates holds",
					By(lit, word_bits.BitValueEqZero.At(b.TermAs[Bool]("τ(j) = div(k, 2) + 1 ∧ β(j) = rem(k, 2)"))))
			}))
		place := a.Have(
			"which is one position, twice the label less one plus the bit",
			"∀k:num. terminal_letter(τ, β, j, k) ≠ int_of_num(0) ⇒ k = 2 * (τ(j) - 1) + β(j)",
			Derive(func(b *Argument) {
				k := b.FixAs[Nat]("k")
				nonzero := b.Assume()
				b.Show(
					"k is twice its half plus its parity",
					ByArith(nonzero, own.At(k)))
			}))
		single := a.Have(
			"so the terminal letters vanish off that position",
			"{k:num | k < 2 * n ∧ terminal_letter(τ, β, j, k) ≠ int_of_num(0)} ⊆ {2 * (τ(j) - 1) + β(j)}",
			BySets(place))
		one := a.Have(
			"and at most one of them is not zero",
			"card({k:num | k < 2 * n ∧ terminal_letter(τ, β, j, k) ≠ int_of_num(0)}) ≤ 1",
			By(
				single,
				cardinality.AtMostOneIffInSingleton.At(
					a.TermAs[Set[Nat]]("{k:num | k < 2 * n ∧ terminal_letter(τ, β, j, k) ≠ int_of_num(0)}"))))
		a.Show(
			"at most eight socket letters and one terminal letter are not zero",
			ByArith(
				small,
				bits,
				one,
				inside,
				few,
				cardinality.CardSubset.At(
					a.TermAs[Set[Nat]]("{ℓ:num | ℓ < 2 ^ W ∧ socket_letter(κ, ν, j, ℓ) ≠ int_of_num(0)}"), letters)))
	}),
})}
