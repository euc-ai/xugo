package disk_compression

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_compression/disk_knit"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_compression/knit_reset"
	"github.com/euc-ai/xugo/library/proofs/iterate/int/int_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/registry"
)

// TrimCopies — the copies of the records of one slab at the last round: when the records of a
// knit have heat at most K, weights of size at most two to the heat plus one times the
// width w, and number at most 2^((K + 1)·w), each record of weight g is replaced by |g| copies
// of weight ±1 (SignCopies), at most 2^(2(K + 1)·w) in all. A copy carries the sockets of its
// record labelled, by 0 where the record has four distinct sockets and by 1 + the port
// elsewhere, so that every copy has four distinct sockets; the copies form a knit whatever
// the labels (FullKnitSound), and their sockets are coded beside their reverses below eight
// times their number (SocketPairCodes), which the width W leaves room for.
var TrimCopies = trimCopiesThm{family.Add(registry.ProofEntry{
	Name: "TrimCopies",
	Key:  "prop_707f8e9ed16d7110",
	Reading: "The slab has n terminals and the records j < r, with terminal labels τ, heats " +
		"θ, sockets κ and weights g. The copy i < m lies over the record π(i), weighs γ(i), and " +
		"carries at the port p the label ℓ(i, p) and the socket «socket»(κ, π, ℓ, i, p); ν " +
		"codes the sockets of the copies and their reverses. «trimmed» collects what the trim " +
		"reads of them: their number and their codes fit 2^W, the weights of the copies over a " +
		"record add up to its weight, and the copies are a knit with four distinct sockets each.",
	Build: family.Theorem(Statement{
		Binders: "∀K w W r n:num. ∀τ θ:(num → num). ∀κ:(num → num → prod(num, num)). ∀g:(num → int).",
		Hypotheses: []string{
			"2 * ((K + 1) * w) + 3 ≤ W",
			"disk_knit({j:num | j < r}, n, τ, κ)",
			"∀j:num. j < r ⇒ θ(j) ≤ K ∧ |g(j)| ≤ int_of_num(2 ^ ((θ(j) + 1) * w))",
			"card({j:num | j < r ∧ θ(j) ≤ K}) ≤ 2 ^ ((K + 1) * w)",
		},
		Conclusion: "∃m:num. " +
			"∃π:(num → num). " +
			"∃γ:(num → int). " +
			"∃ℓ:(num → num → num). " +
			"∃ν:(prod(prod(num, num), prod(num, num)) → num). " +
			"    «trimmed»(W, r, n, τ, κ, g, m, π, γ, ℓ, ν)",
	},
		func(
			a *Argument,
			K, w, W, r, n *Expr[Nat],
			τ, θ *Arrow[Nat, Nat],
			κ *Arrow2[Nat, Nat, Prod[Nat, Nat]],
			g *Arrow[Nat, Int],
			fits, knit, heat, count Fact,
		) {
			two := a.TermAs[Nat]("2")
			exponent := a.TermAs[Nat]("(K + 1) * w")
			all := a.Have(
				"every record has heat at most K",
				"{j:num | j < r ∧ θ(j) ≤ K} = {j:num | j < r}",
				BySets(heat))
			few := a.Have(
				"so the slab has at most 2^((K + 1)·w) records",
				"r ≤ 2 ^ ((K + 1) * w)",
				By(count, all, num_segment.CardBelowStrict.At(r)))
			light := a.Have(
				"and each of them weighs at most 2^((K + 1)·w)",
				"∀j:num. j < r ⇒ |g(j)| ≤ int_of_num(2 ^ ((K + 1) * w))",
				Derive(func(b *Argument) {
					j := b.FixAs[Nat]("j")
					below := b.Assume()
					b.Show(
						"its heat is at most K, and the powers of two grow with the exponent",
						ByArith(heat.At(j), below, nat_order.PowTwoMonotone.At(b.TermAs[Nat]("(θ(j) + 1) * w"), exponent)))
				}))
			m, π, γ, signs := a.Unpack3As[Nat, Fun[Nat, Nat], Fun[Nat, Int]](
				GroupPremises(light, At(int_sum.SignCopies, r, a.TermAs[Nat]("2 ^ ((K + 1) * w)"), g)),
				"m",
				"π",
				"γ")
			copies := a.Conjuncts(
				signs,
				"the copies number at most the records times the largest weight",
				"each lies over a record and weighs at most 1",
				"and the weights of the copies over a record add up to its weight")
			number, lies, sums := copies[0], copies[1], copies[2]
			twice := a.Have(
				"twice the exponent",
				"(K + 1) * w + (K + 1) * w = 2 * ((K + 1) * w)",
				ByArith())
			square := a.Have(
				"so the copies number at most 2^(2(K + 1)·w)",
				"m ≤ 2 ^ (2 * ((K + 1) * w))",
				ByArith(number, few, twice, nat_arith.PowAdd.At(two, exponent, exponent)))
			room := a.Have(
				"and eight times their number fits the width W",
				"8 * m ≤ 2 ^ W",
				ByArith(
					square,
					fits,
					nat_arith.PowAdd.At(two, a.TermAs[Nat]("2 * ((K + 1) * w)"), a.TermAs[Nat]("3")),
					nat_order.PowTwoMonotone.At(a.TermAs[Nat]("2 * ((K + 1) * w) + 3"), W)))
			ℓ, labelled := a.LetAs[Fun2[Nat, Nat, Nat]](
				"ℓ", "λi:num. λp:num. COND(injective_on({q:num | q < 4}, κ(π(i))), 0, 1 + p)")
			labels := a.Have(
				"the label is 0 over a record with four distinct sockets, and 1 + the port elsewhere",
				"∀i p:num. "+
					"    (injective_on({q:num | q < 4}, κ(π(i))) ⇒ ℓ(i, p) = 0) ∧ "+
					"    (¬injective_on({q:num | q < 4}, κ(π(i))) ⇒ ℓ(i, p) = 1 + p)",
				By(labelled))
			zero := a.Have(
				"so the label is 0 over a record with four distinct sockets",
				"∀i p:num. injective_on({q:num | q < 4}, κ(π(i))) ⇒ ℓ(i, p) = 0",
				By(labels))
			distinct := a.Have(
				"every copy carries four distinct sockets",
				"∀i:num. injective_on({q:num | q < 4}, «socket»(κ, π, ℓ, i))",
				Derive(func(b *Argument) {
					i := b.FixAs[Nat]("i")
					b.Do(Simp(Fwd(functions.InjectiveOnDef)))
					x := b.FixAs[Nat]("x")
					y := b.FixAs[Nat]("y")
					same := b.Simplified(b.Assume(), Fwd(disk_knit.SocketLabelEq))
					b.Cases(b.TermAs[Bool]("injective_on({q:num | q < 4}, κ(π(i)))"))
					b.When(
						"over a record with four distinct sockets, the sockets below tell the ports apart",
						func(c *Argument, apart Fact) {
							c.Show(
								"the record carries the one socket below at one port only",
								By(c.Unfolded(apart, functions.InjectiveOnDef).At(x, y), same))
						})
					b.Otherwise(
						"elsewhere the labels 1 + x and 1 + y tell them apart",
						func(c *Argument, shared Fact) {
							c.Show(
								"the two labels are equal",
								ByArith(shared, labels.At(i, x), labels.At(i, y), same))
						})
				}))
			over := a.Have(
				"the copies lie over the records",
				"image(π, {i:num | i < m}) ⊆ {j:num | j < r}",
				BySets(lies))
			knitAbove := a.Have(
				"so they form a knit, whatever their labels",
				"disk_knit({i:num | i < m}, n, λi:num. τ(π(i)), «socket»(κ, π, ℓ))",
				By(
					knit,
					over,
					At(
						knit_reset.FullKnitSound,
						a.TermAs[Set[Nat]]("{j:num | j < r}"),
						n,
						τ,
						κ,
						a.TermAs[Set[Nat]]("{i:num | i < m}"),
						π,
						ℓ)))
			numbers := a.TermAs[Set[Nat]]("{j:num | j < m}")
			segment := a.Have(
				"the numbers of the copies are finitely many, and the part to code is all of them",
				"finite({j:num | j < m}) ∧ {j:num | j < m} ⊆ {j:num | j < m}",
				BySets(num_segment.FiniteBelowStrict.At(m)))
			ν, coding := a.UnpackAs[Fun[Prod[Prod[Nat, Nat], Prod[Nat, Nat]], Nat]](
				GroupPremises(
					segment,
					At(
						knit_reset.SocketPairCodes,
						numbers,
						numbers,
						a.TermAs[Fun2[Nat, Nat, Prod[Prod[Nat, Nat], Prod[Nat, Nat]]]]("«socket»(κ, π, ℓ)"))),
				"ν")
			codes := a.Conjuncts(
				coding,
				"ν is one-to-one on the sockets of the copies and their reverses",
				"its codes lie below eight times the number of copies",
				"the part being all the copies")
			injective, belowEight := codes[0], codes[1]
			spelled := a.Have(
				"the sockets of the copies and their reverses, read at the numbers below m",
				"{«socket»(κ, π, ℓ, j, p) | j:num, p:num | j ∈ {j:num | j < m} ∧ p < 4} ∪ "+
					"{pair_swap(«socket»(κ, π, ℓ, j, p)) | j:num, p:num | j ∈ {j:num | j < m} ∧ p < 4} = "+
					"«sockets»(κ, π, ℓ, m)",
				BySets())
			oneToOne := a.Have(
				"the code is one-to-one on them",
				"injective_on(«sockets»(κ, π, ℓ, m), ν)",
				By(spelled, injective))
			coded := a.Have(
				"and its codes fit the width W",
				"∀k:prod(prod(num, num), prod(num, num)). k ∈ «sockets»(κ, π, ℓ, m) ⇒ ν(k) < 2 ^ W",
				Derive(func(b *Argument) {
					b.FixAs[Prod[Prod[Nat, Nat], Prod[Nat, Nat]]]("k")
					socket := b.Assume()
					bound := b.Have(
						"the code of a socket lies below eight times the number of copies",
						"ν(k) < 8 * card({j:num | j < m})",
						By(spelled, socket, belowEight))
					b.Show(
						"which fits the width",
						ByArith(bound, room, num_segment.CardBelowStrict.At(m)))
				}))
			a.Take(m)
			a.Take(π)
			a.Take(γ)
			a.Take(ℓ)
			a.Take(ν)
			a.Show(
				"the copies, their knit and their codes",
				SplitConjAll(
					Case(
						"the copies fit the width",
						ByArith(room)),
					Case(
						"each lies over a record and weighs at most 1",
						By(lies)),
					Case(
						"their weights over a record add up to its weight",
						By(sums)),
					Case(
						"the label is 0 over a record with four distinct sockets",
						By(zero)),
					Case(
						"every copy carries four distinct sockets",
						By(distinct)),
					Case(
						"the copies form a knit",
						By(knitAbove)),
					Case(
						"their sockets are coded one-to-one beside their reverses",
						By(oneToOne)),
					Case(
						"below 2^W",
						By(coded))))
		}),
})}
