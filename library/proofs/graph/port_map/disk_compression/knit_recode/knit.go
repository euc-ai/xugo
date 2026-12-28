package knit_recode

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_compression/disk_knit"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

// KnitRecode — a knit stays a knit when its sockets are recoded: each socket is replaced by the
// code of the socket beside the code of its reverse, under a coding that is one-to-one on the
// sockets of the records and their reverses. It is the transport of a knit (KnitTransport) along
// the records listing themselves: coding a socket beside its reverse turns reversing the socket
// into swapping the two codes, and two sockets of R or reverses of them with one pair of codes have
// one first code, so are one socket.
var KnitRecode = knitRecodeThm{family.Add(registry.ProofEntry{
	Name: "KnitRecode",
	Key:  "prop_e6b74d4b00fc1132",
	Build: family.Theorem(Statement{
		Binders: "∀R:set(A). ∀n:num. ∀τ:(A → num). ∀κ:(A → num → prod(B, B)). ∀c:(prod(B, B) → C).",
		Hypotheses: []string{
			"disk_knit(R, n, τ, κ)",
			"injective_on(«sockets»(R), c)",
		},
		Conclusion: "disk_knit(R, n, τ, «coded»)",
		Abbrev: Abbrev{
			{Name: "sockets", Text: "λX:set(A). " +
				"    {κ(j, p) | j:A, p:num | j ∈ X ∧ p < 4} ∪ {pair_swap(κ(j, p)) | j:A, p:num | j ∈ X ∧ p < 4}"},
			{Name: "coded", Text: "λj:A. λp:num. (c(κ(j, p)), c(pair_swap(κ(j, p))))"},
		},
	},
		func(
			a *Argument,
			R *Expr[Set[A]],
			n *Expr[Nat],
			τ *Arrow[A, Nat],
			κ *Arrow2[A, Nat, Prod[B, B]],
			c *Arrow[Prod[B, B], C],
			knit, coding Fact,
		) {
			sockets := a.TermAs[Set[Prod[B, B]]]("«sockets»(R)")
			code := a.TermAs[Fun[Prod[B, B], Prod[C, C]]]("λk:prod(B, B). (c(k), c(pair_swap(k)))")
			itself := a.TermAs[Fun[A, A]]("λj:A. j")
			listed := a.Have(
				"R lists itself one-to-one",
				"bijective_on(R, R, λj:A. j)",
				By(functions.BijectiveOnDef, functions.InjectiveOnDef, set_image.ImageIdentity.At(R)))
			swaps := a.Have(
				"the code of a reversed socket is the code of the socket, swapped",
				"∀k:prod(B, B). (c(pair_swap(k)), c(pair_swap(pair_swap(k)))) = pair_swap((c(k), c(pair_swap(k))))",
				Derive(func(b *Argument) {
					b.FixAs[Prod[B, B]]("k")
					b.Show(
						"a socket reversed twice is the socket, and reversing a pair swaps it",
						Simp(Fwd(pairs.PairSwapSwap)),
						By(pairs.PairSwapDef.At(b.TermAs[Prod[C, C]]("(c(k), c(pair_swap(k)))")), pairs.Fst, pairs.Snd))
				}))
			apart := a.Have(
				"the codes tell the sockets of R and their reverses apart",
				"injective_on(«sockets»(R), λk:prod(B, B). (c(k), c(pair_swap(k))))",
				Simp(Fwd(functions.InjectiveOnDef)),
				Derive(func(b *Argument) {
					b.FixAs[Prod[B, B]]("x")
					b.FixAs[Prod[B, B]]("y")
					same := b.Assume()
					b.Show(
						"their first codes agree, and c tells them apart",
						By(same, coding, functions.InjectiveOnDef.At(sockets, c), pairs.PairEq))
				}))
			a.Show(
				"so the recoded records form a knit (KnitTransport)",
				By(knit, listed, swaps, apart, disk_knit.KnitTransport.At(R, R, n, τ, τ, κ, itself, code)))
		}),
})}
