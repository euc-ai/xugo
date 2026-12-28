// swap.go — exchanging the two components of a pair. `pair_swap(p)` is
// `(snd(p), fst(p))`, a map from prod(A, B) to prod(B, A). Swapping twice
// gives the pair back, so two pairs with one swap are one pair; and a pair
// whose components have one type is its own swap exactly when the two
// components agree.

package pairs

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/registry"
)

// PairSwapDef — `pair_swap(p)`: the pair p with its two components
// exchanged, `(snd(p), fst(p))`.
var PairSwapDef = pairSwapDefThm{family.Define(registry.DefEntry{
	Name:  "PairSwapDef",
	Key:   "prop_e6db998842d85a76",
	Deps:  []registry.EntryLike{PairDef, FstDef, SndDef},
	Const: "pair_swap",
	Type:  "prod(A, B) → prod(B, A)",
	Equations: []string{
		"∀p:prod(A, B). pair_swap(p) = (snd(p), fst(p))",
	},
})}

// PairSwapSwap — swapping twice gives the pair back: the swap of
// `(snd(p), fst(p))` takes its second component first, which is fst(p), and
// its first second, which is snd(p), and `(fst(p), snd(p))` is p (PairEta).
var PairSwapSwap = pairSwapSwapThm{family.Add(registry.ProofEntry{
	Name: "PairSwapSwap",
	Key:  "prop_e87b113ba2b40b1c",
	Build: family.Theorem("∀p:prod(A, B). pair_swap(pair_swap(p)) = p",
		func(a *Argument, p *Expr[Prod[A, B]]) {
			first := a.TermAs[A]("fst(p)")
			second := a.TermAs[B]("snd(p)")
			a.Show(
				"the swap of (snd(p), fst(p)) is (fst(p), snd(p)), which is p",
				Unfold(PairSwapDef),
				By(Normalized, Fst.At(second, first), Snd.At(second, first), PairEta.At(p)))
		}),
})}

// PairSwapEq — two pairs with one swap are one pair: each is the swap of
// its own swap (PairSwapSwap), so the swap of the equal swaps is p on one
// side and q on the other.
var PairSwapEq = pairSwapEqThm{family.Add(registry.ProofEntry{
	Name: "PairSwapEq",
	Key:  "prop_4588d804c872a74f",
	Build: family.Theorem("∀p q:prod(A, B). pair_swap(p) = pair_swap(q) ⇔ p = q",
		func(a *Argument, p, q *Expr[Prod[A, B]]) {
			a.Show(
				"p and q are the swaps of their swaps, so equal swaps give equal pairs",
				By(PairSwapSwap.At(p), PairSwapSwap.At(q)))
		}),
})}

// PairSwapFixed — a pair of two components of one type is its own swap
// exactly when the components agree: `(snd(p), fst(p)) = (fst(p), snd(p))`
// says, component by component (PairEq), that snd(p) = fst(p) and
// fst(p) = snd(p).
var PairSwapFixed = pairSwapFixedThm{family.Add(registry.ProofEntry{
	Name: "PairSwapFixed",
	Key:  "prop_afd57512e1f61c1a",
	Build: family.Theorem("∀p:prod(A, A). pair_swap(p) = p ⇔ fst(p) = snd(p)",
		func(a *Argument, p *Expr[Prod[A, A]]) {
			a.Show(
				"(snd(p), fst(p)) and (fst(p), snd(p)) agree componentwise exactly when fst(p) = snd(p)",
				Unfold(PairSwapDef),
				By(Normalized, PairEq, PairEta))
		}),
})}
