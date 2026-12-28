package disk_knit

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/registry"
)

// SocketLabelSwap — reversing a labelled socket labels the reversed socket: both keys keep the
// label.
var SocketLabelSwap = socketLabelSwapThm{family.Add(registry.ProofEntry{
	Name: "SocketLabelSwap",
	Key:  "prop_89787095b9b97227",
	Build: family.Theorem("∀k:prod(B, B). ∀ℓ:num. "+
		"    pair_swap(socket_label(k, ℓ)) = socket_label(pair_swap(k), ℓ)",
		func(a *Argument, k *Expr[Prod[B, B]], ℓ *Expr[Nat]) {
			a.Show(
				"both sides pair the second key with ℓ and then the first",
				Simp(Fwd(SocketLabelDef), Fwd(pairs.PairSwapDef), Fwd(pairs.Fst), Fwd(pairs.Snd)),
				Refl())
		}),
})}

// SocketLabelEq — labelled sockets are equal exactly when the sockets and the labels are.
var SocketLabelEq = socketLabelEqThm{family.Add(registry.ProofEntry{
	Name: "SocketLabelEq",
	Key:  "prop_f8ce69343fd4b7ca",
	Build: family.Theorem("∀k k':prod(B, B). ∀ℓ ℓ':num. "+
		"    socket_label(k, ℓ) = socket_label(k', ℓ') ⇔ k = k' ∧ ℓ = ℓ'",
		func(a *Argument, k, k2 *Expr[Prod[B, B]], ℓ, ℓ2 *Expr[Nat]) {
			a.Show(
				"a pair of pairs is equal exactly when its four keys are, and a socket is its two keys",
				Simp(Fwd(SocketLabelDef), Fwd(pairs.PairEq)),
				By(pairs.PairEta.At(k), pairs.PairEta.At(k2)))
		}),
})}
