package port_map

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// SocketMatchTransfer — a port map μ on V that joins the sockets read through a map π of V into U
// agrees, through π, with a port map τ on U joining the same sockets, once those are one-to-one on
// the darts of U: π carries each dart of V with its mate to a dart of U with its mate. Carried to
// U, the mate of a dart under μ carries the reversed socket, as does its τ-mate there, and one dart
// of U alone carries it.
var SocketMatchTransfer = socketMatchTransferThm{family.Add(registry.ProofEntry{
	Name: "SocketMatchTransfer",
	Key:  "prop_41c1760177f25a0",
	Build: family.Theorem(Statement{
		Binders: "∀U V:set(num). " +
			"∀τ μ:(prod(num, num) → prod(num, num)). " +
			"∀π:(num → num). " +
			"∀κ:(prod(num, num) → prod(B, B)). " +
			"∀d:prod(num, num).",
		Hypotheses: []string{
			"port_map_on(U, τ)",
			"port_map_on(V, μ)",
			"image(π, V) ⊆ U",
			"injective_on(port_darts(U), κ)",
			"∀e:prod(num, num). e ∈ port_darts(U) ⇒ κ(τ(e)) = pair_swap(κ(e))",
			"∀e:prod(num, num). " +
				"    e ∈ port_darts(V) ⇒ κ(port_dart_map(π, μ(e))) = pair_swap(κ(port_dart_map(π, e)))",
			"d ∈ port_darts(V)",
		},
		Conclusion: "port_dart_map(π, μ(d)) = τ(port_dart_map(π, d))",
	},
		func(
			a *Argument,
			U, V *Expr[Set[Nat]],
			τ, μ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
			π *Arrow[Nat, Nat],
			κ *Arrow[Prod[Nat, Nat], Prod[B, B]],
			d *Expr[Prod[Nat, Nat]],
			onU, onV, into, oneToOne, joinsU, joinsV, inV Fact,
		) {
			moved := a.TermAs[Prod[Nat, Nat]]("port_dart_map(π, d)")
			darts := a.Have(
				"π carries the darts of V to darts of U",
				"∀e:prod(num, num). e ∈ port_darts(V) ⇒ port_dart_map(π, e) ∈ port_darts(U)",
				BySets(into, PortDartMember, PortDartMapDef, set_basic.InImage, pairs.Fst, pairs.Snd))
			mates := a.Have(
				"the mate of d under μ is a dart of V, and that of its image under τ a dart of U",
				"μ(d) ∈ port_darts(V) ∧ τ(port_dart_map(π, d)) ∈ port_darts(U)",
				By(onU, onV, inV, darts, PortMapOnDef))
			a.Show(
				"both carry the reversed socket, which one dart of U alone carries",
				By(
					joinsU.At(moved),
					joinsV.At(d),
					inV,
					darts,
					mates,
					a.Unfolded(oneToOne, functions.InjectiveOnDef).At(
						a.TermAs[Prod[Nat, Nat]]("port_dart_map(π, μ(d))"),
						a.TermAs[Prod[Nat, Nat]]("τ(port_dart_map(π, d))"))))
		}),
})}
