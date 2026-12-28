package initial_kit

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_compression/disk_knit"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/port_map"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/registry"
)

// PatchConfigurationCopy — a configuration of the dart knit of a disk patch U is a copy of U: a
// finite set S of numbered records whose sockets balance, holding exactly one root, lies one-to-one
// over all of U. Placed on their own numbers, each record once, the balanced sockets of S are
// joined by a port map (ListedPortMap), and that assembly is a copy of U (PatchKnitCopy).
var PatchConfigurationCopy = patchConfigurationCopyThm{family.Add(registry.ProofEntry{
	Name: "PatchConfigurationCopy",
	Key:  "prop_a2daf3f1cbd868d0",
	Build: family.Theorem(Statement{
		Binders: "∀U:set(num). " +
			"∀τ:(prod(num, num) → prod(num, num)). " +
			"∀n:num. " +
			"∀T:(num → num). " +
			"∀R S:set(num). " +
			"∀ρ:(num → num). " +
			"∀φ:(num → num → C). " +
			"∀t:(num → num).",
		Hypotheses: []string{
			"port_patch(U, τ, n, λi:num. (T(i), 0))",
			"image(ρ, R) ⊆ U",
			"∀a i:num. a ∈ R ⇒ (t(a) = i + 1 ⇔ i < n ∧ ρ(a) = T(i))",
			"finite(S)",
			"S ⊆ R",
			"disk_balanced(S, «dart sockets»⟨A:num⟩, λj:num. 1)",
			"card({j:num | j ∈ S ∧ t(j) = 1}) = 1",
		},
		Conclusion: "bijective_on(S, U, ρ)",
	},
		func(
			a *Argument,
			U *Expr[Set[Nat]],
			τ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
			n *Expr[Nat],
			T *Arrow[Nat, Nat],
			R, S *Expr[Set[Nat]],
			ρ *Arrow[Nat, Nat],
			φ *Arrow2[Nat, Nat, C],
			t *Arrow[Nat, Nat],
			patch, lying, labels, finite, inside, balanced, oneRoot Fact,
		) {
			itself := a.TermAs[Fun[Nat, Nat]]("λj:num. j")
			listed := a.Have(
				"placed on its own numbers, S is listed one-to-one",
				"bijective_on(S, S, λj:num. j)",
				BySets(functions.BijectiveOnDef.At(S, S, itself), functions.InjectiveOnDef.At(S, itself)))
			μ, joined := a.ObtainAs[Fun[Prod[Nat, Nat], Prod[Nat, Nat]]](
				"balanced sockets are realized by a port map μ on S",
				"∃μ:(prod(num, num) → prod(num, num)). "+
					"    port_map_on(S, μ) ∧ sockets_joined(S, μ, λj:num. j, «dart sockets»⟨A:num⟩)",
				By(
					finite,
					listed,
					balanced,
					At(
						disk_knit.ListedPortMap,
						S,
						itself,
						a.TermAs[Fun2[Nat, Nat, Prod[Prod[Prod[Nat, Nat], C], Prod[Prod[Nat, Nat], C]]]](
							"«dart sockets»⟨A:num⟩"),
						S)))
			matched := a.Conjuncts(
				joined,
				"μ is a port map on S",
				"joining the sockets")
			inR := a.Have(
				"the records placed lie in R",
				"image(λj:num. j, S) ⊆ R",
				BySets(inside))
			assembly := a.Have(
				"so S on its own numbers, with its one root, is an assembly of the dart knit",
				"knit_assembly(R, t, «dart sockets»⟨A:num⟩, S, λj:num. j, μ)",
				By(
					inR,
					matched[0],
					matched[1],
					oneRoot,
					At(
						disk_knit.KnitAssemblyRooted,
						R,
						t,
						a.TermAs[Fun2[Nat, Nat, Prod[Prod[Prod[Nat, Nat], C], Prod[Prod[Nat, Nat], C]]]](
							"«dart sockets»⟨A:num⟩"),
						S,
						itself,
						μ)))
			iso := a.Have(
				"which is a copy of U (PatchKnitCopy)",
				"port_isomorphism(S, μ, U, τ, λv:num. ρ(v))",
				By(patch, lying, labels, assembly, At(PatchKnitCopy, U, τ, n, T, R, ρ, φ, t, S, itself, μ)))
			a.Show(
				"so S lies one-to-one over all of U",
				By(iso, port_map.PortIsomorphismDef, functions.BijectiveOnDef))
		}),
})}
