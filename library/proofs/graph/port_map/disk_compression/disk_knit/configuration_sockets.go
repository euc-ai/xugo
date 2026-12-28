package disk_knit

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/port_map"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/registry"
)

// ConfigurationSocketsOneToOne — in a knit on numbered records, the sockets of a
// configuration, a finite set of records whose sockets balance and which holds exactly one root,
// are one-to-one on its darts. Placed on its own numbers the set is an assembly: its balanced
// sockets are realized by a port map (ListedPortMap), and a knit makes the sockets of each of
// its assemblies one-to-one.
var ConfigurationSocketsOneToOne = configurationSocketsOneToOneThm{family.Add(registry.ProofEntry{
	Name: "ConfigurationSocketsOneToOne",
	Key:  "prop_521c653001f3dec2",
	Build: family.Theorem(Statement{
		Binders: "∀R S:set(num). ∀n:num. ∀t:(num → num). ∀κ:(num → num → prod(B, B)).",
		Hypotheses: []string{
			"disk_knit(R, n, t, κ)",
			"finite(S)",
			"S ⊆ R",
			"disk_balanced(S, κ, λj:num. 1)",
			"card({i:num | i ∈ S ∧ t(i) = 1}) = 1",
		},
		Conclusion: "injective_on(port_darts(S), λd:prod(num, num). κ(fst(d), snd(d)))",
	},
		func(
			a *Argument,
			R, S *Expr[Set[Nat]],
			n *Expr[Nat],
			t *Arrow[Nat, Nat],
			κ *Arrow2[Nat, Nat, Prod[B, B]],
			knit, finite, inside, balanced, oneRoot Fact,
		) {
			itself := a.TermAs[Fun[Nat, Nat]]("λv:num. v")
			listed := a.Have(
				"placed on its own numbers, S is listed one-to-one",
				"bijective_on(S, S, λv:num. v)",
				BySets(functions.BijectiveOnDef.At(S, S, itself), functions.InjectiveOnDef.At(S, itself)))
			σ, joined := a.ObtainAs[Fun[Prod[Nat, Nat], Prod[Nat, Nat]]](
				"the balanced sockets are realized by a port map σ on S",
				"∃σ:(prod(num, num) → prod(num, num)). port_map_on(S, σ) ∧ sockets_joined(S, σ, λv:num. v, κ)",
				By(finite, balanced, listed, At(ListedPortMap, S, itself, κ, S)))
			matched := a.Conjuncts(
				joined,
				"σ is a port map on S",
				"joining the sockets")
			portMap, reversed := matched[0], matched[1]
			inR := a.Have(
				"the records placed lie in R",
				"image(λv:num. v, S) ⊆ R",
				BySets(inside))
			assembly := a.Have(
				"so S on its own numbers, with its one root, is an assembly of the knit",
				"knit_assembly(R, t, κ, S, λv:num. v, σ)",
				By(inR, portMap, reversed, oneRoot, At(KnitAssemblyRooted, R, t, κ, S, itself, σ)))
			a.Show(
				"which the knit makes a disk, its sockets one-to-one on the darts",
				By(a.Unfolded(knit, DiskKnitDef).At(S, itself, σ), assembly, KnitDiskDef))
		}),
})}

// ConfigurationSocketsDistinct — in a knit on numbered records, a record of a
// configuration, a finite set of records whose sockets balance and which holds exactly one root,
// carries four distinct sockets at its four ports: the sockets of the configuration are one-to-one
// on its darts (ConfigurationSocketsOneToOne), and two ports of one record are two darts.
var ConfigurationSocketsDistinct = configurationSocketsDistinctThm{family.Add(registry.ProofEntry{
	Name: "ConfigurationSocketsDistinct",
	Key:  "prop_3fefd977a988a6",
	Build: family.Theorem(Statement{
		Binders: "∀R S:set(num). ∀n:num. ∀t:(num → num). ∀κ:(num → num → prod(B, B)). ∀j:num.",
		Hypotheses: []string{
			"disk_knit(R, n, t, κ)",
			"finite(S)",
			"S ⊆ R",
			"disk_balanced(S, κ, λj:num. 1)",
			"card({i:num | i ∈ S ∧ t(i) = 1}) = 1",
			"j ∈ S",
		},
		Conclusion: "injective_on({p:num | p < 4}, κ(j))",
	},
		func(
			a *Argument,
			R, S *Expr[Set[Nat]],
			n *Expr[Nat],
			t *Arrow[Nat, Nat],
			κ *Arrow2[Nat, Nat, Prod[B, B]],
			j *Expr[Nat],
			knit, finite, inside, balanced, oneRoot, taken Fact,
		) {
			oneToOne := a.Have(
				"the sockets of S are one-to-one on its darts",
				"injective_on(port_darts(S), λd:prod(num, num). κ(fst(d), snd(d)))",
				By(knit, finite, inside, balanced, oneRoot, At(ConfigurationSocketsOneToOne, R, S, n, t, κ)))
			a.Do(Simp(Fwd(functions.InjectiveOnDef)))
			x := a.FixAs[Nat]("x")
			y := a.FixAs[Nat]("y")
			same := a.Assume()
			ports := a.Have(
				"(j, x) and (j, y) are darts of S",
				"(j, x) ∈ port_darts(S) ∧ (j, y) ∈ port_darts(S)",
				BySets(taken, same, port_map.PortDartAt))
			oneDart := a.Have(
				"they carry one socket, so they are one dart",
				"(j, x) = (j, y)",
				By(
					a.Unfolded(oneToOne, functions.InjectiveOnDef).At(
						a.TermAs[Prod[Nat, Nat]]("(j, x)"),
						a.TermAs[Prod[Nat, Nat]]("(j, y)")),
					ports,
					same,
					pairs.Fst,
					pairs.Snd))
			a.Show(
				"so x = y",
				By(oneDart, pairs.PairEq.At(j, x, j, y)))
		}),
})}
