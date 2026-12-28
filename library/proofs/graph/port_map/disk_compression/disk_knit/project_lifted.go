package disk_knit

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// LiftedConfiguration — under a projection keeping terminal labels and bits, a lift of a listing
// of a lower configuration T along a port map σ, its records over the listed ones and σ joining its
// upper sockets, lists an upper configuration over T. The lift repeats no record, the listing
// repeating none, so its records balance (ListedPortMap); it has as many roots as the listing
// (ListedCount), which has the one root of T, and its records at a terminal show the input bit as
// those of T do.
var LiftedConfiguration = liftedConfigurationThm{family.Add(registry.ProofEntry{
	Name: "LiftedConfiguration",
	Key:  "prop_9e89f3024163c28b",
	Build: family.Theorem(Statement{
		Binders: "∀R:set(A). " +
			"∀n:num. " +
			"∀t β:(A → num). " +
			"∀κ:(A → num → prod(B, B)). " +
			"∀Q:set(C). " +
			"∀τ γ:(C → num). " +
			"∀ρ:(C → num → prod(D, D)). " +
			"∀π:(A → C). " +
			"∀y:(num → num). " +
			"∀T:set(C). " +
			"∀V:set(num). " +
			"∀e:(num → C). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀g:(num → A).",
		Hypotheses: []string{
			"∀j:A. j ∈ R ⇒ τ(π(j)) = t(j) ∧ γ(π(j)) = β(j)",
			"T ∈ disk_configurations(Q, n, τ, γ, ρ, y)",
			"finite(V)",
			"bijective_on(V, T, e)",
			"port_map_on(V, σ)",
			"image(g, V) ⊆ R",
			"∀v:num. v ∈ V ⇒ π(g(v)) = e(v)",
			"sockets_joined(V, σ, g, κ)",
		},
		Conclusion: "image(g, V) ∈ disk_configurations(R, n, t, β, κ, y) ∧ image(π, image(g, V)) = T",
	},
		func(
			arg *Argument,
			R *Expr[Set[A]],
			n *Expr[Nat],
			t, β *Arrow[A, Nat],
			κ *Arrow2[A, Nat, Prod[B, B]],
			Q *Expr[Set[C]],
			τ, γ *Arrow[C, Nat],
			ρ *Arrow2[C, Nat, Prod[D, D]],
			π *Arrow[A, C],
			y *Arrow[Nat, Nat],
			T *Expr[Set[C]],
			V *Expr[Set[Nat]],
			e *Arrow[Nat, C],
			σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
			g *Arrow[Nat, A],
			kept, configured, finiteV, listing, portMap, inR, over, matched Fact,
		) {
			listedParts := arg.Conjuncts(
				arg.Unfolded(listing, functions.BijectiveOnDef),
				"e is one-to-one on V",
				"and lists T")
			listedApart, listed := listedParts[0], listedParts[1]
			lower := arg.Conjuncts(
				arg.Unfolded(configured, DiskConfigurationsDef),
				"T takes records of Q",
				"its sockets balance",
				"it has one root",
				"and its records at a terminal show the input bit")
			lifted := arg.TermAs[Set[A]]("image(g, V)")
			apart := arg.Have(
				"the lift repeats no record, the listing repeating none",
				"injective_on(V, g)",
				Derive(func(b *Argument) {
					b.Do(Simp(Fwd(functions.InjectiveOnDef)))
					u := b.FixAs[Nat]("u")
					w := b.FixAs[Nat]("w")
					same := b.Assume()
					b.Show(
						"π carries g(u) = g(w) to e(u) = e(w)",
						By(over.At(u), over.At(w), same, b.Unfolded(listedApart, functions.InjectiveOnDef).At(u, w)))
				}))
			realized := arg.Have(
				"σ realizes the upper sockets of the lift",
				"∃H:(prod(num, num) → prod(num, num)). port_map_on(V, H) ∧ sockets_joined(V, H, g, κ)",
				Derive(func(b *Argument) {
					b.Take(σ)
					b.Show(
						"σ is a port map joining them",
						By(portMap, matched))
				}))
			listedLift := arg.Have(
				"so g lists the lift one-to-one",
				"bijective_on(V, image(g, V), g)",
				By(apart, functions.BijectiveOnDef))
			balanced := arg.Have(
				"so the records of the lift balance their sockets",
				"disk_balanced(image(g, V), κ, λj:A. 1)",
				By(finiteV, listedLift, realized, At(ListedPortMap, V, g, κ, lifted)))
			sameRoots := arg.Have(
				"a vertex carries a root of the lift exactly when it carries a root of T",
				"{v:num | v ∈ V ∧ t(g(v)) = 1} = {v:num | v ∈ V ∧ τ(e(v)) = 1}",
				BySets(kept, inR, over))
			oneRoot := arg.Have(
				"so the lift has the one root of T",
				"card({j:A | j ∈ image(g, V) ∧ t(j) = 1}) = 1",
				By(
					finiteV,
					listedLift,
					listing,
					sameRoots,
					lower[2],
					At(ListedCount, V, g, lifted, arg.TermAs[Fun[A, Bool]]("λj:A. t(j) = 1")),
					At(ListedCount, V, e, T, arg.TermAs[Fun[C, Bool]]("λj:C. τ(j) = 1"))))
			shown := arg.Have(
				"its records at a terminal show the input bit, as those of T do",
				"∀j:A. ∀z:num. j ∈ image(g, V) ∧ z < n ∧ t(j) = z + 1 ⇒ β(j) = y(z)",
				Derive(func(b *Argument) {
					j := b.FixAs[A]("j")
					z := b.FixAs[Nat]("z")
					terminal := b.Conjuncts(
						b.Assume(),
						"j is a record of the lift",
						"z is a terminal",
						"which j carries")
					v, vertex := b.ObtainAs[Nat](
						"j lies over a vertex v",
						"∃v:num. v ∈ V ∧ g(v) = j",
						By(Normalized, terminal[0], set_basic.InImage.At(g, V, j)))
					records := b.Have(
						"j is a record of R, over the record e(v) of T",
						"j ∈ R ∧ e(v) ∈ T",
						BySets(listed, terminal[0], inR, vertex))
					b.Show(
						"so e(v) carries terminal z, and β(j) = γ(e(v)) = y(z)",
						By(
							kept.At(j),
							lower[3].At(b.TermAs[C]("e(v)"), z),
							over.At(v),
							terminal[1],
							terminal[2],
							records,
							vertex))
				}))
			arg.Show(
				"the lift lists an upper configuration over T",
				SplitConj(
					Case(
						"an upper configuration",
						Simp(Fwd(DiskConfigurationsDef)),
						By(inR, balanced, oneRoot, shown)),
					Case(
						"over T",
						BySets(over, listed))))
		}),
})}
