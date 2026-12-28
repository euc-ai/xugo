package disk_knit

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/registry"
)

// ProjectLift — under a projection onto a lower knit, an upper configuration S over a lower
// configuration listed one-to-one by the vertices of V, with a port map σ joining the listing's
// lower sockets, is read off a lift of the listing along σ: a record of S over each listed record,
// the lift listing S and σ joining its upper sockets too. π is one-to-one on S
// (ProjectConfiguration), so each listed record has one preimage in S; the balanced sockets of S
// are realized along the lift by a port map (ListedPortMap) that, by compatibility, joins the lower
// sockets of the listing as well (ProjectJoined), and the lower knit allows only σ to do that
// (SocketMatchUnique).
var ProjectLift = projectLiftThm{family.Add(registry.ProofEntry{
	Name: "ProjectLift",
	Key:  "prop_55bcb9d62da8773d",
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
			"∀S:set(A). " +
			"∀V:set(num). " +
			"∀e:(num → C). " +
			"∀σ:(prod(num, num) → prod(num, num)).",
		Hypotheses: []string{
			"disk_knit(Q, n, τ, ρ)",
			"finite(R)",
			"knit_projection(R, t, β, κ, Q, τ, γ, ρ, π)",
			"S ∈ disk_configurations(R, n, t, β, κ, y)",
			"finite(V)",
			"bijective_on(V, image(π, S), e)",
			"port_map_on(V, σ)",
			"sockets_joined(V, σ, e, ρ)",
		},
		Conclusion: "∃g:(num → A). " +
			"    image(g, V) = S ∧ (∀v:num. v ∈ V ⇒ π(g(v)) = e(v)) ∧ sockets_joined(V, σ, g, κ)",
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
			S *Expr[Set[A]],
			V *Expr[Set[Nat]],
			e *Arrow[Nat, C],
			σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
			knit, finiteR, projection, configured, finiteV, listing, portMap, lowerMatched Fact,
		) {
			compatible := arg.Conjuncts(
				arg.Unfolded(projection, KnitProjectionDef),
				"π carries R into Q",
				"keeping terminal labels and bits",
				"and carries matched sockets to matched sockets")[2]
			listedParts := arg.Conjuncts(
				arg.Unfolded(listing, functions.BijectiveOnDef),
				"e is one-to-one on V",
				"and lists the image of S")
			listedApart, listed := listedParts[0], listedParts[1]
			projected := arg.Conjuncts(
				GroupPremises(
					knit,
					finiteR,
					projection,
					configured,
					At(ProjectConfiguration, R, n, t, β, κ, Q, τ, γ, ρ, π, y, S)),
				"π is one-to-one on S",
				"and carries S to a lower configuration")
			upper := arg.Conjuncts(
				arg.Unfolded(configured, DiskConfigurationsDef),
				"S takes records of R",
				"its sockets balance",
				"it has one root",
				"and its records at a terminal show the input bit")
			lower := arg.Conjuncts(
				arg.Unfolded(projected[1], DiskConfigurationsDef),
				"the image of S takes records of Q",
				"its sockets balance",
				"it has one root",
				"and its records at a terminal show the input bit")
			preimages := arg.Have(
				"each listed record is π of a record of S",
				"∀v:num. v ∈ V ⇒ ∃j:A. j ∈ S ∧ π(j) = e(v)",
				BySets(listed))
			g, lifted := arg.ObtainAs[Fun[Nat, A]](
				"choose one over every vertex",
				"∃g:(num → A). ∀v:num. v ∈ V ⇒ g(v) ∈ S ∧ π(g(v)) = e(v)",
				By(preimages))
			covers := arg.Have(
				"g lists S, π telling the records of S apart",
				"image(g, V) = S",
				BySets(lifted, listed, projected[0], functions.InjectiveOnDef))
			apart := arg.Have(
				"g repeats no record, the listing repeating none",
				"injective_on(V, g)",
				Derive(func(b *Argument) {
					b.Do(Simp(Fwd(functions.InjectiveOnDef)))
					u := b.FixAs[Nat]("u")
					w := b.FixAs[Nat]("w")
					same := b.Assume()
					b.Show(
						"π carries g(u) = g(w) to e(u) = e(w)",
						By(lifted.At(u), lifted.At(w), same, b.Unfolded(listedApart, functions.InjectiveOnDef).At(u, w)))
				}))
			H, ownMap := arg.ObtainAs[Fun[Prod[Nat, Nat], Prod[Nat, Nat]]](
				"the balanced sockets of S are realized along g by a port map H",
				"∃H:(prod(num, num) → prod(num, num)). port_map_on(V, H) ∧ sockets_joined(V, H, g, κ)",
				By(finiteV, apart, covers, functions.BijectiveOnDef, upper[1], At(ListedPortMap, V, g, κ, S)))
			own := arg.Conjuncts(
				ownMap,
				"H is a port map on V",
				"it joins the upper sockets along g")
			over := arg.Have(
				"the lift carries records of R over the listed ones",
				"∀v:num. v ∈ V ⇒ g(v) ∈ R ∧ π(g(v)) = e(v)",
				BySets(lifted, upper[0]))
			lowerOwn := arg.Have(
				"by compatibility H joins the lower sockets of the listing as well",
				"sockets_joined(V, H, e, ρ)",
				By(compatible, over, own[0], own[1], At(ProjectJoined, R, κ, ρ, π, V, g, e, H)))
			oneRoot := arg.Have(
				"the listing has exactly one root, as the image of S has",
				"card({v:num | v ∈ V ∧ τ(e(v)) = 1}) = 1",
				By(
					finiteV,
					listing,
					lower[2],
					At(
						ListedCount, V, e, arg.TermAs[Set[C]]("image(π, S)"), arg.TermAs[Fun[C, Bool]]("λj:C. τ(j) = 1"))))
			inQ := arg.Have(
				"the listed records lie in Q",
				"image(e, V) ⊆ Q",
				BySets(listed, lower[0]))
			assembly := arg.Have(
				"so the listing on σ is an assembly of the lower knit",
				"knit_assembly(Q, τ, ρ, V, e, σ)",
				By(inQ, portMap, lowerMatched, oneRoot, At(KnitAssemblyRooted, Q, τ, ρ, V, e, σ)))
			oneToOne := arg.Have(
				"which the lower knit makes a disk, its lower sockets one-to-one on the darts",
				"injective_on(port_darts(V), λd:prod(num, num). ρ(e(fst(d)), snd(d)))",
				By(arg.Unfolded(knit, DiskKnitDef).At(V, e, σ), assembly, KnitDiskDef))
			same := arg.Have(
				"so H is σ, one dart alone carrying each socket",
				"H = σ",
				By(
					At(
						SocketMatchUnique,
						V,
						arg.TermAs[Fun[Prod[Nat, Nat], Prod[D, D]]]("λd:prod(num, num). ρ(e(fst(d)), snd(d))"),
						arg.TermAs[Fun[Prod[D, D], Prod[D, D]]]("λk:prod(D, D). pair_swap(k)"),
						H,
						σ),
					own[0],
					portMap,
					oneToOne,
					arg.Unfolded(lowerOwn, SocketsJoinedDef),
					arg.Unfolded(lowerMatched, SocketsJoinedDef)))
			arg.Take(g)
			arg.Show(
				"g lists S over the listing, and σ joins its upper sockets",
				By(Normalized, covers, lifted, own[1], same))
		}),
})}
