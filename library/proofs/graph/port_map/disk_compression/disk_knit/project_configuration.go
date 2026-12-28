package disk_knit

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/port_map"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// ProjectJoined — compatibility carries a joining port map down. Let π carry matched sockets of the
// records R to matched sockets, and take the records g(v) of R at the vertices of V to the records
// e(v). Then a port map on V that joins the upper sockets of g joins the lower sockets of e: both
// ends of the wire at a dart are darts, at ports below 4 of vertices carrying records of R.
var ProjectJoined = projectJoinedThm{family.Add(registry.ProofEntry{
	Name: "ProjectJoined",
	Key:  "prop_50a19960313c4718",
	Build: family.Theorem(Statement{
		Binders: "∀R:set(A). " +
			"∀κ:(A → num → prod(B, B)). " +
			"∀ρ:(C → num → prod(D, D)). " +
			"∀π:(A → C). " +
			"∀V:set(num). " +
			"∀g:(num → A). " +
			"∀e:(num → C). " +
			"∀σ:(prod(num, num) → prod(num, num)).",
		Hypotheses: []string{
			"∀j h:A. ∀a b:num. " +
				"    j ∈ R ∧ h ∈ R ∧ a < 4 ∧ b < 4 ∧ κ(j, a) = pair_swap(κ(h, b)) ⇒ " +
				"    ρ(π(j), a) = pair_swap(ρ(π(h), b))",
			"∀v:num. v ∈ V ⇒ g(v) ∈ R ∧ π(g(v)) = e(v)",
			"port_map_on(V, σ)",
			"sockets_joined(V, σ, g, κ)",
		},
		Conclusion: "sockets_joined(V, σ, e, ρ)",
	},
		func(
			arg *Argument,
			R *Expr[Set[A]],
			κ *Arrow2[A, Nat, Prod[B, B]],
			ρ *Arrow2[C, Nat, Prod[D, D]],
			π *Arrow[A, C],
			V *Expr[Set[Nat]],
			g *Arrow[Nat, A],
			e *Arrow[Nat, C],
			σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
			compatible, over, portMap, joined Fact,
		) {
			atDarts := arg.Have(
				"a dart carries a record of R at one of its four ports, over the record of e",
				"∀c:prod(num, num). c ∈ port_darts(V) ⇒ g(fst(c)) ∈ R ∧ snd(c) < 4 ∧ π(g(fst(c))) = e(fst(c))",
				BySets(over, port_map.PortDartMember))
			upper := arg.Unfolded(joined, SocketsJoinedDef)
			arg.Do(Unfold(SocketsJoinedDef))
			d := arg.FixAs[Prod[Nat, Nat]]("d")
			dart := arg.Assume()
			partner := arg.Have(
				"σ(d) is a dart too",
				"σ(d) ∈ port_darts(V)",
				By(portMap, dart, port_map.PortMapOnDef))
			arg.Show(
				"the upper sockets at d and σ(d) are reversed, so the lower ones are",
				By(
					compatible.At(
						arg.TermAs[A]("g(fst(σ(d)))"),
						arg.TermAs[A]("g(fst(d))"),
						arg.TermAs[Nat]("snd(σ(d))"),
						arg.TermAs[Nat]("snd(d)")),
					upper.At(d),
					atDarts.At(d),
					atDarts.At(arg.TermAs[Prod[Nat, Nat]]("σ(d)")),
					dart,
					partner))
		}),
})}

// ProjectConfiguration — a projection π of the records R of an upper knit onto the records Q of a
// lower knit maps every configuration S of the upper records one-to-one onto a configuration of
// the lower ones. S is listed one-to-one as an assembly on a port map σ (ListedAssembly);
// compatibility makes σ join the lower sockets of the listing carried by π (ProjectJoined), so the
// listing carried by π is an assembly of the lower knit (KnitAssemblyRooted), which tells its
// vertices apart by their records; and the image of S is balanced (ListedPortMap), has the one
// root of the listing (ListedCount) and shows the input bits as S does.
var ProjectConfiguration = projectConfigurationThm{family.Add(registry.ProofEntry{
	Name: "ProjectConfiguration",
	Key:  "prop_dcc8e28e8444b32c",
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
			"∀S:set(A).",
		Hypotheses: []string{
			"disk_knit(Q, n, τ, ρ)",
			"finite(R)",
			"knit_projection(R, t, β, κ, Q, τ, γ, ρ, π)",
			"S ∈ disk_configurations(R, n, t, β, κ, y)",
		},
		Conclusion: "injective_on(S, π) ∧ image(π, S) ∈ disk_configurations(Q, n, τ, γ, ρ, y)",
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
			knit, finiteR, projection, configured Fact,
		) {
			projects := arg.Conjuncts(
				arg.Unfolded(projection, KnitProjectionDef),
				"π carries R into Q",
				"keeping terminal labels and bits",
				"and carries matched sockets to matched sockets")
			recordsQ, kept, compatible := projects[0], projects[1], projects[2]
			upper := arg.Conjuncts(
				arg.Unfolded(configured, DiskConfigurationsDef),
				"S takes records of R",
				"its sockets balance",
				"it has one root",
				"and its records at a terminal show the input bit")
			finiteS := arg.Have(
				"S is finite",
				"finite(S)",
				By(finiteR, upper[0], finite_set.FiniteSubset))
			V, e, σ, listing := arg.Obtain3As[Set[Nat], Fun[Nat, A], Fun[Prod[Nat, Nat], Prod[Nat, Nat]]](
				"S is listed one-to-one by an assembly of the upper records (ListedAssembly)",
				"∃V:set(num). ∃e:(num → A). ∃σ:(prod(num, num) → prod(num, num)). "+
					"    bijective_on(V, S, e) ∧ knit_assembly(R, t, κ, V, e, σ)",
				By(finiteS, upper[0], upper[1], upper[2], At(ListedAssembly, R, S, t, κ)))
			listed := arg.Conjuncts(
				listing,
				"e lists S one-to-one",
				"and places it as an assembly on σ")
			listedS := listed[0]
			listedOnto := arg.Conjuncts(
				arg.Unfolded(listedS, functions.BijectiveOnDef),
				"e is one-to-one on V",
				"and carries V onto S")[1]
			assembly := arg.Conjuncts(
				arg.Unfolded(listed[1], KnitAssemblyDef),
				"V is finite",
				"and not empty",
				"its records lie in R",
				"σ is a port map on V",
				"joining the upper sockets",
				"with at most one root")
			finiteV, portMap, joined := assembly[0], assembly[3], assembly[4]
			carried := arg.Have(
				"the listing carries records of R",
				"∀v:num. v ∈ V ⇒ e(v) ∈ R",
				BySets(assembly[2]))
			lower := arg.TermAs[Fun[Nat, C]]("λv:num. π(e(v))")
			lowerJoined := arg.Have(
				"by compatibility σ joins the lower sockets of π ∘ e",
				"sockets_joined(V, σ, λv:num. π(e(v)), ρ)",
				By(compatible, carried, portMap, joined, At(ProjectJoined, R, κ, ρ, π, V, e, lower, σ)))
			sameRoots := arg.Have(
				"π keeps terminal labels, so the roots of S are the records π takes to a root",
				"{j:A | j ∈ S ∧ τ(π(j)) = 1} = {j:A | j ∈ S ∧ t(j) = 1}",
				BySets(kept, upper[0]))
			oneRoot := arg.Have(
				"so the listing has exactly one lower root",
				"card({v:num | v ∈ V ∧ τ(π(e(v))) = 1}) = 1",
				By(
					finiteV,
					listedS,
					sameRoots,
					upper[2],
					At(ListedCount, V, e, S, arg.TermAs[Fun[A, Bool]]("λj:A. τ(π(j)) = 1"))))
			imageQ := arg.Have(
				"π carries S into Q",
				"image(π, S) ⊆ Q",
				BySets(upper[0], recordsQ))
			assemblyQ := arg.Have(
				"so the vertices carry records of Q under π ∘ e",
				"image(λv:num. π(e(v)), V) ⊆ Q",
				BySets(listedOnto, imageQ))
			lowerAssembly := arg.Have(
				"so the lower records of the listing on σ are an assembly of the lower knit",
				"knit_assembly(Q, τ, ρ, V, λv:num. π(e(v)), σ)",
				By(assemblyQ, portMap, lowerJoined, oneRoot, At(KnitAssemblyRooted, Q, τ, ρ, V, lower, σ)))
			lowerDisk := arg.Have(
				"which the lower knit makes a disk",
				"knit_disk(n, τ, ρ, V, λv:num. π(e(v)), σ)",
				By(arg.Unfolded(knit, DiskKnitDef).At(V, lower, σ), lowerAssembly))
			distinct := arg.Have(
				"so its sockets are one-to-one, and its vertices carry distinct lower records",
				"injective_on(V, λv:num. π(e(v)))",
				By(lowerDisk, KnitDiskDef, At(SocketsApart, ρ, V, lower)))
			oneToOne := arg.Have(
				"so π is one-to-one on S",
				"injective_on(S, π)",
				Derive(func(b *Argument) {
					b.Do(Simp(Fwd(functions.InjectiveOnDef)))
					u := b.FixAs[A]("u")
					w := b.FixAs[A]("w")
					same := b.Assume()
					_, _, places := b.Obtain2As[Nat, Nat](
						"u and w are listed at vertices i and j",
						"∃i j:num. i ∈ V ∧ j ∈ V ∧ e(i) = u ∧ e(j) = w",
						By(listedOnto, same, set_basic.InImage.At(e, V, u), set_basic.InImage.At(e, V, w)))
					b.Show(
						"whose records π carries to one record, so i = j",
						By(distinct, same, places, functions.InjectiveOnDef))
				}))
			arg.Show(
				"π is one-to-one on S, and its image is a lower configuration",
				SplitConj(
					Case(
						"π is one-to-one on S",
						By(oneToOne)),
					Case(
						"its image is a configuration of the lower records",
						Derive(func(b *Argument) {
							imageListed := b.Have(
								"π ∘ e lists the image of S",
								"image(λv:num. π(e(v)), V) = image(π, S)",
								BySets(listedOnto))
							listedImage := b.Have(
								"one-to-one",
								"bijective_on(V, image(π, S), λv:num. π(e(v)))",
								By(imageListed, distinct, functions.BijectiveOnDef))
							balanced := b.Have(
								"the image's sockets balance, σ joining them",
								"disk_balanced(image(π, S), ρ, λj:C. 1)",
								By(
									finiteV,
									listedImage,
									portMap,
									lowerJoined,
									At(ListedPortMap, V, lower, ρ, b.TermAs[Set[C]]("image(π, S)"))))
							imageRoot := b.Have(
								"the image has the one root of the assembly",
								"card({j:C | j ∈ image(π, S) ∧ τ(j) = 1}) = 1",
								By(
									finiteV,
									listedImage,
									oneRoot,
									At(
										ListedCount,
										V,
										lower,
										b.TermAs[Set[C]]("image(π, S)"),
										b.TermAs[Fun[C, Bool]]("λj:C. τ(j) = 1"))))
							shown := b.Have(
								"its records at a terminal show the input bit, as those of S do",
								"∀j:C. ∀z:num. j ∈ image(π, S) ∧ z < n ∧ τ(j) = z + 1 ⇒ γ(j) = y(z)",
								BySets(upper[3], kept, upper[0]))
							b.Show(
								"so the image is a lower configuration",
								Simp(Fwd(DiskConfigurationsDef)),
								By(imageQ, balanced, imageRoot, shown))
						}))))
		}),
})}
