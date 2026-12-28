package disk_knit

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// ProjectBijection — a projection of upper records onto the finitely many records of a lower
// knit, keeping terminal labels and bits and carrying matched sockets to matched sockets, maps the
// upper configurations one-to-one onto the lower configurations when every listing of a lower
// configuration lifts, along any port map joining its sockets, to exactly one listing of upper
// records over it whose sockets that port map joins. Images of upper configurations are lower
// configurations (ProjectConfiguration). A lower configuration, listed as an assembly on a port map
// (ListedAssembly), is the image of the configuration its lift lists (LiftedConfiguration); any
// upper configuration over it is read off a lift along the same port map (ProjectLift), which the
// lifting makes the one lift.
var ProjectBijection = projectBijectionThm{family.Add(registry.ProofEntry{
	Name: "ProjectBijection",
	Key:  "prop_38b6f285fd84cad6",
	Build: family.Theorem(Statement{
		Binders: "∀R:set(A). " +
			"∀n:num. " +
			"∀t β:(A → num). " +
			"∀κ:(A → num → prod(B, B)). " +
			"∀Q:set(C). " +
			"∀τ γ:(C → num). " +
			"∀ρ:(C → num → prod(D, D)). " +
			"∀π:(A → C). " +
			"∀y:(num → num).",
		Hypotheses: []string{
			"disk_knit(Q, n, τ, ρ)",
			"finite(R)",
			"finite(Q)",
			"knit_projection(R, t, β, κ, Q, τ, γ, ρ, π)",
			"∀V:set(num). ∀e:(num → C). ∀σ:(prod(num, num) → prod(num, num)). " +
				"    finite(V) ∧ " +
				"    injective_on(V, e) ∧ " +
				"    image(e, V) ∈ «lower» ∧ " +
				"    port_map_on(V, σ) ∧ " +
				"    sockets_joined(V, σ, e, ρ) ⇒ " +
				"    ∃g:(num → A). " +
				"        «lift»(V, σ, e, g) ∧ (∀h:(num → A). «lift»(V, σ, e, h) ⇒ ∀v:num. v ∈ V ⇒ h(v) = g(v))",
		},
		Conclusion: "bijective_on(«upper», «lower», λS:set(A). image(π, S))",
		Abbrev: Abbrev{
			{Name: "upper", Text: "disk_configurations(R, n, t, β, κ, y)"},
			{Name: "lower", Text: "disk_configurations(Q, n, τ, γ, ρ, y)"},
			{Name: "lift", Text: "λV:set(num). " +
				"λσ:(prod(num, num) → prod(num, num)). " +
				"λe:(num → C). " +
				"λg:(num → A). " +
				"    image(g, V) ⊆ R ∧ (∀v:num. v ∈ V ⇒ π(g(v)) = e(v)) ∧ sockets_joined(V, σ, g, κ)"},
		},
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
			knit, finiteR, finiteQ, projection, lifts Fact,
		) {
			projects := arg.Conjuncts(
				arg.Unfolded(projection, KnitProjectionDef),
				"π carries R into Q",
				"keeping terminal labels and bits",
				"and carries matched sockets to matched sockets")
			upper := arg.TermAs[Set[Set[A]]]("«upper»")
			images := arg.TermAs[Fun[Set[A], Set[C]]]("λS:set(A). image(π, S)")
			maps := arg.Have(
				"π maps every upper configuration one-to-one onto a lower configuration",
				"∀S:set(A). S ∈ «upper» ⇒ injective_on(S, π) ∧ image(π, S) ∈ «lower»",
				Derive(func(p *Argument) {
					S := p.FixAs[Set[A]]("S")
					configured := p.Assume()
					p.Show(
						"a projection of a configuration",
						By(
							knit,
							finiteR,
							projection,
							configured,
							At(ProjectConfiguration, R, n, t, β, κ, Q, τ, γ, ρ, π, y, S)))
				}))
			unique := arg.Have(
				"every lower configuration is the image of exactly one upper configuration",
				"∀T:set(C). T ∈ «lower» ⇒ ∃!S:set(A). S ∈ «upper» ∧ image(π, S) = T",
				Derive(func(p *Argument) {
					T := p.FixAs[Set[C]]("T")
					configured := p.Assume()
					lower := p.Conjuncts(
						p.Unfolded(configured, DiskConfigurationsDef),
						"T takes records of Q",
						"its sockets balance",
						"it has one root",
						"and its records at a terminal show the input bit")
					finiteT := p.Have(
						"T is finite",
						"finite(T)",
						By(finiteQ, lower[0], finite_set.FiniteSubset))
					V, e, σ, listing := p.Obtain3As[Set[Nat], Fun[Nat, C], Fun[Prod[Nat, Nat], Prod[Nat, Nat]]](
						"T is listed one-to-one by an assembly of the lower records (ListedAssembly)",
						"∃V:set(num). ∃e:(num → C). ∃σ:(prod(num, num) → prod(num, num)). "+
							"    bijective_on(V, T, e) ∧ knit_assembly(Q, τ, ρ, V, e, σ)",
						By(finiteT, lower[0], lower[1], lower[2], At(ListedAssembly, Q, T, τ, ρ)))
					listed := p.Conjuncts(
						listing,
						"e lists T one-to-one",
						"and places it as an assembly on σ")
					listedT := listed[0]
					assembly := p.Conjuncts(
						p.Unfolded(listed[1], KnitAssemblyDef),
						"V is finite",
						"and not empty",
						"its records lie in Q",
						"σ is a port map on V",
						"joining the lower sockets",
						"with at most one root")
					finiteV, portMap, joined := assembly[0], assembly[3], assembly[4]
					listedParts := p.Conjuncts(
						p.Unfolded(listedT, functions.BijectiveOnDef),
						"so e repeats no record",
						"and carries V onto T")
					listedApart := listedParts[0]
					listedLower := p.Have(
						"the listing lists a lower configuration",
						"image(e, V) ∈ «lower»",
						By(listedParts[1], configured))
					g, lifting := p.UnpackAs[Fun[Nat, A]](
						GroupPremises(finiteV, listedApart, listedLower, portMap, joined, lifts.At(V, e, σ)),
						"g")
					lift := p.Conjuncts(
						lifting,
						"g takes records of R",
						"over the listed records",
						"σ joins its upper sockets",
						"and every lift along σ agrees with g on V")
					p.Take(p.TermAs[Set[A]]("image(g, V)"))
					p.Show(
						"the lift lists the one upper configuration over T",
						SplitConj(
							Case(
								"the lift lists an upper configuration over T",
								By(
									projects[1],
									configured,
									finiteV,
									listedT,
									portMap,
									lift[0],
									lift[1],
									lift[2],
									At(LiftedConfiguration, R, n, t, β, κ, Q, τ, γ, ρ, π, y, T, V, e, σ, g))),
							Case(
								"every upper configuration over T is read off a lift along σ, which is g on V",
								Derive(func(q *Argument) {
									S := q.FixAs[Set[A]]("S")
									over := q.Conjuncts(
										q.Assume(),
										"S is an upper configuration",
										"over T")
									inR := q.Conjuncts(
										q.Unfolded(over[0], DiskConfigurationsDef),
										"S takes records of R",
										"its sockets balance",
										"it has one root",
										"and its records at a terminal show the input bit")
									listedS := q.Have(
										"e lists the image of S one-to-one",
										"bijective_on(V, image(π, S), e)",
										By(Normalized, listedT, over[1]))
									h, readOff := q.UnpackAs[Fun[Nat, A]](
										GroupPremises(
											knit,
											finiteR,
											projection,
											over[0],
											finiteV,
											listedS,
											portMap,
											joined,
											At(ProjectLift, R, n, t, β, κ, Q, τ, γ, ρ, π, y, S, V, e, σ)),
										"h")
									hParts := q.Conjuncts(
										readOff,
										"h lists S",
										"over the listed records",
										"and σ joins its upper sockets")
									hInR := q.Have(
										"h takes records of R",
										"image(h, V) ⊆ R",
										BySets(hParts[0], inR[0]))
									agree := q.Have(
										"h is a lift along σ, so it agrees with g on V",
										"∀v:num. v ∈ V ⇒ h(v) = g(v)",
										By(lift[3].At(h), hInR, hParts[1], hParts[2]))
									q.Show(
										"so S, listed by h, is the configuration g lists",
										BySets(hParts[0], agree))
								}))))
				}))
			arg.Show(
				"S ↦ image(π, S) maps the upper configurations one-to-one onto the lower ones",
				Unfold(functions.BijectiveOnDef),
				SplitConj(
					Case(
						"one-to-one",
						Derive(func(p *Argument) {
							p.Do(Simp(Fwd(functions.InjectiveOnDef)))
							S1 := p.FixAs[Set[A]]("S₁")
							S2 := p.FixAs[Set[A]]("S₂")
							same := p.Conjuncts(
								p.Assume(),
								"S₁ is an upper configuration",
								"so is S₂",
								"and they have one image")
							common := p.Have(
								"their common image is a lower configuration",
								"image(π, S₁) ∈ «lower»",
								By(maps.At(S1), same[0]))
							_, only := p.UnpackAs[Set[A]](
								GroupPremises(common, unique.At(p.TermAs[Set[C]]("image(π, S₁)"))),
								"S")
							p.Show(
								"which is the image of one upper configuration S only, so S₁ = S = S₂",
								By(only.At(S1), only.At(S2), same[0], same[1], same[2]))
						})),
					Case(
						"onto the lower configurations",
						Derive(func(p *Argument) {
							p.Do(Simp(Fwd(set_basic.Extension)))
							T := p.FixAs[Set[C]]("T")
							p.Iff()
							p.Forward(
								"the image of an upper configuration is a lower one",
								func(q *Argument, image Fact) {
									S, preimage := q.ObtainAs[Set[A]](
										"T is the image of an upper configuration S",
										"∃S:set(A). T = image(π, S) ∧ S ∈ «upper»",
										By(image, set_basic.InImage.At(images, upper, T)))
									q.Show(
										"which π maps onto a lower configuration",
										By(maps.At(S), preimage))
								})
							p.Backward(
								"a lower configuration is the image of an upper one",
								func(q *Argument, lowerT Fact) {
									preimage := q.Have(
										"T has an upper configuration over it",
										"∃S:set(A). S ∈ «upper» ∧ image(π, S) = T",
										By(GroupPremises(lowerT, unique.At(T))))
									q.Show(
										"so T lies in the image",
										By(preimage, set_basic.InImage.At(images, upper, T)))
								})
						}))))
		}),
})}
