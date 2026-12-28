package knit_reset

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/certified_separator/port_tree_label"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_compression/disk_knit"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/port_map"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

// TileKnitSound — tiles that pass a panel check form a knit. A tile is a radius-one environment:
// a label of its own and, at each port, a report of a label and a port. Its terminal is the mark θ
// its own label carries, and its socket at port i pairs its own label and i with its report at i.
// Let t be a radius-one check whose passing labels make any port map with one root a panel with
// names ν below N, and which no labeling passes on a nonempty map without a root. If every tile of
// Q carries a label z below A, and its own mark and label with the ports, marks and labels it
// reports pass t, then the tiles of Q assemble only into disks with their terminals. On an assembly
// the check names the vertices apart and finds its one root (EnvironmentNames); so the assembly is
// a panel, and the names, which tell its vertices apart, tell their sockets apart.
var TileKnitSound = tileKnitSoundThm{family.Add(registry.ProofEntry{
	Name: "TileKnitSound",
	Key:  "prop_10d7a67c284807c1",
	Build: family.Theorem(Statement{
		Binders: "∀n N A:num. " +
			"∀t:(num → num → (num → num) → (num → num) → (num → num) → bool). " +
			"∀ν:(num → num). " +
			"∀θ z:(C → num). " +
			"∀Q:set(port_environment(C)).",
		Hypotheses: []string{
			"∀V:set(num). ∀σ:(prod(num, num) → prod(num, num)). ∀ρ y:(num → num). " +
				"    port_map_on(V, σ) ∧ card({v:num | v ∈ V ∧ ρ(v) = 1}) = 1 ∧ port_checks(V, σ, ρ, A, t, y) ⇒ " +
				"    port_panel(V, σ, n, ρ) ∧ port_names(V, N, λv:num. ν(y(v)))",
			"∀V:set(num). ∀σ:(prod(num, num) → prod(num, num)). ∀ρ y:(num → num). " +
				"    port_map_on(V, σ) ∧ V ≠ ∅ ∧ port_checks(V, σ, ρ, A, t, y) ⇒ ∃v:num. v ∈ V ∧ ρ(v) = 1",
			"∀c:port_environment(C). " +
				"    c ∈ Q ⇒ " +
				"    z(c.own) < A ∧ " +
				"    port_passes(t, θ(c.own), z(c.own), c.back, λi:num. θ(c.report(i)), λi:num. z(c.report(i)))",
		},
		Conclusion: "disk_knit(Q, n, λc:port_environment(C). θ(c.own), «socket»)",
		Abbrev: Abbrev{
			{Name: "socket", Text: "λx:port_environment(C). λp:num. ((x.own, p), (x.report(p), x.back(p)))"},
		},
	},
		func(
			a *Argument,
			n, N, A *Expr[Nat],
			t Term,
			ν *Arrow[Nat, Nat],
			θ, z *Arrow[C, Nat],
			Q *Expr[Set[PortEnvironment[C]]],
			sound, rooted, tested Fact,
		) {
			naming := a.Have(
				"in particular the check names a map with one root apart below N",
				Statement{
					Binders: "∀V:set(num). ∀σ:(prod(num, num) → prod(num, num)). ∀ρ y:(num → num).",
					Hypotheses: []string{
						"port_map_on(V, σ)",
						"card({v:num | v ∈ V ∧ ρ(v) = 1}) = 1",
						"port_checks(V, σ, ρ, A, t, y)",
					},
					Conclusion: "port_names(V, N, λv:num. ν(y(v)))",
				},
				Derive(func(b *Argument) {
					V := b.FixAs[Set[Nat]]("V")
					σ := b.FixAs[Fun[Prod[Nat, Nat], Prod[Nat, Nat]]]("σ")
					ρ := b.FixAs[Fun[Nat, Nat]]("ρ")
					y := b.FixAs[Fun[Nat, Nat]]("y")
					checked := b.Assume()
					b.Show(
						"the second half of what the check gives",
						By(sound.At(V, σ, ρ, y), checked))
				}))
			a.Show(
				"so every assembly of tiles of Q is a disk with one-to-one sockets",
				Simp(Fwd(disk_knit.DiskKnitDef)),
				Derive(func(b *Argument) {
					V := b.FixAs[Set[Nat]]("V")
					f := b.FixAs[Fun[Nat, PortEnvironment[C]]]("f")
					σ := b.FixAs[Fun[Prod[Nat, Nat], Prod[Nat, Nat]]]("σ")
					given := b.Conjuncts(
						b.Simplified(b.Assume(), Fwd(disk_knit.KnitAssemblyDef)),
						"V is finite",
						"V is not empty",
						"its tiles are tiles of Q",
						"σ is a port map on V",
						"σ joins the sockets",
						"and there is at most one root")
					nonempty, tilesOfQ, portMap, joined, atMostOneRoot :=
						given[1], given[2], given[3], given[4], given[5]
					passing := b.Have(
						"every tile of the assembly passes the test",
						Statement{
							Binders: "∀v:num.",
							Hypotheses: []string{
								"v ∈ V",
							},
							Conclusion: "z(f(v).own) < A ∧ " +
								"port_passes(t, " +
								"    θ(f(v).own), " +
								"    z(f(v).own), " +
								"    f(v).back, " +
								"    λi:num. θ(f(v).report(i)), " +
								"    λi:num. z(f(v).report(i)))",
						},
						Derive(func(c *Argument) {
							v := c.FixAs[Nat]("v")
							inV := c.Assume()
							inQ := c.Have(
								"the tile at v is a tile of Q",
								"f(v) ∈ Q",
								BySets(inV, tilesOfQ, set_image.FunInImage.At(f, V, v)))
							c.Show(
								"and passes as every tile of Q does",
								By(tested.At(c.TermAs[PortEnvironment[C]]("f(v)")), inQ))
						}))
					named := b.Conjuncts(
						b.Have(
							"the labels of the tiles pass the check on the assembly, "+
								"which has one root and names its vertices apart",
							"port_checks(V, σ, λv:num. θ(f(v).own), A, t, normalize_on(V, 0, λv:num. z(f(v).own))) ∧ "+
								"card({v:num | v ∈ V ∧ θ(f(v).own) = 1}) = 1 ∧ "+
								"port_names(V, N, λv:num. ν(z(f(v).own)))",
							By(
								naming,
								rooted,
								nonempty,
								portMap,
								joined,
								passing,
								atMostOneRoot,
								At(EnvironmentNames, N, A, t, ν, θ, z, V, σ, f))),
						"the labels pass the check",
						"there is one root",
						"and the names tell the vertices apart")
					checks, oneRoot, names := named[0], named[1], named[2]
					marks := b.TermAs[Fun[Nat, Nat]]("λv:num. θ(f(v).own)")
					labels := b.TermAs[Fun[Nat, Nat]]("normalize_on(V, 0, λv:num. z(f(v).own))")
					panel := b.Have(
						"so the check makes the assembly a panel",
						"port_panel(V, σ, n, λv:num. θ(f(v).own))",
						By(oneRoot, portMap, checks, sound.At(V, σ, marks, labels)))
					ownNames := b.TermAs[Fun[Nat, Nat]]("λv:num. ν(z(f(v).own))")
					own := b.TermAs[Fun[Nat, C]]("λv:num. f(v).own")
					apart := b.Have(
						"the tiles of distinct vertices carry distinct labels",
						"injective_on(V, λv:num. f(v).own)",
						Simp(Fwd(functions.InjectiveOnDef)),
						Derive(func(c *Argument) {
							c.FixAs[Nat]("x")
							c.FixAs[Nat]("y")
							same := c.Assume()
							c.Show(
								"their names agree, so they are one vertex",
								By(
									names,
									same,
									port_tree_label.PortNamesDef.At(V, N, ownNames),
									functions.InjectiveOnDef.At(V, ownNames)))
						}))
					b.Show(
						"its sockets are one-to-one, and it is a disk with its terminals",
						Simp(Fwd(disk_knit.KnitDiskDef)),
						SplitConj(
							Case(
								"distinct darts carry distinct sockets: a socket names the label and the port",
								Simp(Fwd(functions.InjectiveOnDef)),
								Derive(func(c *Argument) {
									x := c.FixAs[Prod[Nat, Nat]]("x")
									y := c.FixAs[Prod[Nat, Nat]]("y")
									same := c.Assume()
									ownX := c.TermAs[C]("f(fst(x)).own")
									ownY := c.TermAs[C]("f(fst(y)).own")
									portX := c.TermAs[Nat]("snd(x)")
									portY := c.TermAs[Nat]("snd(y)")
									parts := c.Have(
										"two darts with one socket sit at vertices of V with one label, at one port",
										"fst(x) ∈ V ∧ fst(y) ∈ V ∧ f(fst(x)).own = f(fst(y)).own ∧ snd(x) = snd(y)",
										SplitConjAll(
											Case(
												"the vertex of x lies in V",
												By(same, port_map.PortDartMember.At(V, x))),
											Case(
												"so does the vertex of y",
												By(same, port_map.PortDartMember.At(V, y))),
											Case(
												"the two vertices carry one label",
												By(same, pairs.PairEq, pairs.PairEq.At(ownX, portX, ownY, portY))),
											Case(
												"at one port",
												By(same, pairs.PairEq, pairs.PairEq.At(ownX, portX, ownY, portY)))))
									c.Show(
										"so the darts are one",
										By(apart, parts, functions.InjectiveOnDef.At(V, own), pairs.PairEta.At(x), pairs.PairEta.At(y)))
								})),
							Case(
								"and it is the panel the check makes it",
								By(panel))))
				}))
		}),
})}

// FullKnitSound — records lying over the records of a knit, each socket the socket below with one
// label beside each of its two keys, form a knit, whatever the labels: an assembly of them that a
// port map joins lies over an assembly below that the same port map joins, since a labelled socket
// reverses as the socket it labels and two labelled sockets agree only where their sockets and labels
// do (SocketLabelSwap, SocketLabelEq), and it has the same roots. Below, the sockets are one-to-one
// and the assembly is a panel; the sockets above label those below, so they are one-to-one too.
var FullKnitSound = fullKnitSoundThm{family.Add(registry.ProofEntry{
	Name: "FullKnitSound",
	Key:  "prop_dad67ec36afffb2f",
	Build: family.Theorem(Statement{
		Binders: "∀Q:set(A). " +
			"∀n:num. " +
			"∀τ:(A → num). " +
			"∀κ:(A → num → prod(B, B)). " +
			"∀F:set(C). " +
			"∀π:(C → A). " +
			"∀ℓ:(C → num → num).",
		Hypotheses: []string{
			"disk_knit(Q, n, τ, κ)",
			"image(π, F) ⊆ Q",
		},
		Conclusion: "disk_knit(F, n, λq:C. τ(π(q)), λq:C. λp:num. socket_label(κ(π(q), p), ℓ(q, p)))",
	},
		func(
			a *Argument,
			Q *Expr[Set[A]],
			n *Expr[Nat],
			τ *Arrow[A, Nat],
			κ *Arrow2[A, Nat, Prod[B, B]],
			F *Expr[Set[C]],
			π *Arrow[C, A],
			ℓ *Arrow2[C, Nat, Nat],
			knit, over Fact,
		) {
			below := a.Unfolded(knit, disk_knit.DiskKnitDef)
			a.Show(
				"so every assembly of full records is a disk with one-to-one sockets",
				Simp(Fwd(disk_knit.DiskKnitDef)),
				Derive(func(b *Argument) {
					V := b.FixAs[Set[Nat]]("V")
					b.FixAs[Fun[Nat, C]]("f")
					σ := b.FixAs[Fun[Prod[Nat, Nat], Prod[Nat, Nat]]]("σ")
					given := b.Conjuncts(
						b.Simplified(b.Assume(), Fwd(disk_knit.KnitAssemblyDef)),
						"V is finite",
						"V is not empty",
						"its records are full records",
						"σ is a port map on V",
						"σ joins the labelled sockets",
						"and there is at most one root")
					finiteV, nonempty, fullRecords, portMap, joined, atMostOneRoot :=
						given[0], given[1], given[2], given[3], given[4], given[5]
					lower := b.TermAs[Fun[Nat, A]]("λv:num. π(f(v))")
					labelled := b.Simplified(joined, Fwd(disk_knit.SocketsJoinedDef))
					inQ := b.Have(
						"the records below are records of Q",
						"image(λv:num. π(f(v)), V) ⊆ Q",
						BySets(fullRecords, over))
					joinedBelow := b.Have(
						"σ joins the sockets below: a labelled socket reverses as its socket does",
						"sockets_joined(V, σ, λv:num. π(f(v)), κ)",
						Simp(Fwd(disk_knit.SocketsJoinedDef)),
						Derive(func(c *Argument) {
							d := c.FixAs[Prod[Nat, Nat]]("d")
							dart := c.Assume()
							here := c.TermAs[Prod[B, B]]("κ(π(f(fst(d))), snd(d))")
							there := c.TermAs[Prod[B, B]]("κ(π(f(fst(σ(d)))), snd(σ(d)))")
							labelHere := c.TermAs[Nat]("ℓ(f(fst(d)), snd(d))")
							labelThere := c.TermAs[Nat]("ℓ(f(fst(σ(d))), snd(σ(d)))")
							c.Show(
								"compare the joined labelled sockets",
								By(
									labelled.At(d),
									dart,
									At(disk_knit.SocketLabelSwap, here, labelHere),
									At(disk_knit.SocketLabelEq,
										there,
										c.TermAs[Prod[B, B]]("pair_swap(κ(π(f(fst(d))), snd(d)))"),
										labelThere,
										labelHere)))
						}))
					assembledBelow := b.Have(
						"so the records below form an assembly of the knit",
						"knit_assembly(Q, τ, κ, V, λv:num. π(f(v)), σ)",
						Simp(Fwd(disk_knit.KnitAssemblyDef)),
						By(finiteV, nonempty, inQ, portMap, joinedBelow, atMostOneRoot))
					diskBelow := b.Conjuncts(
						b.Simplified(
							b.Have(
								"which is a disk with one-to-one sockets",
								"knit_disk(n, τ, κ, V, λv:num. π(f(v)), σ)",
								By(below.At(V, lower, σ), assembledBelow)),
							Fwd(disk_knit.KnitDiskDef)),
						"the sockets below are one-to-one",
						"and the assembly below is a panel")
					socketsBelow, panelBelow := diskBelow[0], diskBelow[1]
					belowSockets := b.TermAs[Fun[Prod[Nat, Nat], Prod[B, B]]](
						"λd:prod(num, num). κ(π(f(fst(d))), snd(d))")
					darts := b.TermAs[Set[Prod[Nat, Nat]]]("port_darts(V)")
					b.Show(
						"the labelled sockets are one-to-one, and the assembly is the panel below",
						Simp(Fwd(disk_knit.KnitDiskDef)),
						SplitConj(
							Case(
								"two darts with one labelled socket have one socket below, so are one dart",
								Simp(Fwd(functions.InjectiveOnDef)),
								Derive(func(c *Argument) {
									c.FixAs[Prod[Nat, Nat]]("x")
									c.FixAs[Prod[Nat, Nat]]("y")
									same := c.Assume()
									c.Show(
										"their sockets below agree",
										By(
											socketsBelow,
											same,
											functions.InjectiveOnDef.At(darts, belowSockets),
											At(disk_knit.SocketLabelEq,
												c.TermAs[Prod[B, B]]("κ(π(f(fst(x))), snd(x))"),
												c.TermAs[Prod[B, B]]("κ(π(f(fst(y))), snd(y))"),
												c.TermAs[Nat]("ℓ(f(fst(x)), snd(x))"),
												c.TermAs[Nat]("ℓ(f(fst(y)), snd(y))"))))
								})),
							Case(
								"and it is the panel below",
								By(panelBelow))))
				}))
		}),
})}
