package knit_reset

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/certified_separator/certified_separator"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/certified_separator/panel_certificate"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/certified_separator/port_tree_label"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_compression/disk_knit"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/port_map"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/registry"
)

// TileLift — a listing of profiles on a panel with at most N vertices and one root lifts to exactly
// one assignment of tiles with those profiles whose sockets the port map joins. A tile carries a
// label of its own, a profile with a panel label below A and a separator label below B, and reports
// at each port the label and the port behind it; its own and reported labels pass the panel check
// t, and their names pass the separator check s. The panel check passes exactly one labelling y of
// the panel, whose names ν∘y tell its vertices apart, and the separator check exactly one labelling
// w of those names; the tile at v carries the label packed from (π(v), y(v), w(v)) and reports the
// labels behind its ports. Any other lift has its sockets joined, so its labels pass both checks on
// the map itself (EnvironmentChecks, PortChecksInputs) and are y and w, and the joined sockets make
// its reports those behind its ports.
var TileLift = tileLiftThm{family.Add(registry.ProofEntry{
	Name: "TileLift",
	Key:  "prop_c211cef1010cd239",
	Build: family.Theorem(Statement{
		Binders: "∀n N A B a K:num. " +
			"∀t s:(num → num → (num → num) → (num → num) → (num → num) → bool). " +
			"∀ν r:(num → num). " +
			"∀θ:(C → num). " +
			"∀Ω:set(C). " +
			"∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀π:(num → C).",
		Hypotheses: []string{
			"∀U:set(num). ∀τ:(prod(num, num) → prod(num, num)). ∀ρ:(num → num). " +
				"    port_map_on(U, τ) ∧ card(U) ≤ N ∧ port_panel(U, τ, n, ρ) ⇒ " +
				"    ∃!y:(num → num). port_checks(U, τ, ρ, A, t, y)",
			"∀U:set(num). ∀τ:(prod(num, num) → prod(num, num)). ∀ρ y:(num → num). " +
				"    port_map_on(U, τ) ∧ card({u:num | u ∈ U ∧ ρ(u) = 1}) = 1 ∧ port_checks(U, τ, ρ, A, t, y) ⇒ " +
				"    port_names(U, N, λu:num. ν(y(u)))",
			"port_scheme(a, K, N, B, s, r)",
			"port_map_on(V, σ)",
			"card(V) ≤ N",
			"port_panel(V, σ, n, λv:num. θ(π(v)))",
			"card({v:num | v ∈ V ∧ θ(π(v)) = 1}) = 1",
			"∀v:num. v ∈ V ⇒ π(v) ∈ Ω",
		},
		Conclusion: "∃g:(num → port_environment(tile_label(C))). " +
			"    «lift»(g) ∧ " +
			"    (∀h:(num → port_environment(tile_label(C))). «lift»(h) ⇒ ∀v:num. v ∈ V ⇒ h(v) = g(v))",
		Abbrev: Abbrev{
			{Name: "socket", Text: "λx:port_environment(tile_label(C)). λp:num. " +
				"    ((x.own, p), (x.report(p), x.back(p)))"},
			{Name: "lift", Text: "λg:(num → port_environment(tile_label(C))). " +
				"    (∀v:num. v ∈ V ⇒ g(v) ∈ «tiles» ∧ g(v).own.profile = π(v)) ∧ " +
				"    sockets_joined(V, σ, g, «socket»)"},
		},
	},
		func(
			arg *Argument,
			n, N, A, B, a, K *Expr[Nat],
			t, s *Expr[resetCheck],
			ν, r *Arrow[Nat, Nat],
			θ *Arrow[C, Nat],
			Ω *Expr[Set[C]],
			V *Expr[Set[Nat]],
			σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
			π *Arrow[Nat, C],
			valid, naming, scheme, portMap, small, panel, oneRoot, profiles Fact,
		) {
			marks := arg.TermAs[Fun[Nat, Nat]]("λv:num. θ(π(v))")
			y, panelLabels := arg.ObtainAs[Fun[Nat, Nat]](
				"the panel check passes exactly one labelling y of the panel",
				"∃y:(num → num). "+
					"    port_checks(V, σ, λv:num. θ(π(v)), A, t, y) ∧ "+
					"    (∀x:(num → num). port_checks(V, σ, λv:num. θ(π(v)), A, t, x) ⇒ x = y)",
				By(valid.At(V, σ, marks), portMap, small, panel))
			named := arg.Have(
				"with one root, the names ν∘y tell the vertices apart, below N",
				"port_names(V, N, λv:num. ν(y(v)))",
				By(naming.At(V, σ, marks, y), portMap, oneRoot, panelLabels))
			names := arg.TermAs[Fun[Nat, Nat]]("λv:num. ν(y(v))")
			w, separatorLabels := arg.ObtainAs[Fun[Nat, Nat]](
				"so the separator check passes exactly one labelling w of those names",
				"∃w:(num → num). "+
					"    port_checks(V, σ, λv:num. ν(y(v)), B, s, w) ∧ "+
					"    (∀x:(num → num). port_checks(V, σ, λv:num. ν(y(v)), B, s, x) ⇒ x = w)",
				By(scheme, portMap, named, certified_separator.PortSchemeDef.At(a, K, N, B, s, r)))
			panelRange := arg.Have(
				"y lies below A on V and vanishes off it",
				"(∀u:num. u ∈ V ⇒ y(u) < A) ∧ (∀u:num. u ∉ V ⇒ y(u) = 0)",
				By(
					panelLabels,
					port_tree_label.PortChecksDef.At(V, σ, marks, A, t, y),
					certified_separator.LabelAlphabet.At(V, A, y)))
			separatorRange := arg.Have(
				"w lies below B on V and vanishes off it",
				"(∀u:num. u ∈ V ⇒ w(u) < B) ∧ (∀u:num. u ∉ V ⇒ w(u) = 0)",
				By(
					separatorLabels,
					port_tree_label.PortChecksDef.At(V, σ, names, B, s, w),
					certified_separator.LabelAlphabet.At(V, B, w)))
			_, ℓDef := arg.LetAs[Fun[Nat, resetLabel]]("ℓ", "λv:num. tile_label_of(π(v), y(v), w(v))")
			G, GDef := arg.LetAs[Fun[Nat, resetTile]](
				"G",
				"λv:num. "+
					"    port_environment_of(ℓ(v), "+
					"        λi:num. COND(i < 4, ℓ(fst(σ((v, i)))), ℓ(v)), "+
					"        λi:num. COND(i < 4, snd(σ((v, i))), 0))")
			parts := arg.Have(
				"ℓ(v) is the label packed from the profile, the panel label and the separator label of v",
				"∀v:num. ℓ(v).profile = π(v) ∧ ℓ(v).panel = y(v) ∧ ℓ(v).separator = w(v)",
				Simp(Fwd(ℓDef), TileLabelData.Parts),
				Basic())
			tiled := arg.Have(
				"G(v) carries ℓ(v), reports at a port the label and "+
					"the port behind it, and ℓ(v) and 0 off the ports",
				"(∀v:num. G(v).own = ℓ(v)) ∧ "+
					"(∀v i:num. i < 4 ⇒ G(v).report(i) = ℓ(fst(σ((v, i)))) ∧ G(v).back(i) = snd(σ((v, i)))) ∧ "+
					"(∀v i:num. ¬(i < 4) ⇒ G(v).report(i) = ℓ(v) ∧ G(v).back(i) = 0)",
				Simp(Fwd(GDef), PortEnvironmentData.Parts),
				Expect(Basic(),
					Case(
						"at a port the report is the label behind it, and the port it arrives at",
						Derive(func(b *Argument) {
							b.FixAs[Nat]("v")
							b.FixAs[Nat]("i")
							port := b.Assume()
							b.Show(
								"below 4 the conditionals that define the reports of G take their first branch",
								By(port))
						})),
					Case(
						"off the ports it is ℓ(v) and 0",
						Derive(func(b *Argument) {
							b.FixAs[Nat]("v")
							b.FixAs[Nat]("i")
							off := b.Assume()
							b.Show(
								"from 4 on the conditionals take their second branch",
								By(off))
						}))))
			joined := arg.Have(
				"the port map joins the sockets of G: each dart "+
					"reports the label behind it and the port it arrives at",
				"sockets_joined(V, σ, G, «socket»)",
				Simp(Fwd(disk_knit.SocketsJoinedDef)),
				Derive(func(b *Argument) {
					d := b.FixAs[Prod[Nat, Nat]]("d")
					dart := b.Assume()
					partner := b.TermAs[Prod[Nat, Nat]]("σ(d)")
					paired := b.Have(
						"σ(d) is a dart, which σ carries back to d",
						"σ(d) ∈ port_darts(V) ∧ σ(σ(d)) = d",
						By(dart, portMap, port_map.PortMapOnDef.At(V, σ)))
					ports := b.Have(
						"both ports are below 4",
						"snd(d) < 4 ∧ snd(σ(d)) < 4",
						By(dart, paired, port_map.PortDartMember.At(V, d), port_map.PortDartMember.At(V, partner)))
					b.Show(
						"the socket at σ(d) is the reverse of the socket at d",
						Simp(Fwd(pairs.PairSwapDef), Fwd(pairs.Fst), Fwd(pairs.Snd), Fwd(pairs.PairEq)),
						By(Normalized, tiled, ports, paired, pairs.PairEta.At(d), pairs.PairEta.At(partner)))
				}))
			read := arg.Have(
				"the tiles of G give back the marks and names of the panel and the labels y and w",
				"(λv:num. θ(G(v).own.profile)) = (λv:num. θ(π(v))) ∧ "+
					"(λv:num. ν(G(v).own.panel)) = (λv:num. ν(y(v))) ∧ "+
					"normalize_on(V, 0, λv:num. G(v).own.panel) = y ∧ "+
					"normalize_on(V, 0, λv:num. G(v).own.separator) = w",
				SplitConjAll(
					Case(
						"the marks",
						Funext(),
						Derive(func(b *Argument) {
							b.FixAs[Nat]("v")
							b.Show(
								"the profile of G(v) is π(v)",
								By(tiled, parts))
						})),
					Case(
						"the names",
						Funext(),
						Derive(func(b *Argument) {
							b.FixAs[Nat]("v")
							b.Show(
								"the panel label of G(v) is y(v)",
								By(tiled, parts))
						})),
					Case(
						"the panel labels, which vanish off V",
						Simp(Fwd(functions.NormalizeOnDef)),
						Funext(),
						Derive(func(b *Argument) {
							b.FixAs[Nat]("v")
							b.Show(
								"on V the panel label of G(v), off V zero",
								By(tiled, parts, panelRange))
						})),
					Case(
						"and the separator labels, which vanish off V",
						Simp(Fwd(functions.NormalizeOnDef)),
						Funext(),
						Derive(func(b *Argument) {
							b.FixAs[Nat]("v")
							b.Show(
								"on V the separator label of G(v), off V zero",
								By(tiled, parts, separatorRange))
						}))))
			label := arg.TermAs[Fun[resetLabel, Nat]]("λℓ:tile_label(C). ℓ.panel")
			separator := arg.TermAs[Fun[resetLabel, Nat]]("λℓ:tile_label(C). ℓ.separator")
			mark := arg.TermAs[Fun[resetLabel, Nat]]("λℓ:tile_label(C). θ(ℓ.profile)")
			name := arg.TermAs[Fun[resetLabel, Nat]]("λℓ:tile_label(C). ν(ℓ.panel)")
			panelPass := arg.Have(
				"each tile of G passes the panel check, its panel label below A",
				Statement{
					Binders: "∀v:num.",
					Hypotheses: []string{
						"v ∈ V",
					},
					Conclusion: "G(v).own.panel < A ∧ " +
						"port_passes(t, " +
						"    θ(G(v).own.profile), " +
						"    G(v).own.panel, " +
						"    G(v).back, " +
						"    λi:num. θ(G(v).report(i).profile), " +
						"    λi:num. G(v).report(i).panel)",
				},
				By(portMap, joined, panelLabels, read, At(EnvironmentChecks, A, t, mark, label, V, σ, G)))
			separatorPass := arg.Have(
				"and the separator check, its separator label below B",
				Statement{
					Binders: "∀v:num.",
					Hypotheses: []string{
						"v ∈ V",
					},
					Conclusion: "G(v).own.separator < B ∧ " +
						"port_passes(s, " +
						"    ν(G(v).own.panel), " +
						"    G(v).own.separator, " +
						"    G(v).back, " +
						"    λi:num. ν(G(v).report(i).panel), " +
						"    λi:num. G(v).report(i).separator)",
				},
				By(portMap, joined, separatorLabels, read, At(EnvironmentChecks, B, s, name, separator, V, σ, G)))
			arg.Take(G)
			arg.Show(
				"G lifts the listing, and every lift is G on V",
				SplitConj(
					Case(
						"G lifts the listing",
						SplitConj(
							Case(
								"each G(v) is a tile with profile π(v)",
								Derive(func(b *Argument) {
									v := b.FixAs[Nat]("v")
									inV := b.Assume()
									behind := b.Have(
										"G(v) reports at each port a label of a vertex of V and a port",
										Statement{
											Binders: "∀i:num.",
											Hypotheses: []string{
												"i < 4",
											},
											Conclusion: "G(v).report(i).profile ∈ Ω ∧ " +
												"G(v).report(i).panel < A ∧ " +
												"G(v).report(i).separator < B ∧ " +
												"G(v).back(i) < 4",
										},
										Derive(func(c *Argument) {
											i := c.FixAs[Nat]("i")
											port := c.Assume()
											u := c.TermAs[Nat]("fst(σ((v, i)))")
											c.Show(
												"the vertex behind lies in V, and its profile and labels are in range",
												By(
													tiled,
													parts.At(u),
													port,
													inV,
													portMap,
													profiles.At(u),
													panelRange,
													separatorRange,
													port_map.PortMapDart.At(V, σ, v, i)))
										}))
									tile := b.Have(
										"G(v) passes every condition of a tile",
										"G(v).own.profile ∈ Ω ∧ "+
											"G(v).own.panel < A ∧ "+
											"G(v).own.separator < B ∧ "+
											"(∀i:num. "+
											"    i < 4 ⇒ "+
											"    G(v).report(i).profile ∈ Ω ∧ "+
											"    G(v).report(i).panel < A ∧ "+
											"    G(v).report(i).separator < B ∧ "+
											"    G(v).back(i) < 4) ∧ "+
											"(∀i:num. ¬(i < 4) ⇒ G(v).report(i) = G(v).own ∧ G(v).back(i) = 0) ∧ "+
											"port_passes(t, "+
											"    θ(G(v).own.profile), "+
											"    G(v).own.panel, "+
											"    G(v).back, "+
											"    λi:num. θ(G(v).report(i).profile), "+
											"    λi:num. G(v).report(i).panel) ∧ "+
											"port_passes(s, "+
											"    ν(G(v).own.panel), "+
											"    G(v).own.separator, "+
											"    G(v).back, "+
											"    λi:num. ν(G(v).report(i).panel), "+
											"    λi:num. G(v).report(i).separator)",
										SplitConjAll(
											Case(
												"its profile π(v) lies in Ω",
												By(tiled, parts.At(v), profiles.At(v), inV)),
											Case(
												"its panel label lies below A",
												By(panelPass.At(v), inV)),
											Case(
												"its separator label lies below B",
												By(separatorPass.At(v), inV)),
											Case(
												"its reports are in range",
												By(behind)),
											Case(
												"off the ports it reports itself at port 0",
												By(Normalized, tiled)),
											Case(
												"it passes the panel check",
												By(panelPass.At(v), inV)),
											Case(
												"and the separator check",
												By(separatorPass.At(v), inV))))
									b.Show(
										"so G(v) is a tile, and its profile is π(v)",
										By(tile, tiled, parts.At(v)))
								})),
							Case(
								"and the port map joins its sockets",
								By(joined)))),
					Case(
						"any lift h is G on V",
						Derive(func(b *Argument) {
							h := b.FixAs[Fun[Nat, resetTile]]("h")
							lifted := b.Conjuncts(
								b.Assume(),
								"each h(v) is a tile with profile π(v)",
								"and the port map joins its sockets")
							hTiles, hJoined := lifted[0], lifted[1]
							hPanel := b.Have(
								"each tile of h passes the panel check, its panel label below A",
								Statement{
									Binders: "∀v:num.",
									Hypotheses: []string{
										"v ∈ V",
									},
									Conclusion: "h(v).own.panel < A ∧ " +
										"port_passes(t, " +
										"    θ(h(v).own.profile), " +
										"    h(v).own.panel, " +
										"    h(v).back, " +
										"    λi:num. θ(h(v).report(i).profile), " +
										"    λi:num. h(v).report(i).panel)",
								},
								By(hTiles))
							hSeparator := b.Have(
								"and the separator check, its separator label below B",
								Statement{
									Binders: "∀v:num.",
									Hypotheses: []string{
										"v ∈ V",
									},
									Conclusion: "h(v).own.separator < B ∧ " +
										"port_passes(s, " +
										"    ν(h(v).own.panel), " +
										"    h(v).own.separator, " +
										"    h(v).back, " +
										"    λi:num. ν(h(v).report(i).panel), " +
										"    λi:num. h(v).report(i).separator)",
								},
								By(hTiles))
							hLabels := b.TermAs[Fun[Nat, Nat]]("normalize_on(V, 0, λv:num. h(v).own.panel)")
							hChecks := b.Have(
								"the panel labels of h pass the panel check on the map, read with the marks of its tiles",
								"port_checks(V, σ, λv:num. θ(h(v).own.profile), A, t, normalize_on(V, 0, λv:num. h(v).own.panel))",
								By(portMap, hJoined, hPanel, At(EnvironmentChecks, A, t, mark, label, V, σ, h)))
							hMarks := b.TermAs[Fun[Nat, Nat]]("λv:num. θ(h(v).own.profile)")
							hPanelLabels := b.Have(
								"so they are the panel labelling y",
								"normalize_on(V, 0, λv:num. h(v).own.panel) = y",
								Derive(func(c *Argument) {
									sameMarks := c.Have(
										"the marks of the tiles of h are those of the panel",
										"∀v:num. v ∈ V ⇒ θ(h(v).own.profile) = θ(π(v))",
										By(hTiles))
									onPanel := c.Have(
										"so they pass the panel check read with the marks of the panel",
										"port_checks(V, σ, λv:num. θ(π(v)), A, t, normalize_on(V, 0, λv:num. h(v).own.panel))",
										By(
											hChecks,
											sameMarks,
											portMap,
											At(panel_certificate.PortChecksInputs, V, σ, hMarks, marks, A, t, hLabels)))
									c.Show(
										"which y alone passes",
										By(onPanel, panelLabels))
								}))
							hY := b.Have(
								"on V the panel labels of h are those of y",
								"∀v:num. v ∈ V ⇒ h(v).own.panel = y(v)",
								Derive(func(c *Argument) {
									v := c.FixAs[Nat]("v")
									inV := c.Assume()
									c.Show(
										"normalized on V the panel labels of h are y",
										By(
											Normalized,
											hPanelLabels,
											inV,
											functions.NormalizeOnIn.At(
												V,
												c.TermAs[Nat]("0"),
												c.TermAs[Fun[Nat, Nat]]("λv:num. h(v).own.panel"),
												v)))
								}))
							hSeparatorLabels := b.TermAs[Fun[Nat, Nat]]("normalize_on(V, 0, λv:num. h(v).own.separator)")
							hSeparatorChecks := b.Have(
								"the separator labels of h pass the separator check, read with the names of its tiles",
								"port_checks(V, "+
									"    σ, "+
									"    λv:num. ν(h(v).own.panel), "+
									"    B, "+
									"    s, "+
									"    normalize_on(V, 0, λv:num. h(v).own.separator))",
								By(portMap, hJoined, hSeparator, At(EnvironmentChecks, B, s, name, separator, V, σ, h)))
							hSeparatorEq := b.Have(
								"so the separator labels of h are the separator labelling w",
								"normalize_on(V, 0, λv:num. h(v).own.separator) = w",
								Derive(func(c *Argument) {
									hNames := c.TermAs[Fun[Nat, Nat]]("λv:num. ν(h(v).own.panel)")
									onNames := c.Have(
										"they pass the separator check read with the names ν∘y",
										"port_checks(V, σ, λv:num. ν(y(v)), B, s, normalize_on(V, 0, λv:num. h(v).own.separator))",
										By(
											hSeparatorChecks,
											hY,
											portMap,
											At(panel_certificate.PortChecksInputs, V, σ, hNames, names, B, s, hSeparatorLabels)))
									c.Show(
										"which w alone passes",
										By(onNames, separatorLabels))
								}))
							hW := b.Have(
								"on V the separator labels of h are those of w",
								"∀v:num. v ∈ V ⇒ h(v).own.separator = w(v)",
								Derive(func(c *Argument) {
									v := c.FixAs[Nat]("v")
									inV := c.Assume()
									c.Show(
										"normalized on V the separator labels of h are w",
										By(
											Normalized,
											hSeparatorEq,
											inV,
											functions.NormalizeOnIn.At(
												V,
												c.TermAs[Nat]("0"),
												c.TermAs[Fun[Nat, Nat]]("λv:num. h(v).own.separator"),
												v)))
								}))
							own := b.Have(
								"so each tile of h carries the label ℓ(v)",
								"∀v:num. v ∈ V ⇒ h(v).own = ℓ(v)",
								Derive(func(c *Argument) {
									v := c.FixAs[Nat]("v")
									inV := c.Assume()
									c.Show(
										"a label is its profile, its panel label and its separator label",
										Simp(TileLabelData.Parts),
										By(Normalized, hTiles.At(v), hY.At(v), hW.At(v), parts.At(v), inV))
								}))
							v := b.FixAs[Nat]("v")
							inV := b.Assume()
							hSockets := b.Simplified(
								hJoined,
								Fwd(disk_knit.SocketsJoinedDef),
								Fwd(pairs.PairSwapDef),
								Fwd(pairs.Fst),
								Fwd(pairs.Snd),
								Fwd(pairs.PairEq))
							sameReports := b.Have(
								"h(v) reports what G(v) reports",
								"h(v).report = G(v).report ∧ h(v).back = G(v).back",
								SplitConj(
									Case(
										"the labels",
										Funext(),
										Derive(func(c *Argument) {
											i := c.FixAs[Nat]("i")
											c.Cases(c.TermAs[Bool]("i < 4"))
											c.When(
												"at a port both report the label behind it, which h carries as ℓ",
												func(d *Argument, port Fact) {
													u := d.TermAs[Nat]("fst(σ((v, i)))")
													dart := d.TermAs[Prod[Nat, Nat]]("(v, i)")
													d.Show(
														"the joined socket of h at (v, i) reports the label of the vertex behind, in V",
														By(
															hSockets.At(dart),
															port,
															inV,
															portMap,
															own.At(u),
															tiled,
															port_map.PortDartAt.At(V, v, i),
															port_map.PortMapDart.At(V, σ, v, i),
															pairs.Fst.At(v, i),
															pairs.Snd.At(v, i)))
												})
											c.Otherwise(
												"off the ports both report their own label ℓ(v)",
												func(d *Argument, off Fact) {
													d.Show(
														"both report their own label",
														By(hTiles.At(v), off, inV, own.At(v), tiled))
												})
										})),
									Case(
										"and the ports",
										Funext(),
										Derive(func(c *Argument) {
											i := c.FixAs[Nat]("i")
											c.Cases(c.TermAs[Bool]("i < 4"))
											c.When(
												"at a port both report the port the dart arrives at",
												func(d *Argument, port Fact) {
													dart := d.TermAs[Prod[Nat, Nat]]("(v, i)")
													d.Show(
														"the joined socket of h at (v, i) reports the port behind",
														By(
															hSockets.At(dart),
															port,
															inV,
															tiled,
															port_map.PortDartAt.At(V, v, i),
															pairs.Fst.At(v, i),
															pairs.Snd.At(v, i)))
												})
											c.Otherwise(
												"off the ports both report port 0",
												func(d *Argument, off Fact) {
													d.Show(
														"both report port 0",
														By(hTiles.At(v), off, inV, tiled))
												})
										}))))
							b.Show(
								"a tile is its label, its reports and its ports",
								Simp(PortEnvironmentData.Parts),
								By(sameReports, own.At(v), inV, tiled))
						}))))
		}),
})}
