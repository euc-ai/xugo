package catalog_round

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_value"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/port_map"
	"github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_sum"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/real/real_zpow"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/registry"
)

// DescriptorAlternatives — the alternatives of one descriptor in a compression round. A window is
// ready at width w when it is a nonempty connected window on at most K vertices, with a stub unless
// it has a terminal, heats at most K, tables bounded by 2 to the width (θ + 1)·2w of their heat θ
// that vanish from the label 2^((K + 1)·2w) on, and from 2^(2w) on at heat 0, and at most
// 2^((θ + 1)w) states for a table of heat θ. Such a window has a set of alternatives
// (disk_alternatives_of): at most 2^(2·2w) connected windows with its stubs whose boundary values,
// scaled by 2 to their exponents, sum to its own, with exponents in the low and high windows, at
// most 36 vertices for each of its own, heats at most K, tables within the wide width and graded by
// heat, and 4a times the new volume paid by the old volume, 4aK per terminal, 36a per stub and the
// damage of a low or high shift. A window with a terminal or a warm record is its own one
// alternative, at exponent 0 and every heat lowered by one (CooledAlternative). A cold window has a
// stub and tables within 2^(2w), so the patch at width 2w expands it into connected disks on at
// most 9s vertices, s being at most four times its vertices (StubCount); an alternative takes heat
// K when its exponent shifts low or high and heat 0 otherwise, where its exponent is calm and its
// tables narrow (FreshAlternative), so its tables lie within the width of its heat and their states
// are counted by TableStatesCount. The sockets of the alternatives are left free: no clause reads
// them.
var DescriptorAlternatives = descriptorAlternativesThm{family.Add(registry.ProofEntry{
	Name: "DescriptorAlternatives",
	Key:  "prop_f33c71948af58e78",
	Reading: "U is the window of the descriptor, τ its port map and b its s stubs; at a " +
		"vertex u, t(u), β(u), f(u) and θ(u) are the terminal mark, the observed bit, the table " +
		"and the heat of its record. W is a width from which the patch expands every part at " +
		"the windows «low»(a, K, M) and «high»(a, K, M), and M its margin. Λ holds the " +
		"alternatives: their count, windows, port maps, stubs and exponents, and at a vertex of " +
		"an alternative its mark, bit, heat and table. The states of a table are the labellings " +
		"of its four ports, 0 elsewhere, where it does not vanish; the patch width is 2w.",
	Build: family.Theorem(Statement{
		Binders: "∀K M a W w:num. " +
			"∀U:set(num). " +
			"∀τ:(prod(num, num) → prod(num, num)). " +
			"∀s:num. " +
			"∀b:(num → prod(num, num)). " +
			"∀t β:(num → num). " +
			"∀f:(num → (num → num) → int). " +
			"∀θ:(num → num).",
		Hypotheses: []string{
			"W ≤ 2 * w",
			"disk_patch_expands(K, M, «low»(a, K, M), «high»(a, K, M), W)",
			"U ≠ ∅",
			"port_window(U, τ, s, b)",
			"graph_connected(U, port_simple(τ))",
			"card(U) ≤ K",
			"(∀u:num. u ∈ U ⇒ t(u) = 0) ⇒ 0 < s",
			"∀u:num. u ∈ U ⇒ θ(u) ≤ K",
			"∀u:num. ∀y:(num → num). u ∈ U ⇒ |f(u, y)| ≤ 2 ^ ((θ(u) + 1) * (2 * w))",
			"∀u:num. ∀y:(num → num). ∀p:num. u ∈ U ∧ p < 4 ∧ 2 ^ ((K + 1) * (2 * w)) ≤ y(p) ⇒ f(u, y) = 0",
			"∀u:num. ∀y:(num → num). ∀p:num. u ∈ U ∧ θ(u) = 0 ∧ p < 4 ∧ 2 ^ (2 * w) ≤ y(p) ⇒ f(u, y) = 0",
			"∀u:num. u ∈ U ⇒ finite(«states»(f(u))) ∧ card(«states»(f(u))) ≤ 2 ^ ((θ(u) + 1) * w)",
		},
		Conclusion: "∃Λ:disk_alternatives(B). disk_alternatives_of(K, M, a, w, U, τ, s, b, t, β, f, θ, Λ)",
		Abbrev: Abbrev{
			{Name: "states", Text: "λf:((num → num) → int). " +
				"    {y:num → num | (∀i:num. ¬(i < 4) ⇒ y(i) = 0) ∧ f(y) ≠ 0}"},
		},
	},
		func(
			arg *Argument,
			K, M, a, W, w *Expr[Nat],
			U *Expr[Set[Nat]],
			τ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
			s *Expr[Nat],
			b *Arrow[Nat, Prod[Nat, Nat]],
			t, β *Arrow[Nat, Nat],
			f *Arrow2[Nat, Fun[Nat, Nat], Int],
			θ *Arrow[Nat, Nat],
			past, patch, nonempty, window, connected, small, stubUnlessTerminal, heats, bounded, vanishing,
			coldVanishing, states Fact,
		) {
			parts := arg.Conjuncts(
				arg.Unfolded(window, port_map.PortWindowDef),
				"τ is a port map on U",
				"its stubs are listed once each",
				"at open darts")
			mapped, listed, opened := parts[0], parts[1], parts[2]
			patchWidth := arg.TermAs[Nat]("2 * w")
			finite := arg.Have(
				"the window is finite",
				"finite(U)",
				By(mapped, port_map.PortMapFinite.At(U, τ)))
			arg.Cases(arg.TermAs[Bool]("∀u:num. u ∈ U ⇒ t(u) = 0 ∧ θ(u) = 0"))
			arg.When(
				"no record of the window is a terminal or is warm: the patch expands it",
				func(p *Argument, cold Fact) {
					noTerminal := p.Have(
						"no record is a terminal",
						"∀u:num. u ∈ U ⇒ t(u) = 0",
						By(cold))
					stub := p.Have(
						"so the window has a stub",
						"0 < s",
						By(noTerminal, stubUnlessTerminal))
					narrowBound := p.Have(
						"at heat 0 the tables are bounded by 2^(2w)",
						"∀v:num. ∀y:(num → num). v ∈ U ⇒ |f(v, y)| ≤ 2 ^ (2 * w)",
						Derive(func(q *Argument) {
							v := q.FixAs[Nat]("v")
							y := q.FixAs[Fun[Nat, Nat]]("y")
							vertex := q.Assume()
							q.Show(
								"the bound 2^((θ(v) + 1)·2w) at θ(v) = 0",
								ByArith(
									vertex,
									bounded.At(v, y),
									cold.At(v),
									nat_order.PowTwoMonotone.At(q.TermAs[Nat]("(θ(v) + 1) * (2 * w)"), patchWidth)))
						}))
					narrow := p.Have(
						"and vanish from 2^(2w) on, so they lie within 2^(2w)",
						"disk_tables_within(U, 2 * w, f)",
						By(narrowBound, coldVanishing, cold, disk_value.DiskTablesWithinDef.At(U, patchWidth, f)))
					expands := p.Unfolded(patch, DiskPatchExpandsDef)
					_, counted := p.UnpackAs[Nat](
						GroupPremises(past, window, small, stub, narrow, expands.At(patchWidth, U, τ, s, b, f)),
						"l")
					count := p.Conjuncts(
						counted,
						"the patch gives at most 2^(2·2w) alternatives",
						"which are connected disks expanding the window's value")
					atMost, disks := count[0], count[1]
					_, _, _, _, _, expanded := p.Unpack5As[
						Fun[Nat, Set[Nat]],
						Fun2[Nat, Prod[Nat, Nat], Prod[Nat, Nat]],
						Fun2[Nat, Nat, Prod[Nat, Nat]],
						Fun3[Nat, Nat, Fun[Nat, Nat], Int],
						Fun[Nat, Int]](disks, "D", "π", "d", "G", "e")
					piece := p.Conjuncts(
						expanded,
						"each alternative is a connected disk on at most 9s vertices with bounded exponent and tables",
						"and their scaled boundary values sum to the window's")
					alternatives, sums := piece[0], piece[1]
					darts := p.Have(
						"the stubs are darts of the window",
						"port_boundary(s, b) ⊆ port_darts(U)",
						BySets(opened, port_map.PortOpenDef.At(U, τ)))
					fewStubs := p.Have(
						"so there are at most four for each vertex",
						"s ≤ 4 * card(U)",
						By(finite, listed, darts, At(port_map.StubCount, U, s, b)))
					margin := p.Have(
						"the low window is past twice the margin",
						"2 * M < «low»(a, K, M)",
						ByArith())
					fresh := p.Have(
						"an alternative that is neither low nor high is calm, and its "+
							"vertices are paid by the stubs at heat 0 and by the damage at heat K",
						Statement{
							Binders: "∀i:num.",
							Hypotheses: []string{
								"i < l",
							},
							Conclusion: "(disk_low_shift(«low»(a, K, M) * (2 * w), e(i)) = 0 ∧ " +
								"    disk_high_shift(«high»(a, K, M) * (2 * w), e(i)) = 0 ⇒ " +
								"    -int_of_num((«low»(a, K, M) - M) * (2 * w)) < e(i) ∧ " +
								"    e(i) < int_of_num(«high»(a, K, M) * (2 * w))) ∧ " +
								"4 * a * card(D(i)) ≤ 36 * a * s ∧ " +
								"4 * a * (card(D(i)) * «q»(a, K) ^ K) ≤ «damage»(a, K)",
						},
						Derive(func(q *Argument) {
							i := q.FixAs[Nat]("i")
							index := q.Assume()
							few := q.Have(
								"the alternative has at most 9s vertices",
								"card(D(i)) ≤ 9 * s",
								By(index, alternatives.At(i)))
							q.Show(
								"with at most 4·card(U) stubs on at most K vertices",
								By(
									margin,
									few,
									fewStubs,
									small,
									At(
										FreshAlternative,
										q.TermAs[Int]("e(i)"),
										a,
										K,
										M,
										q.TermAs[Nat]("«low»(a, K, M)"),
										patchWidth,
										q.TermAs[Nat]("card(D(i))"),
										s,
										q.TermAs[Nat]("card(U)"))))
						}))
					_, heatDef := p.LetAs[Fun[Nat, Nat]](
						"H",
						"λi:num. "+
							"    COND(2 * e(i) ≤ -int_of_num(«low»(a, K, M) * (2 * w)) ∨ "+
							"        int_of_num(«high»(a, K, M) * (2 * w)) ≤ e(i), "+
							"        K, "+
							"        0)")
					heat := p.Have(
						"the heat of an alternative is K when its exponent is low or high, and 0 otherwise",
						"∀i:num. "+
							"    (2 * e(i) ≤ -int_of_num(«low»(a, K, M) * (2 * w)) ∨ "+
							"        int_of_num(«high»(a, K, M) * (2 * w)) ≤ e(i) ⇒ "+
							"        H(i) = K) ∧ "+
							"    (¬(2 * e(i) ≤ -int_of_num(«low»(a, K, M) * (2 * w)) ∨ "+
							"            int_of_num(«high»(a, K, M) * (2 * w)) ≤ e(i)) ⇒ "+
							"        H(i) = 0)",
						By(heatDef))
					graded := p.Have(
						"the tables of an alternative lie within the width of its heat",
						"∀i:num. i < l ⇒ disk_tables_within(D(i), 1000 * (H(i) + 1) * (2 * w), G(i))",
						Derive(func(q *Argument) {
							i := q.FixAs[Nat]("i")
							index := q.Assume()
							q.Cases(
								q.TermAs[Bool](
									"2 * e(i) ≤ -int_of_num(«low»(a, K, M) * (2 * w)) ∨ int_of_num(«high»(a, K, M) * (2 * w)) ≤ e(i)"))
							q.When(
								"at a low or high exponent the heat is K and the width the wide one",
								func(r *Argument, exceptional Fact) {
									width := r.Have(
										"the width of heat K",
										"1000 * (H(i) + 1) * (2 * w) = 1000 * (K + 1) * (2 * w)",
										ByArith(exceptional, heat.At(i)))
									r.Do(width.Rw())
									r.Show(
										"where the patch puts every alternative",
										By(index, alternatives.At(i)))
								})
							q.Otherwise(
								"otherwise the heat is 0 and the exponent calm",
								func(r *Argument, calm Fact) {
									width := r.Have(
										"the width of heat 0",
										"1000 * (H(i) + 1) * (2 * w) = 1000 * (2 * w)",
										ByArith(calm, heat.At(i)))
									r.Do(width.Rw())
									r.Show(
										"where the patch puts a calm alternative",
										By(
											calm,
											index,
											alternatives.At(i),
											fresh.At(i),
											At(DiskLowShiftDef, r.TermAs[Nat]("«low»(a, K, M) * (2 * w)"), r.TermAs[Int]("e(i)")),
											At(DiskHighShiftDef, r.TermAs[Nat]("«high»(a, K, M) * (2 * w)"), r.TermAs[Int]("e(i)"))))
								})
						}))
					hot := p.Have(
						"a heat is at most K",
						"∀i:num. H(i) ≤ K",
						Derive(func(q *Argument) {
							i := q.FixAs[Nat]("i")
							q.Cases(
								q.TermAs[Bool](
									"2 * e(i) ≤ -int_of_num(«low»(a, K, M) * (2 * w)) ∨ int_of_num(«high»(a, K, M) * (2 * w)) ≤ e(i)"))
							q.When(
								"it is K",
								func(r *Argument, exceptional Fact) {
									r.Show(
										"at a low or high exponent",
										ByArith(exceptional, heat.At(i)))
								})
							q.Otherwise(
								"or 0",
								func(r *Argument, calm Fact) {
									r.Show(
										"elsewhere",
										ByArith(calm, heat.At(i)))
								})
						}))
					size := p.Have(
						"an alternative has at most 36 vertices for each vertex of the window",
						"∀i:num. i < l ⇒ card(D(i)) ≤ 36 * card(U)",
						Derive(func(q *Argument) {
							i := q.FixAs[Nat]("i")
							index := q.Assume()
							q.Show(
								"at most 9s, and s ≤ 4·card(U)",
								ByArith(index, alternatives.At(i), fewStubs))
						}))
					stateCount := p.Have(
						"a table within the width of its heat has at most as many states as that width allows",
						Statement{
							Binders: "∀i u:num.",
							Hypotheses: []string{
								"i < l",
								"u ∈ D(i)",
							},
							Conclusion: "finite(«states»(G(i, u))) ∧ " +
								"card(«states»(G(i, u))) ≤ 2 ^ (4 * (1000 * (H(i) + 1) * (2 * w)))",
						},
						Derive(func(q *Argument) {
							i := q.FixAs[Nat]("i")
							q.FixAs[Nat]("u")
							vertex := q.Assume()
							refuses := q.Have(
								"the table at u vanishes from 2 to that width on",
								"∀y:(num → num). ∀p:num. p < 4 ∧ 2 ^ (1000 * (H(i) + 1) * (2 * w)) ≤ y(p) ⇒ G(i, u, y) = 0",
								By(
									vertex,
									graded.At(i),
									disk_value.DiskTablesWithinDef.At(
										q.TermAs[Set[Nat]]("D(i)"),
										q.TermAs[Nat]("1000 * (H(i) + 1) * (2 * w)"),
										q.TermAs[Fun2[Nat, Fun[Nat, Nat], Int]]("G(i)"))))
							q.Show(
								"its four labels lie below 2 to that width",
								By(
									refuses,
									At(
										TableStatesCount,
										q.TermAs[Fun[Fun[Nat, Nat], Int]]("G(i, u)"),
										q.TermAs[Nat]("1000 * (H(i) + 1) * (2 * w)"))))
						}))
					volume := p.Have(
						"4a times the volume of an alternative is paid by the "+
							"stubs, or by the damage of its exceptional exponent",
						Statement{
							Binders: "∀i:num.",
							Hypotheses: []string{
								"i < l",
							},
							Conclusion: "4 * a * (Σ_{u∈D(i)} «q»(a, K) ^ H(i)) ≤ " +
								"Σ_{u∈U} «q»(a, K) ^ θ(u) + " +
								"4 * a * K * card({u:num | u ∈ U ∧ t(u) ≠ 0}) + " +
								"36 * a * s + " +
								"«damage»(a, K) * " +
								"(disk_low_shift(«low»(a, K, M) * (2 * w), e(i)) + " +
								"    disk_high_shift(«high»(a, K, M) * (2 * w), e(i)))",
						},
						Derive(func(q *Argument) {
							i := q.FixAs[Nat]("i")
							index := q.Assume()
							finiteWindow := q.Have(
								"the alternative's window is finite",
								"finite(D(i))",
								By(
									index,
									alternatives.At(i),
									port_map.PortWindowDef.At(
										q.TermAs[Set[Nat]]("D(i)"),
										q.TermAs[Fun[Prod[Nat, Nat], Prod[Nat, Nat]]]("π(i)"),
										s,
										q.TermAs[Fun[Nat, Prod[Nat, Nat]]]("d(i)")),
									port_map.PortMapFinite.At(
										q.TermAs[Set[Nat]]("D(i)"),
										q.TermAs[Fun[Prod[Nat, Nat], Prod[Nat, Nat]]]("π(i)"))))
							constant := q.Have(
								"its records share the heat H(i), so its volume is card(D(i))·q^H(i)",
								"Σ_{u∈D(i)} «q»(a, K) ^ H(i) = card(D(i)) * «q»(a, K) ^ H(i)",
								By(
									finiteWindow,
									nat_sum.SumConst.At(q.TermAs[Set[Nat]]("D(i)"), q.TermAs[Nat]("«q»(a, K) ^ H(i)"))))
							q.Cases(q.TermAs[Bool]("2 * e(i) ≤ -int_of_num(«low»(a, K, M) * (2 * w))"))
							q.When(
								"the exponent is low",
								func(r *Argument, low Fact) {
									indicator := r.Have(
										"the indicator of a low exponent is 1",
										"disk_low_shift(«low»(a, K, M) * (2 * w), e(i)) = 1",
										By(low, DiskLowShiftDef))
									hotHere := r.Have(
										"and the heat is K",
										"H(i) = K",
										By(low, heat.At(i)))
									r.Show(
										"the damage pays the volume at heat K",
										ByArith(constant, indicator, hotHere, index, fresh.At(i)))
								})
							q.Otherwise(
								"the exponent is not low",
								func(r *Argument, notLow Fact) {
									r.Cases(r.TermAs[Bool]("int_of_num(«high»(a, K, M) * (2 * w)) ≤ e(i)"))
									r.When(
										"it is high",
										func(c *Argument, high Fact) {
											indicator := c.Have(
												"the indicator of a high exponent is 1",
												"disk_high_shift(«high»(a, K, M) * (2 * w), e(i)) = 1",
												By(high, DiskHighShiftDef))
											hotHere := c.Have(
												"and the heat is K",
												"H(i) = K",
												By(high, heat.At(i)))
											c.Show(
												"the damage pays the volume at heat K",
												ByArith(constant, indicator, hotHere, index, fresh.At(i)))
										})
									r.Otherwise(
										"it is neither low nor high",
										func(c *Argument, notHigh Fact) {
											cool := c.Have(
												"the heat is 0",
												"H(i) = 0",
												By(notLow, notHigh, heat.At(i)))
											c.Show(
												"the stubs pay the volume at heat 0",
												ByArith(constant, cool, index, fresh.At(i)))
										})
								})
						}))
					p.Take(p.TermAs[DiskAlternatives[B]](
						"disk_alternatives_pack(l, " +
							"    D, " +
							"    π, " +
							"    d, " +
							"    e, " +
							"    λj:num. λu:num. 0, " +
							"    λj:num. λu:num. 0, " +
							"    λj:num. λu:num. H(j), " +
							"    G, " +
							"    λj:num. λu:num. λp:num. εk:prod(B, B). k = k)"))
					p.Show(
						"the patch's alternatives, their records of mark 0 and heat H, serve the window",
						Unfold(DiskAlternativesOfDef),
						SplitConjAll(
							Case(
								"there are at most 2^(2·2w) of them",
								By(atMost)),
							Case(
								"they are nonempty connected windows with the stubs",
								By(alternatives)),
							Case(
								"of bounded exponent",
								By(alternatives)),
							Case(
								"and of size at most 36 for each vertex of the window",
								By(size)),
							Case(
								"a window without terminals has no root, old or new",
								Derive(func(r *Argument) {
									r.FixAs[Nat]("j")
									r.Assume()
									never := r.Have(
										"a vertex of mark 0 is not marked 1",
										"∀u:num. ¬(u ∈ D(j) ∧ 0 = 1)",
										ByArith())
									none := r.Have(
										"so no new vertex is a root",
										"{u:num | u ∈ D(j) ∧ 0 = 1} = ∅",
										BySets(never))
									neverOld := r.Have(
										"no record of the window is marked 1 either",
										"∀u:num. ¬(u ∈ U ∧ t(u) = 1)",
										ByArith(noTerminal))
									noRoot := r.Have(
										"and no old record is a root",
										"{u:num | u ∈ U ∧ t(u) = 1} = ∅",
										BySets(neverOld))
									r.Show(
										"both sets are empty",
										By(none, noRoot))
								})),
							Case(
								"and observes nothing, old or new",
								Derive(func(r *Argument) {
									r.FixAs[Nat]("j")
									r.Assume()
									r.Show(
										"both sets are empty",
										BySets(noTerminal))
								})),
							Case(
								"each alternative replaces the terminal-free window by a disk",
								Derive(func(r *Argument) {
									j := r.FixAs[Nat]("j")
									index := r.Assume()
									r.Show(
										"a connected port map with the stubs, and a disk",
										By(
											noTerminal,
											stub,
											index,
											alternatives.At(j),
											port_map.PortPatchWindow.At(
												r.TermAs[Set[Nat]]("D(j)"),
												r.TermAs[Fun[Prod[Nat, Nat], Prod[Nat, Nat]]]("π(j)"),
												s,
												r.TermAs[Fun[Nat, Prod[Nat, Nat]]]("d(j)"))))
								})),
							Case(
								"their scaled boundary values sum to the window's",
								By(sums)),
							Case(
								"the volume is paid",
								By(volume)),
							Case(
								"the heats are at most K",
								By(hot)),
							Case(
								"the tables lie within the wide width",
								By(alternatives)),
							Case(
								"and are bounded at the width of their heat",
								By(graded, disk_value.DiskTablesWithinDef)),
							Case(
								"with the states that width allows",
								By(stateCount))))
				})
			arg.Otherwise(
				"some record is a terminal or is warm: the window is kept and cools",
				func(p *Argument, warmed Fact) {
					_, witness := p.ObtainAs[Nat](
						"a record r that is a terminal or is warm",
						"∃r:num. r ∈ U ∧ ¬(t(r) = 0 ∧ θ(r) = 0)",
						By(warmed))
					either := p.Have(
						"r is a terminal, or its heat is positive",
						"r ∈ U ∧ (t(r) ≠ 0 ∨ 0 < θ(r))",
						ByArith(witness))
					counts := p.Have(
						"if r is a terminal, the terminals number at least one",
						"t(r) ≠ 0 ⇒ 0 < card({u:num | u ∈ U ∧ t(u) ≠ 0})",
						Derive(func(q *Argument) {
							terminal := q.Assume()
							inhabited := q.Have(
								"r is among the terminals",
								"{u:num | u ∈ U ∧ t(u) ≠ 0} ≠ ∅",
								BySets(terminal, either))
							q.Show(
								"a finite set with a member has positive size",
								ByArith(
									finite,
									inhabited,
									finite_set.FiniteRestrict.At(U, q.TermAs[Fun[Nat, Bool]]("λu:num. t(u) ≠ 0")),
									cardinality.CardEqZero.At(q.TermAs[Set[Nat]]("{u:num | u ∈ U ∧ t(u) ≠ 0}"))))
						}))
					warm := p.Have(
						"so the window has a terminal or a warm record",
						"0 < card({u:num | u ∈ U ∧ t(u) ≠ 0}) ∨ (∃u:num. u ∈ U ∧ 0 < θ(u))",
						By(counts, either))
					oldBound := p.Have(
						"a heat being at most K, the tables are bounded by 2^((K + 1)·2w)",
						"∀v:num. ∀y:(num → num). v ∈ U ⇒ |f(v, y)| ≤ 2 ^ ((K + 1) * (2 * w))",
						Derive(func(q *Argument) {
							v := q.FixAs[Nat]("v")
							y := q.FixAs[Fun[Nat, Nat]]("y")
							vertex := q.Assume()
							q.Show(
								"the bound 2^((θ(v) + 1)·2w) at θ(v) ≤ K",
								ByArith(
									vertex,
									bounded.At(v, y),
									heats.At(v),
									nat_order.PowTwoMonotone.At(
										q.TermAs[Nat]("(θ(v) + 1) * (2 * w)"), q.TermAs[Nat]("(K + 1) * (2 * w)"))))
						}))
					old := p.Have(
						"and vanish from there on, so they lie within 2^((K + 1)·2w)",
						"disk_tables_within(U, (K + 1) * (2 * w), f)",
						By(
							oldBound,
							vanishing,
							disk_value.DiskTablesWithinDef.At(U, p.TermAs[Nat]("(K + 1) * (2 * w)"), f)))
					fits := p.Have(
						"a width within the wide one",
						"(K + 1) * (2 * w) ≤ «wide»(K) * (2 * w)",
						ByArith())
					cooled := p.Have(
						"the window, cooled, has the bounds of an alternative",
						"(∀u:num. u ∈ U ⇒ θ(u) - 1 ≤ K) ∧ "+
							"disk_tables_within(U, «wide»(K) * (2 * w), f) ∧ "+
							"(∀u:num. "+
							"    u ∈ U ⇒ "+
							"    finite(«states»(f(u))) ∧ "+
							"    card(«states»(f(u))) ≤ 2 ^ (4 * (1000 * (θ(u) - 1 + 1) * (2 * w)))) ∧ "+
							"4 * a * (Σ_{u∈U} «q»(a, K) ^ (θ(u) - 1)) ≤ "+
							"Σ_{u∈U} «q»(a, K) ^ θ(u) + 4 * a * K * card({u:num | u ∈ U ∧ t(u) ≠ 0})",
						By(
							finite,
							small,
							old,
							fits,
							heats,
							states,
							warm,
							At(
								CooledAlternative,
								U,
								τ,
								f,
								θ,
								p.TermAs[Fun[Nat, Set[Fun[Nat, Nat]]]]("λu:num. «states»(f(u))"),
								a,
								K,
								w,
								p.TermAs[Nat]("(K + 1) * (2 * w)"),
								p.TermAs[Nat]("card({u:num | u ∈ U ∧ t(u) ≠ 0})"))))
					cooledParts := p.Conjuncts(
						cooled,
						"a heat lowered by one is still at most K",
						"the tables lie within the wide width",
						"a record has the states the cooled heat allows",
						"and 4a times the cooled volume is paid by the volume and the terminals")
					cooledHeats, cooledWithin, cooledStates, cooledVolume :=
						cooledParts[0], cooledParts[1], cooledParts[2], cooledParts[3]
					graded := p.Have(
						"the tables are bounded at the width of the cooled heat",
						"∀u:num. ∀y:(num → num). u ∈ U ⇒ |f(u, y)| ≤ 2 ^ (1000 * (θ(u) - 1 + 1) * (2 * w))",
						Derive(func(q *Argument) {
							u := q.FixAs[Nat]("u")
							y := q.FixAs[Fun[Nat, Nat]]("y")
							vertex := q.Assume()
							q.Show(
								"(θ(u) + 1)·2w is at most 1000·(θ(u) − 1 + 1)·2w",
								ByArith(
									vertex,
									bounded.At(u, y),
									nat_order.PowTwoMonotone.At(
										q.TermAs[Nat]("(θ(u) + 1) * (2 * w)"),
										q.TermAs[Nat]("1000 * (θ(u) - 1 + 1) * (2 * w)"))))
						}))
					paid := p.Have(
						"the cooled volume is paid, the stubs and the damage aside",
						"4 * a * (Σ_{u∈U} «q»(a, K) ^ (θ(u) - 1)) ≤ "+
							"Σ_{u∈U} «q»(a, K) ^ θ(u) + "+
							"4 * a * K * card({u:num | u ∈ U ∧ t(u) ≠ 0}) + "+
							"36 * a * s + "+
							"«damage»(a, K) * "+
							"(disk_low_shift(«low»(a, K, M) * (2 * w), &0) + disk_high_shift(«high»(a, K, M) * (2 * w), &0))",
						ByArith(cooledVolume))
					single := p.Have(
						"a sum below 1 is its one term",
						"∀h:(num → real). Σ_{j<1} h(j) = h(0)",
						Derive(func(q *Argument) {
							h := q.FixAs[Fun[Nat, Real]]("h")
							below := q.Have(
								"a sum below suc(k) is the sum below k and the term at k",
								"Σ_{i<0} h(i) = &0 ∧ ∀k:num. Σ_{i<suc(k)} h(i) = Σ_{i<k} h(i) + h(k)",
								By(real_sum.BelowClauses.At(h)))
							peel := q.Have(
								"peel the term at 0 off",
								"Σ_{i<1} h(i) = Σ_{i<0} h(i) + h(0)",
								By(below))
							q.Show(
								"down to the empty sum",
								ByArith(below, peel))
						}))
					expansion := p.Have(
						"the window's value is the sum of its one alternative's, scaled by 2^0",
						"∀y:(num → num). "+
							"    real_of_int(disk_boundary_value(U, τ, s, b, «wide»(K) * (2 * w), f, y)) = "+
							"    Σ_{j<1} real_zpow(&2, int_of_num(0)) * "+
							"    real_of_int(disk_boundary_value(U, τ, s, b, «wide»(K) * (2 * w), f, y))",
						Derive(func(q *Argument) {
							q.FixAs[Fun[Nat, Nat]]("y")
							q.Show(
								"one term, and 2^0 is 1",
								ByArith(
									single.At(
										q.TermAs[Fun[Nat, Real]](
											"λj:num. "+
												"    real_zpow(&2, int_of_num(0)) * "+
												"    real_of_int(disk_boundary_value(U, τ, s, b, «wide»(K) * (2 * w), f, y))")),
									real_zpow.ZpowZero.At(q.TermAs[Real]("&2"))))
						}))
					p.Take(p.TermAs[DiskAlternatives[B]](
						"disk_alternatives_pack(1, " +
							"    λj:num. U, " +
							"    λj:num. τ, " +
							"    λj:num. b, " +
							"    λj:num. &0, " +
							"    λj:num. t, " +
							"    λj:num. β, " +
							"    λj:num. λu:num. θ(u) - 1, " +
							"    λj:num. f, " +
							"    λj:num. λu:num. λp:num. εk:prod(B, B). k = k)"))
					p.Show(
						"the window itself is its one alternative, at exponent 0 and every heat lowered by one",
						Unfold(DiskAlternativesOfDef),
						SplitConjAll(
							Case(
								"one alternative",
								ByArith()),
							Case(
								"the old window, nonempty and connected",
								By(nonempty, window, connected)),
							Case(
								"at exponent 0",
								ByArith()),
							Case(
								"of its own size",
								ByArith()),
							Case(
								"its value the window's",
								By(expansion)),
							Case(
								"its volume paid",
								By(paid)),
							Case(
								"its heats at most K",
								By(cooledHeats)),
							Case(
								"its tables within the wide width",
								By(cooledWithin)),
							Case(
								"bounded at the width of the cooled heat",
								By(graded)),
							Case(
								"with the states that width allows",
								By(cooledStates))))
				})
		}),
})}
