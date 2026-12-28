package quantile_separator

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/certified_separator/certified_separator"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/certified_separator/port_tree_label"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/port_map"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_div_mod"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/registry"
)

// QuantileRounds — n quantile rounds certify n merge rounds: exactly one labeling
// passes port_rounds_test, and the keys its last records give form connected
// clusters keyed by member names, with loads at most 1025^n(1 + 4Q) and the
// sparsity inequality of CertifiedRounds. By induction on the number m of rounds,
// the key after m rounds read as «old» (the name at m = 0): no rounds pass only the
// zero labeling, whose keys are the names (NameClusters). A labeling of m + 1
// rounds is its residues, which pass m rounds, and its records m, which pass one
// round at the residues' keys (PortRoundsChecksSplit); RoundRecordComplete gives
// such records, RoundRecordSound makes them unique and reads the merge map off
// field 8, and SeparatorProgress and MergedKeysAreNames carry the invariants one
// round on, as in CertifiedRounds. At n ≥ 1 the key «old» is port_rounds_key.
var QuantileRounds = quantileRoundsThm{family.Add(registry.ProofEntry{
	Name: "QuantileRounds",
	Key:  "prop_71a00db715f4d8c1",
	Reading: "n rounds of quantile records, w bits a field, certify n merge rounds once 4(M " +
		"+ 2)·1025^n(1 + 4Q) ≤ 2^w: one labeling passes, and its keys are the merged clusters.",
	Build: family.Theorem(Statement{
		Binders: "∀Q w n M:num. ∀V:set(num). ∀σ:(prod(num, num) → prod(num, num)). ∀p:(num → num).",
		Hypotheses: []string{
			"0 < n",
			"4 * (M + 2) * «cap» ≤ 2 ^ w",
			"port_map_on(V, σ)",
			"port_names(V, M, p)",
		},
		Conclusion: "(∃!z:(num → num). " +
			"    port_checks(V, σ, p, 2 ^ (7177 * w * n), port_rounds_test(Q, w, n), z)) ∧ " +
			"(∀z:(num → num). " +
			"    port_checks(V, σ, p, 2 ^ (7177 * w * n), port_rounds_test(Q, w, n), z) ⇒ " +
			"    port_rounds_invariant(V, σ, p, Q, n, «cap», λu:num. port_rounds_key(w, n, z(u))))",
		Abbrev: Abbrev{
			{Name: "cap", Text: "1025 ^ n * (1 + 4 * Q)"},
			{Name: "rounds", Text: "λm:num. " +
				"    (∃!z:(num → num). port_checks(V, σ, p, 2 ^ (7177 * w * m), port_rounds_test(Q, w, m), z)) ∧ " +
				"    (∀z:(num → num). " +
				"        port_checks(V, σ, p, 2 ^ (7177 * w * m), port_rounds_test(Q, w, m), z) ⇒ " +
				"        port_rounds_invariant(V, " +
				"            σ, " +
				"            p, " +
				"            Q, " +
				"            m, " +
				"            1025 ^ m * (1 + 4 * Q), " +
				"            λu:num. «old»(p(u), z(u), m)))"},
		},
	}, func(
		a *Argument,
		Q, w, n, M *Expr[Nat],
		V *Expr[Set[Nat]],
		σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
		p *Arrow[Nat, Nat],
		positive, room, portMap, named Fact,
	) {
		names := a.Conjuncts(
			a.Unfolded(named, port_tree_label.PortNamesDef),
			"the names are distinct",
			"the names lie below M")
		rounds := a.Have(
			"with room in w bits, m rounds certify m merge "+
				"rounds, keyed by the merged keys of the last records",
			"∀m:num. 4 * (M + 2) * (1025 ^ m * (1 + 4 * Q)) ≤ 2 ^ w ⇒ «rounds»(m)",
			Derive(func(b *Argument) {
				m := b.FixAs[Nat]("m")
				b.Induct(m)
				b.Base(
					"no rounds: only the zero labeling passes, and the keys are the names",
					func(c *Argument) {
						c.Assume()
						single := c.Have(
							"with no records the alphabet is 1",
							"2 ^ (7177 * w * 0) = 1",
							ByArith())
						only := c.Have(
							"with no rounds, a labeling passes exactly when it is 0",
							"∀y:num → num. "+
								"    port_checks(V, σ, p, 2 ^ (7177 * w * 0), port_rounds_test(Q, w, 0), y) ⇔ y = (λu:num. 0)",
							Derive(func(d *Argument) {
								d.FixAs[Fun[Nat, Nat]]("y")
								d.Do(
									Unfold(port_tree_label.PortChecksDef),
									Simp(
										Fwd(certified_separator.LabelAlphabet),
										Fwd(PortRoundsTestDef),
										Fwd(nat_order.LessThanZeroClause)),
									single.Rw())
								d.Iff()
								d.Forward(
									"letters below 1 on V and 0 off V are 0, no round being checked",
									func(e *Argument, letters Fact) {
										u := e.FixAs[Nat]("u")
										e.Show(
											"0 on V and off V",
											ByArith(letters.At(u)))
									})
								d.Backward(
									"0 vanishes off V, and no round is checked",
									func(e *Argument, zero Fact) {
										e.Show(
											"0 lies below 1 on V",
											ByArith(zero))
									})
							}))
						keys := c.Have(
							"with no rounds the key of a vertex is its name",
							"∀z:num → num. (λu:num. «old»(p(u), z(u), 0)) = p",
							c.ForEach(func(z *Expr[Fun[Nat, Nat]]) Action { return Basic() }))
						alone := c.Conjuncts(
							GroupPremises(portMap, names[0], certified_separator.NameClusters.At(V, σ, p, Q)),
							"the vertices are their own clusters, connected",
							"each of them has load at most 1 + 4Q")
						c.Show(
							"the zero labeling passes alone, and its clusters are the single vertices",
							SplitConj(
								Case(
									"the zero labeling is the one passing labeling",
									Derive(func(d *Argument) {
										zero := d.TermAs[Fun[Nat, Nat]]("λu:num. 0")
										d.Take(zero)
										d.Show(
											"it passes, and whatever passes is it",
											SplitConj(
												Case(
													"0 passes",
													By(only.At(zero))),
												Case(
													"whatever passes is 0",
													Derive(func(e *Argument) {
														y := e.FixAs[Fun[Nat, Nat]]("y")
														passes := e.Assume()
														e.Show(
															"by the characterization",
															By(passes, only.At(y)))
													}))))
									})),
								Case(
									"a passing labeling keys every vertex by its name",
									Derive(func(d *Argument) {
										z := d.FixAs[Fun[Nat, Nat]]("z")
										d.Assume()
										d.Do(keys.At(z).Rw(), Unfold(certified_separator.PortRoundsInvariantDef))
										d.Show(
											"single vertices: connected, named, light, and at most four crossings a vertex",
											SplitConjAll(
												Case(
													"each vertex is a connected cluster",
													By(alone[0])),
												Case(
													"each vertex names its own cluster",
													Derive(func(e *Argument) {
														u := e.FixAs[Nat]("u")
														home := e.Assume()
														e.Take(u)
														e.Show(
															"u itself",
															By(home))
													})),
												Case(
													"each load is at most 1025⁰(1 + 4Q)",
													ByArith(alone[1])),
												Case(
													"Q·cross ≤ 4Q·#V",
													ByArith(portMap, certified_separator.PortCrossBound.At(V, σ, p)))))
									}))))
					})
				b.Step(
					"one more round: records m pass a round at the keys of the residues",
					func(c *Argument, ih Fact) {
						grown := c.Simplified(c.Assume(), Fwd(nat_arith.NatPow))
						c.Do(Simp(Fwd(nat_arith.Add1)))
						roomBefore := c.Have(
							"there is room for m rounds",
							"4 * (M + 2) * (1025 ^ m * (1 + 4 * Q)) ≤ 2 ^ w",
							ByArith(grown))
						before := c.Conjuncts(
							c.Have(
								"so m rounds certify m merge rounds",
								"«rounds»(m)",
								Basic()),
							"exactly one labeling passes m rounds",
							"the keys of a labeling passing m rounds form a certified clustering")
						capm := c.TermAs[Nat]("1025 ^ m * (1 + 4 * Q)")
						powers := c.Conjuncts(
							c.Have(
								"one round more is one factor more",
								"1025 ^ (m + 1) = 1025 * 1025 ^ m ∧ "+
									"4096 ^ (m + 1) = 4096 * 4096 ^ m ∧ "+
									"4095 ^ (m + 1) = 4095 * 4095 ^ m",
								Simp(Fwd(nat_arith.PowAdd), Fwd(nat_arith.PowOne)),
								ByArith()),
							"the cap grows by a factor 1025",
							"the weight of the crossings by 4096",
							"and the weight of the bound by 4095")
						residue := c.TermAs[Nat]("2 ^ (7177 * w * m)")
						record := c.TermAs[Nat]("2 ^ (7177 * w)")
						nonzero := c.Have(
							"2^(7177wm) ≠ 0",
							"2 ^ (7177 * w * m) ≠ 0",
							By(nat_arith.PowTwoNonzero.At(c.TermAs[Nat]("7177 * w * m"))))
						exponent := c.Have(
							"7177w(m + 1) = 7177wm + 7177w",
							"7177 * w * (m + 1) = 7177 * w * m + 7177 * w",
							ByArith())
						wider := c.Have(
							"2^(7177w(m + 1)) = 2^(7177wm)·2^(7177w)",
							"2 ^ (7177 * w * (m + 1)) = 2 ^ (7177 * w * m) * 2 ^ (7177 * w)",
							Simp(Rev(nat_arith.PowAdd)),
							By(exponent))
						recordBelow := c.Have(
							"a record lies below 2^(7177w)",
							"∀x:num. «record»(x, m) < 2 ^ (7177 * w)",
							Derive(func(d *Argument) {
								x := d.FixAs[Nat]("x")
								d.Show(
									"a digit lies below its base",
									By(
										nat_arith.PowTwoNonzero.At(d.TermAs[Nat]("7177 * w")),
										nat_div_mod.DigitLess.At(record, x, d.TermAs[Nat]("m"))))
							}))
						unpack := c.Have(
							"a label of m + 1 records is its residue plus 2^(7177wm) times record m",
							Statement{
								Binders:    "∀x:num.",
								Hypotheses: []string{"x < 2 ^ (7177 * w * (m + 1))"},
								Conclusion: "x = rem(x, 2 ^ (7177 * w * m)) + 2 ^ (7177 * w * m) * «record»(x, m)",
							},
							Derive(func(d *Argument) {
								x := d.FixAs[Nat]("x")
								below := d.Assume()
								quotient := d.TermAs[Nat]("div(x, 2 ^ (7177 * w * m))")
								short := d.Have(
									"its quotient by 2^(7177wm) lies below 2^(7177w)",
									"div(x, 2 ^ (7177 * w * m)) < 2 ^ (7177 * w)",
									ByArith(below, wider, nonzero, nat_div_mod.LessEqRightDivEq.At(residue, x, record)))
								d.Show(
									"a number is its quotient times the divisor plus its residue",
									ByArith(
										short,
										nonzero,
										nat_div_mod.DigitPowBase.At(d.TermAs[Nat]("2"), d.TermAs[Nat]("7177 * w"), x, d.TermAs[Nat]("m")),
										nat_div_mod.ModLessThan.At(quotient, record),
										nat_div_mod.Division.At(x, residue)))
							}))
						pack := c.Have(
							"a residue below 2^(7177wm) and a record below 2^(7177w) make such a label",
							Statement{
								Binders:    "∀y r:num.",
								Hypotheses: []string{"y < 2 ^ (7177 * w * m)", "r < 2 ^ (7177 * w)"},
								Conclusion: "y + 2 ^ (7177 * w * m) * r < 2 ^ (7177 * w * (m + 1)) ∧ " +
									"rem(y + 2 ^ (7177 * w * m) * r, 2 ^ (7177 * w * m)) = y ∧ " +
									"«record»(y + 2 ^ (7177 * w * m) * r, m) = r",
							},
							Derive(func(d *Argument) {
								y := d.FixAs[Nat]("y")
								r := d.FixAs[Nat]("r")
								bounds := d.Conjuncts(
									d.Assume(),
									"y lies below 2^(7177wm)",
									"r lies below 2^(7177w)")
								label := d.TermAs[Nat]("y + 2 ^ (7177 * w * m) * r")
								divides := d.Have(
									"the label divides by 2^(7177wm) to r with residue y",
									"div(y + 2 ^ (7177 * w * m) * r, 2 ^ (7177 * w * m)) = r ∧ "+
										"rem(y + 2 ^ (7177 * w * m) * r, 2 ^ (7177 * w * m)) = y",
									ByArith(bounds[0], nat_div_mod.DivModUniq.At(label, residue, r, y)))
								d.Show(
									"it fits m + 1 records, and its record m is r",
									ByArith(
										bounds[0],
										bounds[1],
										wider,
										divides,
										nat_div_mod.DigitPowBase.At(
											d.TermAs[Nat]("2"), d.TermAs[Nat]("7177 * w"), label, d.TermAs[Nat]("m")),
										nat_order.LessEqMulMono.At(residue, d.TermAs[Nat]("r + 1"), record),
										nat_div_mod.ModLessThan.At(r, record)))
							}))
						c.Show(
							"one labeling passes m + 1 rounds, and its keys are the merged keys of the round before",
							SplitConj(
								Case(
									"exactly one labeling passes m + 1 rounds",
									Derive(func(d *Argument) {
										y, only := d.UnpackAs[Fun[Nat, Nat]](before[0], "y")
										passes := d.Have(
											"y passes m rounds",
											"port_checks(V, σ, p, 2 ^ (7177 * w * m), port_rounds_test(Q, w, m), y)",
											By(only.At(y)))
										letters := d.Have(
											"its letters lie below 2^(7177wm) on V and vanish off V",
											"(∀u:num. u ∈ V ⇒ y(u) < 2 ^ (7177 * w * m)) ∧ (∀u:num. u ∉ V ⇒ y(u) = 0)",
											By(
												d.Unfolded(passes, port_tree_label.PortChecksDef),
												certified_separator.LabelAlphabet.At(V, residue, y)))
										prior := d.Conjuncts(
											d.Unfolded(GroupPremises(passes, before[1].At(y)), certified_separator.PortRoundsInvariantDef),
											"the clusters of its keys are connected",
											"its keys name vertices of their clusters",
											"its clusters have load at most 1025^m(1 + 4Q)",
											"the crossing bound of round m")
										keysY := d.TermAs[Fun[Nat, Nat]]("λu:num. «old»(p(u), y(u), m)")
										some := d.Have(
											"1025^m(1 + 4Q) ≥ 1",
											"1 ≤ 1025 ^ m * (1 + 4 * Q)",
											ByArith())
										fits := d.Have(
											"the loads fit in w bits",
											Statement{
												Binders:    "∀i:num.",
												Hypotheses: []string{"i ∈ image(λu:num. «old»(p(u), y(u), m), V)"},
												Conclusion: "port_load(V, σ, λu:num. «old»(p(u), y(u), m), Q, i) < 2 ^ w",
											},
											Derive(func(e *Argument) {
												i := e.FixAs[Nat]("i")
												key := e.Assume()
												e.Show(
													"a load is at most 1025^m(1 + 4Q), and 4(M + 2) times that fits",
													ByArith(GroupPremises(key, prior[2].At(i)), roomBefore, some))
											}))
										wide := d.Have(
											"4M + 4 ≤ 2^w",
											"4 * M + 4 ≤ 2 ^ w",
											ByArith(roomBefore, nat_order.LessEqSelfMul.At(d.TermAs[Nat]("4 * (M + 2)"), capm), some))
										_, recorded := d.UnpackAs[Fun[Nat, Nat]](
											GroupPremises(
												portMap,
												named,
												prior[0],
												prior[1],
												fits,
												wide,
												RoundRecordComplete.At(V, σ, p, keysY, Q, w, M)),
											"r")
										z, zDef := d.LetAs[Fun[Nat, Nat]]("z", "λu:num. COND(u ∈ V, y(u) + 2 ^ (7177 * w * m) * r(u), 0)")
										onV := d.Have(
											"on V the label is y + 2^(7177wm)·r",
											"∀u:num. u ∈ V ⇒ z(u) = y(u) + 2 ^ (7177 * w * m) * r(u)",
											By(zDef))
										offV := d.Have(
											"off V it is 0",
											"∀u:num. u ∉ V ⇒ z(u) = 0",
											By(zDef))
										fields := d.Have(
											"on V the label fits m + 1 records, its residue is y and its record m is r",
											Statement{
												Binders:    "∀u:num.",
												Hypotheses: []string{"u ∈ V"},
												Conclusion: "z(u) < 2 ^ (7177 * w * (m + 1)) ∧ " +
													"rem(z(u), 2 ^ (7177 * w * m)) = y(u) ∧ " +
													"«record»(z(u), m) = r(u)",
											},
											Derive(func(e *Argument) {
												u := e.FixAs[Nat]("u")
												vertex := e.Assume()
												low := e.Have(
													"y(u) < 2^(7177wm)",
													"y(u) < 2 ^ (7177 * w * m)",
													By(vertex, letters))
												high := e.Have(
													"r(u) < 2^(7177w)",
													"r(u) < 2 ^ (7177 * w)",
													By(vertex, recorded.At(u)))
												e.Do(GroupPremises(vertex, onV.At(u)).Rw())
												e.Show(
													"pack y(u) and r(u)",
													By(GroupPremises(low, high, pack.At(e.TermAs[Nat]("y(u)"), e.TermAs[Nat]("r(u)")))))
											}))
										residuesY := d.Have(
											"the residues of the label are y",
											"∀u:num. rem(z(u), 2 ^ (7177 * w * m)) = y(u)",
											Derive(func(e *Argument) {
												u := e.FixAs[Nat]("u")
												e.Cases(e.TermAs[Bool]("u ∈ V"))
												e.When(
													"on V by the packing",
													func(g *Argument, vertex Fact) {
														g.Show(
															"the residue is y(u)",
															By(vertex, fields.At(u)))
													})
												e.Otherwise(
													"off V both vanish",
													func(g *Argument, off Fact) {
														g.Show(
															"the residue of 0 is 0",
															By(off, offV.At(u), letters, nat_div_mod.ZeroMod))
													})
											}))
										farRecords := d.Have(
											"behind the ports of a vertex, records m of the label are r",
											Statement{
												Binders:    "∀u:num.",
												Hypotheses: []string{"u ∈ V"},
												Conclusion: "(λi:num. COND(i < 4, «record»(z(«far»(u, i)), m), 0)) = " +
													"(λi:num. COND(i < 4, r(«far»(u, i)), 0))",
											},
											Derive(func(e *Argument) {
												u := e.FixAs[Nat]("u")
												vertex := e.Assume()
												e.Do(Funext())
												i := e.FixAs[Nat]("i")
												e.Cases(e.TermAs[Bool]("i < 4"))
												e.When(
													"behind a port sits a vertex",
													func(g *Argument, port Fact) {
														far := g.TermAs[Nat]("«far»(u, i)")
														farIn := g.Have(
															"the far end is a vertex",
															"«far»(u, i) ∈ V",
															By(portMap, vertex, port, port_map.PortMapDart.At(V, σ, u, i)))
														g.Show(
															"its record m is r there",
															By(port, farIn, fields.At(far)))
													})
												e.Otherwise(
													"the padding is 0 on both sides",
													func(g *Argument, beyond Fact) {
														g.Show(
															"0 = 0",
															By(beyond))
													})
											}))
										recordsPass := d.Have(
											"its records m pass a round at the keys of y",
											"∀u:num. u ∈ V ⇒ «round check»(λv:num. «old»(p(v), y(v), m), λv:num. «record»(z(v), m), u)",
											Derive(func(e *Argument) {
												u := e.FixAs[Nat]("u")
												vertex := e.Assume()
												here := e.Conjuncts(
													GroupPremises(vertex, fields.At(u)),
													"z(u) fits m + 1 records",
													"its residue is y(u)",
													"its record m is r(u)")
												e.Do(GroupPremises(vertex, farRecords.At(u)).Rw(), here[2].Rw())
												e.Show(
													"the records r pass",
													By(vertex, recorded.At(u)))
											}))
										passing := d.Have(
											"the label passes m + 1 rounds",
											"port_checks(V, σ, p, 2 ^ (7177 * w * (m + 1)), port_rounds_test(Q, w, m + 1), z)",
											Simp(Fwd(PortRoundsChecksSplit), Fwd(residuesY)),
											By(fields, offV, passes, recordsPass))
										unique := d.Have(
											"two labelings passing m + 1 rounds are equal",
											Statement{
												Binders: "∀z₁ z₂:num → num.",
												Hypotheses: []string{
													"port_checks(V, σ, p, 2 ^ (7177 * w * (m + 1)), port_rounds_test(Q, w, m + 1), z₁)",
													"port_checks(V, σ, p, 2 ^ (7177 * w * (m + 1)), port_rounds_test(Q, w, m + 1), z₂)",
												},
												Conclusion: "z₁ = z₂",
											},
											Derive(func(e *Argument) {
												z1 := e.FixAs[Fun[Nat, Nat]]("z₁")
												z2 := e.FixAs[Fun[Nat, Nat]]("z₂")
												both := e.Conjuncts(
													e.Assume(),
													"z₁ passes m + 1 rounds",
													"z₂ passes m + 1 rounds")
												split1 := PortRoundsChecksSplit.At(V, σ, p, z1, Q, w, m)
												split2 := PortRoundsChecksSplit.At(V, σ, p, z2, Q, w, m)
												low1 := e.Have(
													"the residues of z₁ pass m rounds",
													"port_checks(V, "+
														"    σ, "+
														"    p, "+
														"    2 ^ (7177 * w * m), "+
														"    port_rounds_test(Q, w, m), "+
														"    λu:num. rem(z₁(u), 2 ^ (7177 * w * m)))",
													By(both[0], split1))
												low2 := e.Have(
													"so do those of z₂",
													"port_checks(V, "+
														"    σ, "+
														"    p, "+
														"    2 ^ (7177 * w * m), "+
														"    port_rounds_test(Q, w, m), "+
														"    λu:num. rem(z₂(u), 2 ^ (7177 * w * m)))",
													By(both[1], split2))
												same1 := e.Have(
													"the residues of z₁ are y, the one labeling that passes m rounds",
													"∀u:num. rem(z₁(u), 2 ^ (7177 * w * m)) = y(u)",
													By(low1, only.At(e.TermAs[Fun[Nat, Nat]]("λu:num. rem(z₁(u), 2 ^ (7177 * w * m))"))))
												same2 := e.Have(
													"and so are those of z₂",
													"∀u:num. rem(z₂(u), 2 ^ (7177 * w * m)) = y(u)",
													By(low2, only.At(e.TermAs[Fun[Nat, Nat]]("λu:num. rem(z₂(u), 2 ^ (7177 * w * m))"))))
												round1 := e.Simplified(
													e.Have(
														"records m of z₁ pass a round at the keys of its residues",
														Statement{
															Binders:    "∀u:num.",
															Hypotheses: []string{"u ∈ V"},
															Conclusion: "«round check»(λv:num. «old»(p(v), rem(z₁(v), 2 ^ (7177 * w * m)), m), " +
																"    λv:num. «record»(z₁(v), m), " +
																"    u)",
														},
														By(both[0], split1)),
													Fwd(same1))
												round2 := e.Simplified(
													e.Have(
														"so do those of z₂",
														Statement{
															Binders:    "∀u:num.",
															Hypotheses: []string{"u ∈ V"},
															Conclusion: "«round check»(λv:num. «old»(p(v), rem(z₂(v), 2 ^ (7177 * w * m)), m), " +
																"    λv:num. «record»(z₂(v), m), " +
																"    u)",
														},
														By(both[1], split2)),
													Fwd(same2))
												records1 := e.TermAs[Fun[Nat, Nat]]("λv:num. «record»(z₁(v), m)")
												records2 := e.TermAs[Fun[Nat, Nat]]("λv:num. «record»(z₂(v), m)")
												sound := e.Conjuncts(
													GroupPremises(
														portMap,
														names[0],
														prior[0],
														round1,
														RoundRecordSound.At(V, σ, p, keysY, records1, Q, w)),
													"records m of z₁ read a merge map",
													"and two labelings that pass with records below 2^(7177w) are equal")
												agree := e.Have(
													"records m of z₁ and z₂ agree on V",
													"∀u:num. u ∈ V ⇒ «record»(z₂(u), m) = «record»(z₁(u), m)",
													By(round1, round2, recordBelow, sound[1].At(records2, records1)))
												fit1 := e.Have(
													"z₁ fits m + 1 records on V and vanishes off V",
													"(∀u:num. u ∈ V ⇒ z₁(u) < 2 ^ (7177 * w * (m + 1))) ∧ (∀u:num. u ∉ V ⇒ z₁(u) = 0)",
													By(both[0], split1))
												fit2 := e.Have(
													"and so does z₂",
													"(∀u:num. u ∈ V ⇒ z₂(u) < 2 ^ (7177 * w * (m + 1))) ∧ (∀u:num. u ∉ V ⇒ z₂(u) = 0)",
													By(both[1], split2))
												e.Do(Funext())
												u := e.FixAs[Nat]("u")
												e.Cases(e.TermAs[Bool]("u ∈ V"))
												e.When(
													"on V both are y(u) plus 2^(7177wm) times the same record",
													func(g *Argument, vertex Fact) {
														whole1 := g.Have(
															"z₁(u) is its residue and record m",
															"z₁(u) = rem(z₁(u), 2 ^ (7177 * w * m)) + 2 ^ (7177 * w * m) * «record»(z₁(u), m)",
															By(vertex, fit1, unpack.At(g.TermAs[Nat]("z₁(u)"))))
														whole2 := g.Have(
															"so is z₂(u)",
															"z₂(u) = rem(z₂(u), 2 ^ (7177 * w * m)) + 2 ^ (7177 * w * m) * «record»(z₂(u), m)",
															By(vertex, fit2, unpack.At(g.TermAs[Nat]("z₂(u)"))))
														g.Show(
															"the residues are y(u), and the records agree",
															By(whole1, whole2, same1.At(u), same2.At(u), GroupPremises(vertex, agree.At(u))))
													})
												e.Otherwise(
													"off V both are 0",
													func(g *Argument, off Fact) {
														g.Show(
															"0 = 0",
															By(off, fit1, fit2))
													})
											}))
										d.Take(z)
										d.Show(
											"the label passes, and any labeling that passes is it",
											SplitConj(
												Case(
													"the label passes",
													By(passing)),
												Case(
													"any labeling that passes is the label",
													Derive(func(e *Argument) {
														other := e.FixAs[Fun[Nat, Nat]]("x")
														passes := e.Assume()
														e.Show(
															"two passing labelings are equal",
															By(GroupPremises(passes, passing, unique.At(other, z))))
													}))))
									})),
								Case(
									"the keys of a passing labeling are the merged keys of its residues' keys",
									Derive(func(d *Argument) {
										z := d.FixAs[Fun[Nat, Nat]]("z")
										pass := d.Assume()
										back := d.Have(
											"m + 1 − 1 = m",
											"m + 1 - 1 = m",
											ByArith())
										later := d.Have(
											"m + 1 ≠ 0",
											"m + 1 ≠ 0",
											ByArith())
										fieldEight := d.Have(
											"after m + 1 rounds the key is field 8 of record m",
											"∀u:num. «old»(p(u), z(u), m + 1) = «entry»(«record»(z(u), m), 8)",
											Derive(func(e *Argument) {
												e.FixAs[Nat]("u")
												e.Show(
													"record m + 1 − 1 is record m",
													Simp(Fwd(back), Fwd(later)),
													Refl())
											}))
										d.Do(Simp(Fwd(fieldEight), Fwd(powers[0])))
										split := PortRoundsChecksSplit.At(V, σ, p, z, Q, w, m)
										low := d.Have(
											"the residues of z pass m rounds",
											"port_checks(V, "+
												"    σ, "+
												"    p, "+
												"    2 ^ (7177 * w * m), "+
												"    port_rounds_test(Q, w, m), "+
												"    λu:num. rem(z(u), 2 ^ (7177 * w * m)))",
											By(pass, split))
										recordsPass := d.Have(
											"its records m pass a round at the keys of its residues",
											Statement{
												Binders:    "∀u:num.",
												Hypotheses: []string{"u ∈ V"},
												Conclusion: "«round check»(λv:num. «old»(p(v), rem(z(v), 2 ^ (7177 * w * m)), m), " +
													"    λv:num. «record»(z(v), m), " +
													"    u)",
											},
											By(pass, split))
										prior := d.Conjuncts(
											d.Unfolded(
												GroupPremises(
													low,
													before[1].At(d.TermAs[Fun[Nat, Nat]]("λu:num. rem(z(u), 2 ^ (7177 * w * m))"))),
												certified_separator.PortRoundsInvariantDef),
											"the residues' clusters are connected",
											"every residue key names a vertex of its cluster",
											"every residue cluster has load at most 1025^m(1 + 4Q)",
											"the residue crossings obey the bound of round m")
										q := d.TermAs[Fun[Nat, Nat]]("λu:num. «old»(p(u), rem(z(u), 2 ^ (7177 * w * m)), m)")
										y := d.TermAs[Fun[Nat, Nat]]("λu:num. «record»(z(u), m)")
										read := d.Conjuncts(
											GroupPremises(
												portMap,
												names[0],
												prior[0],
												recordsPass,
												RoundRecordSound.At(V, σ, p, q, y, Q, w)),
											"records m read a merge map",
											"and two passing labelings are equal")
										f, merging := d.UnpackAs[Fun[Nat, Nat]](read[0], "f")
										merge := d.Conjuncts(
											merging,
											"f is a merge map of the residues' clusters",
											"on V field 8 of record m is the merged key and field 7 the load")
										keyed := d.Have(
											"on V field 8 of record m, the key after m + 1 rounds, is the merged key",
											"∀u:num. u ∈ V ⇒ «entry»(«record»(z(u), m), 8) = f(«old»(p(u), rem(z(u), 2 ^ (7177 * w * m)), m))",
											By(merge[1]))
										merged := d.Conjuncts(
											GroupPremises(
												portMap,
												prior[0],
												merge[0],
												prior[2],
												certified_separator.SeparatorProgress.At(V, σ, q, Q, f, capm)),
											"the merged clusters are connected",
											"every merged cluster has load at most 1025·1025^m(1 + 4Q)",
											"at every k the map is sparse at, the crossings shrink towards #V + 1025^m(1 + 4Q)·k")
										same := d.Conjuncts(
											GroupPremises(
												portMap,
												keyed,
												certified_separator.PortLabelsOnVertices.At(
													V,
													σ,
													d.TermAs[Fun[Nat, Nat]]("λu:num. «entry»(«record»(z(u), m), 8)"),
													d.TermAs[Fun[Nat, Nat]]("λu:num. f(«old»(p(u), rem(z(u), 2 ^ (7177 * w * m)), m))"))),
											"the new keys take the merged keys' values",
											"the new clusters are the merged clusters",
											"so are the crossing darts",
											"and the loads")
										connected := d.Have(
											"the new clusters are connected",
											"port_clusters(V, σ, λu:num. «entry»(«record»(z(u), m), 8))",
											By(same[1], merged[0]))
										keyNames := d.Have(
											"every new key names a vertex of its cluster",
											Statement{
												Binders:    "∀u:num.",
												Hypotheses: []string{"u ∈ V"},
												Conclusion: "∃v:num. " +
													"    v ∈ V ∧ " +
													"    p(v) = «entry»(«record»(z(u), m), 8) ∧ " +
													"    «entry»(«record»(z(v), m), 8) = «entry»(«record»(z(u), m), 8)",
											},
											Derive(func(e *Argument) {
												u := e.FixAs[Nat]("u")
												vertex := e.Assume()
												v, at := e.UnpackAs[Nat](
													GroupPremises(
														merge[0], prior[1], vertex, certified_separator.MergedKeysAreNames.At(V, σ, p, q, f, Q, u)),
													"v")
												e.Take(v)
												e.Show(
													"on V the new key is the merged key",
													By(at, keyed.At(u), keyed.At(v), vertex))
											}))
										light := d.Have(
											"every new cluster has load at most 1025·1025^m(1 + 4Q)",
											Statement{
												Binders:    "∀i:num.",
												Hypotheses: []string{"i ∈ image(λu:num. «entry»(«record»(z(u), m), 8), V)"},
												Conclusion: "port_load(V, σ, λu:num. «entry»(«record»(z(u), m), 8), Q, i) ≤ " +
													"1025 * 1025 ^ m * (1 + 4 * Q)",
											},
											Derive(func(e *Argument) {
												e.Do(same[0].Rw())
												i := e.FixAs[Nat]("i")
												key := e.Assume()
												e.Do(same[3].At(Q, i).Rw())
												e.Show(
													"the merged load is at most 1025·1025^m(1 + 4Q)",
													ByArith(GroupPremises(key, merged[1].At(i))))
											}))
										d.Show(
											"connected, keyed by names, light, and fewer crossings",
											Unfold(certified_separator.PortRoundsInvariantDef),
											Simp(Fwd(powers[1]), Fwd(powers[2])),
											SplitConj(
												Case(
													"the new clusters are connected, keyed by names and light",
													By(connected, keyNames, light)),
												Case(
													"the crossing bound moves one round on",
													Derive(func(e *Argument) {
														k := e.FixAs[Nat]("k")
														sparse := e.Assume()
														scaled := e.Have(
															"the shrinking scaled by 4096^m",
															"4096 ^ m * "+
																"(Q * port_cross(V, σ, λu:num. «old»(p(u), rem(z(u), 2 ^ (7177 * w * m)), m)) + "+
																"    4096 * Q * port_cross(V, σ, λu:num. f(«old»(p(u), rem(z(u), 2 ^ (7177 * w * m)), m)))) ≤ "+
																"4096 ^ m * "+
																"(4096 * (Q * port_cross(V, σ, λu:num. «old»(p(u), rem(z(u), 2 ^ (7177 * w * m)), m))) + "+
																"    card(V) + "+
																"    1025 ^ m * (1 + 4 * Q) * k)",
															ByArith(GroupPremises(sparse, merged[2].At(k))))
														growth := e.TermAs[Nat]("1024 * (1025 ^ m * (1 + 4 * Q) * k)")
														bases := e.Have(
															"4095^m ≤ 4096^m",
															"4095 ^ m * (1024 * (1025 ^ m * (1 + 4 * Q) * k)) ≤ "+
																"4096 ^ m * (1024 * (1025 ^ m * (1 + 4 * Q) * k))",
															By(
																nat_order.PowBaseMonotone.At(e.TermAs[Nat]("4095"), e.TermAs[Nat]("4096"), m),
																nat_order.LessEqRefl,
																nat_order.LessEqMul2.At(
																	e.TermAs[Nat]("4095 ^ m"),
																	e.TermAs[Nat]("4096 ^ m"),
																	growth,
																	growth)))
														e.Do(same[2].Rw())
														e.LetAs[Nat]("x", "port_cross(V, σ, λu:num. «old»(p(u), rem(z(u), 2 ^ (7177 * w * m)), m))")
														e.LetAs[Nat]("x₁", "port_cross(V, σ, λu:num. f(«old»(p(u), rem(z(u), 2 ^ (7177 * w * m)), m)))")
														e.Show(
															"the bound of round m, with one more factor of 4096 and 4095",
															ByArith(GroupPremises(sparse, prior[3].At(k)), scaled, bases))
													}))))
									}))))
					})
			}))
		lastRecord := a.Have(
			"after n ≥ 1 rounds the key is entry 8 of the last record",
			"∀b x:num. «old»(b, x, n) = port_rounds_key(w, n, x)",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("b")
				b.FixAs[Nat]("x")
				some := b.Have(
					"n ≠ 0",
					"n ≠ 0",
					ByArith(positive))
				b.Show(
					"record n − 1 is the last record",
					Unfold(PortRoundsKeyDef),
					By(some))
			}))
		current := a.Conjuncts(
			GroupPremises(room, rounds.At(n)),
			"exactly one labeling passes n rounds",
			"the keys of a passing labeling form a certified clustering")
		a.Show(
			"the rounds at n, the key read off the last record",
			SplitConj(
				Case(
					"exactly one labeling passes",
					By(current[0])),
				Case(
					"its keys form a certified clustering",
					Derive(func(b *Argument) {
						z := b.FixAs[Fun[Nat, Nat]]("z")
						pass := b.Assume()
						b.Show(
							"the merged key of the last record is port_rounds_key",
							By(b.Simplified(GroupPremises(pass, current[1].At(z)), Fwd(lastRecord))))
					}))))
	}),
})}
