package disk_compression

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_compression/disk_knit"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_compression/knit_recode"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/port_map"
	"github.com/euc-ai/xugo/library/proofs/iterate/int/int_sum"
	"github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_sum"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/diagonal_scale"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/real/real_dyadic"
	"github.com/euc-ai/xugo/library/proofs/real/real_int"
	"github.com/euc-ai/xugo/library/proofs/real/real_pow"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// InitialStage — a batch of slabs is at the stage of round 0 of the compression: the empty gate
// and the initial kits of its slabs, with no charges, exponent 0 and heat 0 everywhere, are well
// at the first width, cap and area, the bundle sum of every bundle is the scaled product of the
// slabs' values exactly, and a tuple of configurations takes at most the first quota of records.
// The kits are BatchKnitRecoded's. A slab has between one and 4·B(p) terminals
// (PortBoundaryCount), so its records, all of heat 0, and its configurations, of at most
// B(p) + s(q) records each, are within the first width and area. With an empty gate and every
// exponent 0 all tuples of configurations are accepted and the sum is 2^b times the kit's, the
// product of the values; the volume of a tuple is its number of records, at most 5·B(p) for each
// terminal of the bundle.
var InitialStage = initialStageThm{family.Add(registry.ProofEntry{
	Name: "InitialStage",
	Key:  "prop_5cdaf5c025693b5d",
	Reading: "The stage of round m is DiskStageDef's: a gate of at most 4m coordinates bounded " +
		"by D, the kit of each slab well at the round's width, cap and area, and for every bundle " +
		"of at most N·B(z) terminals at an exterior exponent b ≤ 0 the scaled product of the " +
		"slabs' values within 2^(−quota) modulo 2 of the kits' bundle sum, each accepted tuple of " +
		"volume at most the quota at base 4α(K + 1) and, after round 0, of exponent at least −D. " +
		"The values of round m are quota α^(T − m)·N·B(z)·B(1), width 16384^m·B(t + 1), area " +
		"36^m·B(p + 1) and cap (K + 2)^m·B(t + 50), with B(i) = diag_budget(T, i). Here the three " +
		"inequalities are the first width (CompressionSchedule's), the first area and the first " +
		"quota, which the shrink α = 2^(p + 1) gives from T = 3 on.",
	Build: family.Theorem(Statement{
		Binders: "∀α K p z t T N D:num. ∀I:set(num). ∀s:(num → num). ∀F:(num → (num → num) → int).",
		Hypotheses: []string{
			"disk_batch(diag_budget(T, p), diag_budget(T, t), I, s, F)",
			"5 * diag_budget(T, p) * (2 ^ diag_budget(T, t) + 2) ^ 4 ≤ 2 ^ diag_budget(T, t + 1)",
			"5 * diag_budget(T, p) ≤ diag_budget(T, p + 1)",
			"5 * diag_budget(T, p) ≤ α ^ T",
		},
		Conclusion: "∃G:disk_gate. ∃Φ:(num → disk_slab_kit). " +
			"    disk_stage(α, K, T, N, D, p, z, t, I, s, F, 0, G, Φ)",
		Abbrev: Abbrev{
			{Name: "initial kit", Text: "λq:num. " +
				"    disk_slab_kit_of(r(q), " +
				"        κ(q), " +
				"        τ(q), " +
				"        β(q), " +
				"        λj:num. 0, " +
				"        λj:num. int_of_num(0), " +
				"        g(q), " +
				"        λj:num. λk:num. int_of_num(0))"},
			{Name: "tuples", Text: "indexed_functions(J, " +
				"    λi:num. ∅, " +
				"    λi:num. " +
				"        disk_configurations({j:num | j < r(a(i))}, s(a(i)), τ(a(i)), β(a(i)), κ(a(i)), x(i)))"},
			{Name: "weight", Text: "λC:(num → set(num)). real_of_int(Π_{i∈J} Π_{j∈C(i)} g(a(i), j))"},
		},
	},
		func(
			arg *Argument,
			α, K, p, z, t, T, N, D *Expr[Nat],
			I *Expr[Set[Nat]],
			s *Arrow[Nat, Nat],
			F *Arrow2[Nat, Fun[Nat, Nat], Int],
			batch, growth, area, quota Fact,
		) {
			budgetP := arg.TermAs[Nat]("diag_budget(T, p)")
			budgetT := arg.TermAs[Nat]("diag_budget(T, t)")
			_, _, _, _, _, kit := arg.Unpack5As[Fun[Nat, Nat], Fun2[Nat, Nat, Nat], Fun2[Nat, Nat, Nat], Fun3[Nat, Nat, Nat, Prod[Nat, Nat]], Fun2[Nat, Nat, Int]](
				GroupPremises(batch, At(knit_recode.BatchKnitRecoded, budgetP, budgetT, I, s, F)),
				"r",
				"τ",
				"β",
				"κ",
				"g")
			parts := arg.Conjuncts(
				kit,
				"the records of each slab form a knit with their bounds",
				"a configuration of a slab at bits takes at most B(p) + s(q) records",
				"and the tuples of configurations weigh the product of the values")
			slabs, configurations, bundles := parts[0], parts[1], parts[2]
			terminals := arg.Have(
				"a slab of the batch has at least one terminal and at most 4·B(p)",
				"∀q:num. q ∈ I ⇒ 0 < s(q) ∧ s(q) ≤ 4 * diag_budget(T, p)",
				Derive(func(step *Argument) {
					q := step.FixAs[Nat]("q")
					inI := step.Assume()
					slab := step.Have(
						"a member of the batch is a slab",
						"disk_slab(diag_budget(T, p), s(q), diag_budget(T, t), F(q))",
						By(batch, inI, disk_knit.DiskBatchDef))
					V, σ, walk, _, drawn := step.Unpack4As[Set[Nat], Fun[Prod[Nat, Nat], Prod[Nat, Nat]], Fun[Nat, Prod[Nat, Nat]], Fun2[Nat, Fun[Nat, Nat], Int]](
						step.Unfolded(slab, disk_knit.DiskSlabDef))
					step.Show(
						"its terminals are distinct open darts of a port map on at most B(p) vertices",
						ByArith(drawn, port_map.PortBoundaryCount.At(V, σ, s.Apply(q), walk)))
				}))
			budgets := arg.Conjuncts(
				arg.Have(
					"the budgets are powers of 2, positive and increasing in the index",
					"1 ≤ diag_budget(T, p) ∧ diag_budget(T, t) ≤ diag_budget(T, t + 1) ∧ 1 ≤ diag_budget(T, 1)",
					ByArith(
						diagonal_scale.DiagBudgetDef.At(T, p),
						diagonal_scale.DiagBudgetDef.At(T, t),
						diagonal_scale.DiagBudgetDef.At(T, arg.TermAs[Nat]("t + 1")),
						diagonal_scale.DiagBudgetDef.At(T, arg.TermAs[Nat]("1")),
						nat_order.PowTwoMonotone.At(arg.TermAs[Nat]("t * T"), arg.TermAs[Nat]("(t + 1) * T")))),
				"B(p) is positive",
				"B(t) is at most B(t + 1)",
				"and B(1) is positive")
			slabBudget, widthBudget, unitBudget := budgets[0], budgets[1], budgets[2]
			wells := arg.Have(
				"the initial kit of a slab, with no charges, exponent "+
					"0 and heat 0, is well at the first width, cap and area",
				Statement{
					Binders: "∀q:num.",
					Hypotheses: []string{
						"q ∈ I",
					},
					Conclusion: "disk_slab_kit_well(K, " +
						"    s(q), " +
						"    «width»(T, t, 0), " +
						"    «cap»(K, T, t, 0), " +
						"    «area»(T, p, 0), " +
						"    «initial kit»(q))",
				},
				Derive(func(step *Argument) {
					q := step.FixAs[Nat]("q")
					inI := step.Assume()
					terminal := step.Have(
						"the slab has a terminal",
						"0 < s(q)",
						ByArith(inI, terminals.At(q)))
					fits := step.Have(
						"and its at most 4·B(p) terminals are within the first area",
						"s(q) ≤ «area»(T, p, 0)",
						ByArith(inI, terminals.At(q), area))
					weight := step.Have(
						"a weight within 2^B(t) is within 2 to the first width",
						"2 ^ diag_budget(T, t) ≤ 2 ^ ((0 + 1) * «width»(T, t, 0))",
						ByArith(
							widthBudget,
							nat_order.PowTwoMonotone.At(budgetT, step.TermAs[Nat]("(0 + 1) * «width»(T, t, 0)"))))
					records := step.Have(
						"bits, terminal labels and weights are those of the kit; heat, exponent and charges are 0",
						Statement{
							Binders: "∀j:num.",
							Hypotheses: []string{
								"j < r(q)",
							},
							Conclusion: "β(q, j) < 2 ∧ " +
								"τ(q, j) ≤ s(q) ∧ " +
								"0 ≤ K ∧ " +
								"|int_of_num(0)| ≤ int_of_num(«cap»(K, T, t, 0)) ∧ " +
								"|g(q, j)| ≤ int_of_num(2 ^ ((0 + 1) * «width»(T, t, 0))) ∧ " +
								"(∀k:num. |int_of_num(0)| ≤ int_of_num(«cap»(K, T, t, 0)))",
						},
						ByArith(inI, slabs.At(q), weight))
					count := step.Have(
						"the records, all of heat 0, number at most 5·B(p)·(2^B(t) + 2)^4, within 2 to the first width",
						"∀v:num. card({j:num | j < r(q) ∧ 0 ≤ v}) ≤ 2 ^ ((v + 1) * «width»(T, t, 0))",
						Derive(func(inner *Argument) {
							inner.FixAs[Nat]("v")
							all := inner.Have(
								"every record has heat at most v",
								"card({j:num | j < r(q) ∧ 0 ≤ v}) = r(q)",
								ByArith(num_segment.CardBelowStrict.At(inner.TermAs[Nat]("r(q)"))))
							inner.Show(
								"and the slab has at most 4·B(p) terminals",
								ByArith(
									all,
									inI,
									slabs.At(q),
									terminals.At(q),
									growth,
									slabBudget,
									widthBudget,
									unitBudget,
									nat_order.PowTwoMonotone.At(
										inner.TermAs[Nat]("diag_budget(T, t + 1)"),
										inner.TermAs[Nat]("(v + 1) * «width»(T, t, 0)"))))
						}))
					sizes := step.Have(
						"a configuration of the slab at bits has at most B(p) + s(q) records, within the first area",
						Statement{
							Binders: "∀y:(num → num). ∀S:set(num).",
							Hypotheses: []string{
								"∀i:num. i < s(q) ⇒ y(i) < 2",
								"S ∈ disk_configurations({j:num | j < r(q)}, s(q), τ(q), β(q), κ(q), y)",
							},
							Conclusion: "card(S) ≤ «area»(T, p, 0)",
						},
						Derive(func(inner *Argument) {
							y := inner.FixAs[Fun[Nat, Nat]]("y")
							S := inner.FixAs[Set[Nat]]("S")
							configured := inner.Assume()
							inner.Show(
								"which is at most 5·B(p), within the first area",
								ByArith(GroupPremises(inI, configured, configurations.At(q, y, S)), inI, terminals.At(q), area))
						}))
					step.Show(
						"so the kit of the slab is well",
						Unfold(disk_knit.DiskSlabKitWellDef),
						By(terminal, fits, inI, slabs.At(q), records, count, sizes))
				}))
			arg.Take(arg.Term("disk_gate_of(0, λk:num. int_of_num(0), λk:num. int_of_num(0))"))
			arg.Take(arg.Term("«initial kit»"))
			arg.Show(
				"the gate is empty, the kits are well, and every bundle is exact within the first quota",
				Unfold(DiskStageDef),
				SplitConjAll(
					Case(
						"an empty gate has no coordinates",
						ByArith()),
					Case(
						"and no coordinate to bound",
						Unfold(disk_knit.DiskGateBoundedDef),
						Derive(func(step *Argument) {
							step.FixAs[Nat]("k")
							below := step.Assume()
							step.Show(
								"no coordinate is below 0",
								ByArith(below))
						})),
					Case(
						"the kits are well",
						By(wells)),
					Case(
						"the bundle sum of a bundle is its scaled product, and a tuple is within the first quota",
						Derive(func(step *Argument) {
							J := step.FixAs[Set[Nat]]("J")
							slabOf := step.FixAs[Fun[Nat, Nat]]("a")
							x := step.FixAs[Fun2[Nat, Nat, Nat]]("x")
							step.FixAs[Int]("b")
							bundle := step.Conjuncts(
								step.Assume(),
								"J is finite",
								"its occurrences read slabs of the batch",
								"with at most N·B(z) terminals in all",
								"x reads bits at their terminals",
								"and the exterior exponent is not positive")
							finite, inBatch, fewTerminals, bits, nonpositive :=
								bundle[0], bundle[1], bundle[2], bundle[3], bundle[4]
							tuples := step.TermAs[Set[Fun[Nat, Set[Nat]]]]("«tuples»")
							weights := step.Have(
								"the tuples weigh the product of the values",
								"Σ_{C∈«tuples»} «weight»(C) = Π_{i∈J} real_of_int(F(a(i), x(i)))",
								By(GroupPremises(finite, inBatch, bits, bundles.At(J, slabOf, x))))
							ungated := step.TermAs[Set[Fun[Nat, Set[Nat]]]](
								"disk_accepted_tuples(J, " +
									"    λi:num. " +
									"        disk_configurations({j:num | j < r(a(i))}, s(a(i)), τ(a(i)), β(a(i)), κ(a(i)), x(i)), " +
									"    λi:num. λj:num. int_of_num(0), " +
									"    λi:num. λj:num. λk:num. int_of_num(0), " +
									"    disk_gate_of(0, λk:num. int_of_num(0), λk:num. int_of_num(0)), " +
									"    b)")
							vanish := step.Have(
								"every exponent being 0, the exponent of a tuple is 0",
								"∀C:(num → set(num)). Σ_{i∈J} Σ_{j∈C(i)} int_of_num(0) = int_of_num(0)",
								By(int_sum.Vanish))
							pointwise := step.Have(
								"so the empty gate and the test of the exponent accept every tuple of configurations",
								"∀C:(num → set(num)). "+
									"    C ∈ "+
									"    disk_accepted_tuples(J, "+
									"        λi:num. "+
									"            disk_configurations({j:num | j < r(a(i))}, "+
									"                s(a(i)), "+
									"                τ(a(i)), "+
									"                β(a(i)), "+
									"                κ(a(i)), "+
									"                x(i)), "+
									"        λi:num. λj:num. int_of_num(0), "+
									"        λi:num. λj:num. λk:num. int_of_num(0), "+
									"        disk_gate_of(0, λk:num. int_of_num(0), λk:num. int_of_num(0)), "+
									"        b) ⇔ "+
									"    C ∈ «tuples»",
								Derive(func(inner *Argument) {
									C := inner.FixAs[Fun[Nat, Set[Nat]]]("C")
									inner.Show(
										"the exponent b + 0 is not positive, and there is no charge to test",
										Simp(
											Fwd(disk_knit.DiskAcceptedTuplesDef),
											Fwd(disk_knit.DiskGatePassesDef),
											disk_knit.DiskGateData.Parts),
										ByArith(vanish.At(C), nonpositive))
								}))
							accepted := step.Have(
								"the accepted tuples are the tuples of configurations",
								"disk_accepted_tuples(J, "+
									"    λi:num. "+
									"        disk_configurations({j:num | j < r(a(i))}, s(a(i)), τ(a(i)), β(a(i)), κ(a(i)), x(i)), "+
									"    λi:num. λj:num. int_of_num(0), "+
									"    λi:num. λj:num. λk:num. int_of_num(0), "+
									"    disk_gate_of(0, λk:num. int_of_num(0), λk:num. int_of_num(0)), "+
									"    b) = "+
									"«tuples»",
								By(pointwise, set_basic.Extension.At(ungated, tuples)))
							total := step.Have(
								"the bundle sum is 2^b times the product of the values",
								"disk_bundle_sum(J, "+
									"    λi:num. "+
									"        disk_configurations({j:num | j < r(a(i))}, s(a(i)), τ(a(i)), β(a(i)), κ(a(i)), x(i)), "+
									"    λi:num. λj:num. int_of_num(0), "+
									"    λi:num. λS:set(num). Π_{j∈S} g(a(i), j), "+
									"    λi:num. λj:num. λk:num. int_of_num(0), "+
									"    disk_gate_of(0, λk:num. int_of_num(0), λk:num. int_of_num(0)), "+
									"    b) = "+
									"real_zpow(&2, b) * Π_{i∈J} real_of_int(F(a(i), x(i)))",
								Unfold(disk_knit.DiskBundleSumDef),
								accepted.Rw(),
								Derive(func(inner *Argument) {
									termwise := inner.Have(
										"each term carries the exterior exponent alone",
										"∀C:(num → set(num)). "+
											"    real_zpow(&2, b + Σ_{i∈J} Σ_{j∈C(i)} int_of_num(0)) * «weight»(C) = "+
											"    real_zpow(&2, b) * «weight»(C)",
										Derive(func(leaf *Argument) {
											C := leaf.FixAs[Fun[Nat, Set[Nat]]]("C")
											leaf.Show(
												"the exponent of the tuple is 0",
												ByArith(vanish.At(C)))
										}))
									inner.Show(
										"the common factor 2^b comes out of the sum, which is the product of the values",
										By(
											termwise,
											weights,
											real_sum.CongruenceEverywhere.At(
												tuples,
												inner.TermAs[Fun[Fun[Nat, Set[Nat]], Real]](
													"λC:(num → set(num)). real_zpow(&2, b + Σ_{i∈J} Σ_{j∈C(i)} int_of_num(0)) * «weight»(C)"),
												inner.TermAs[Fun[Fun[Nat, Set[Nat]], Real]](
													"λC:(num → set(num)). real_zpow(&2, b) * «weight»(C)")),
											real_sum.ScalarLeft.At(
												inner.TermAs[Real]("real_zpow(&2, b)"),
												inner.TermAs[Fun[Fun[Nat, Set[Nat]], Real]]("«weight»"),
												tuples)))
								}))
							step.Show(
								"so the bundle is exact, and a tuple has at most the first quota of records",
								SplitConj(
									Case(
										"the scaled product is the bundle sum, so the two are near",
										Simp(Fwd(real_dyadic.RealNearDef)),
										Derive(func(inner *Argument) {
											inner.Take(inner.TermAs[Real]("&0"))
											inner.Show(
												"their difference is 0, and 1/2^quota is not negative",
												ByArith(
													total,
													real_int.IntegerOfNum.At(inner.TermAs[Nat]("0")),
													real_pow.PowPos.At(
														inner.TermAs[Real]("&2"),
														inner.TermAs[Nat]("«quota»(α, T, N, z, 0)"))))
										})),
									Case(
										"an accepted tuple has volume 1 for each of its records, at most 5·B(p)·s(a(i)) at occurrence i",
										Derive(func(inner *Argument) {
											C := inner.FixAs[Fun[Nat, Set[Nat]]]("C")
											isAccepted := inner.Assume()
											inTuples := inner.Have(
												"an accepted tuple is a tuple of configurations",
												"C ∈ «tuples»",
												By(isAccepted, pointwise.At(C)))
											termwise := inner.Have(
												"occurrence i contributes its records, at most B(p) + s(a(i)) ≤ 5·B(p)·s(a(i))",
												"∀i:num. i ∈ J ⇒ Σ_{j∈C(i)} «q»(α, K) ^ 0 ≤ 5 * diag_budget(T, p) * s(a(i))",
												Derive(func(leaf *Argument) {
													i := leaf.FixAs[Nat]("i")
													inJ := leaf.Assume()
													coordinate := leaf.Have(
														"the coordinate at i is a configuration of the slab of the occurrence",
														"C(i) ∈ disk_configurations({j:num | j < r(a(i))}, s(a(i)), τ(a(i)), β(a(i)), κ(a(i)), x(i))",
														By(
															inTuples,
															inJ,
															indexed_functions.IndexedFunctionsCoordinate.At(
																J,
																leaf.TermAs[Fun[Nat, Set[Nat]]]("λi:num. ∅"),
																leaf.TermAs[Fun[Nat, Set[Set[Nat]]]](
																	"λi:num. disk_configurations({j:num | j < r(a(i))}, s(a(i)), τ(a(i)), β(a(i)), κ(a(i)), x(i))"),
																i,
																C)))
													local := leaf.Have(
														"that slab is in the batch, and the configuration is finite, a set of its records",
														"a(i) ∈ I ∧ finite(C(i))",
														BySets(
															inJ,
															inBatch,
															coordinate,
															disk_knit.DiskConfigurationsDef,
															num_segment.FiniteBelowStrict.At(leaf.TermAs[Nat]("r(a(i))")),
															finite_set.FiniteSubset.At(
																leaf.TermAs[Set[Nat]]("C(i)"),
																leaf.TermAs[Set[Nat]]("{j:num | j < r(a(i))}"))))
													slabBits := leaf.Have(
														"x reads bits at the terminals of the slab of the occurrence",
														"∀k:num. k < s(a(i)) ⇒ x(i, k) < 2",
														By(inJ, bits))
													few := leaf.Have(
														"so the configuration takes at most B(p) + s(a(i)) records",
														"card(C(i)) ≤ diag_budget(T, p) + s(a(i))",
														By(
															local,
															slabBits,
															coordinate,
															configurations.At(
																leaf.TermAs[Nat]("a(i)"),
																leaf.TermAs[Fun[Nat, Nat]]("x(i)"),
																leaf.TermAs[Set[Nat]]("C(i)"))))
													leaf.Show(
														"count its records, each of volume 1",
														ByArith(
															local,
															few,
															terminals.At(leaf.TermAs[Nat]("a(i)")),
															slabBudget,
															nat_sum.SumConst.At(
																leaf.TermAs[Set[Nat]]("C(i)"),
																leaf.TermAs[Nat]("«q»(α, K) ^ 0"))))
												}))
											summed := inner.Have(
												"summed over the occurrences",
												"Σ_{i∈J} Σ_{j∈C(i)} «q»(α, K) ^ 0 ≤ Σ_{i∈J} 5 * diag_budget(T, p) * s(a(i))",
												By(
													finite,
													termwise,
													nat_sum.Monotone.At(
														J,
														inner.TermAs[Fun[Nat, Nat]]("λi:num. Σ_{j∈C(i)} «q»(α, K) ^ 0"),
														inner.TermAs[Fun[Nat, Nat]]("λi:num. 5 * diag_budget(T, p) * s(a(i))"))))
											product := inner.Have(
												"5·B(p) times the terminals of the bundle is at most α^T·N·B(z)",
												"5 * diag_budget(T, p) * Σ_{i∈J} s(a(i)) ≤ α ^ T * (N * diag_budget(T, z))",
												ByArith(quota, fewTerminals))
											inner.Show(
												"which is within the first quota, B(1) being positive",
												ByArith(
													finite,
													summed,
													product,
													slabBudget,
													widthBudget,
													unitBudget,
													nat_sum.ScalarLeft.At(
														inner.TermAs[Nat]("5 * diag_budget(T, p)"),
														inner.TermAs[Fun[Nat, Nat]]("λi:num. s(a(i))"),
														J)))
										}))))
						}))))
		}),
})}
