package disk_compression

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/real/real_dyadic"
	"github.com/euc-ai/xugo/library/registry"
)

// RoundStep — one round of the compression: under the crossing rule, for the round's constants
// and a scale meeting the schedule, a gate and kits at the stage of a round m before the last
// give a gate and kits at the stage of round m + 1. RoundSchedule moves the six inequalities to
// the width, the cap, the area and the quota Q of round m, where KitRound replaces every kit and
// appends four coordinates to the gate, its new bundle sums within 2^(-2Q) of the old ones and α
// times the volume of an accepted new tuple within Q. The old sums are within 2^(-Q) of the batch
// values, and the two errors compose (NearCompose) into the error 2^(-Q') of the next quota, as
// Q = α·Q'; the same equation puts the new volumes within Q'.
var RoundStep = roundStepThm{family.Add(registry.ProofEntry{
	Name: "RoundStep",
	Key:  "prop_6568980aa35cec79",
	Reading: "The stage is DiskStageDef's, at the same batch. K is the cluster bound of the " +
		"separator at rate 36α and E its label exponent, M the window constant of the patch " +
		"expansion and W the patch width past which the catalog expands; the six inequalities " +
		"are CompressionSchedule's reserve, basic bound, buffer, depth, label overhead and patch " +
		"width at a = α, e = E and w₀ = W, with «width», «area» and «cap» at the last round.",
	Build: family.Theorem(Statement{
		Binders: "∀K:num.",
		Hypotheses: []string{
			"disk_crossing_rule",
			"0 < K",
		},
		Conclusion: "∃M:num. " +
			"    0 < M ∧ " +
			"    (∀α:num. " +
			"        2 ≤ α ⇒ " +
			"        ∃W:num. " +
			"        ∀E p z t T N D m:num. " +
			"        ∀I:set(num). " +
			"        ∀s:(num → num). " +
			"        ∀F:(num → (num → num) → int). " +
			"        ∀G:disk_gate. " +
			"        ∀Φ:(num → disk_slab_kit). " +
			"            m < T ∧ " +
			"            0 < N ∧ " +
			"            (∀x:num. " +
			"            ∃f:(num → num → (num → num) → (num → num) → (num → num) → bool). " +
			"            ∃ρ:(num → num). " +
			"                port_scheme(36 * α, K, x, (x + 2) ^ E, f, ρ)) ∧ " +
			"            4 * α * K ≤ diag_budget(T, 1) ∧ " +
			"            36 * K ≤ diag_budget(T, t + 1) ∧ " +
			"            «buffer»(α, K, M, «width»(T, t, T)) ≤ diag_budget(T, t + 50) ∧ " +
			"            «depth»(α, " +
			"                K, " +
			"                M, " +
			"                «width»(T, t, T), " +
			"                α ^ T * (N * diag_budget(T, z) * diag_budget(T, 1))) ≤ " +
			"            D ∧ " +
			"            «overhead»(K, E, «area»(T, p, T), «cap»(K, T, t, T), 1 + 4 * T) ≤ " +
			"            2 ^ diag_budget(T, t + 1) ∧ " +
			"            W ≤ 2 * diag_budget(T, t + 1) ∧ " +
			"            disk_stage(α, K, T, N, D, p, z, t, I, s, F, m, G, Φ) ⇒ " +
			"            ∃G':disk_gate. ∃Φ':(num → disk_slab_kit). " +
			"                disk_stage(α, K, T, N, D, p, z, t, I, s, F, m + 1, G', Φ'))",
	}, func(arg *Argument, K *Expr[Nat], rule, positive Fact) {
		M, kits := arg.UnpackAs[Nat](GroupPremises(rule, positive, At(KitRound, K)), "M")
		window := arg.Conjuncts(
			kits,
			"M is positive",
			"at every shrink the kits of a round are replaced past a patch width")
		windowPositive, replacing := window[0], window[1]
		arg.Take(M)
		arg.Show(
			"the window constant of the round on kits serves the schedule",
			SplitConj(
				Case(
					"M is positive",
					By(windowPositive)),
				Case(
					"at every shrink the patch width of the round on kits serves every round before the last",
					Derive(func(step *Argument) {
						α := step.FixAs[Nat]("α")
						shrink := step.Assume()
						W, replaced := step.UnpackAs[Nat](GroupPremises(shrink, replacing.At(α)), "W")
						step.Take(W)
						E := step.FixAs[Nat]("E")
						p := step.FixAs[Nat]("p")
						z := step.FixAs[Nat]("z")
						t := step.FixAs[Nat]("t")
						T := step.FixAs[Nat]("T")
						N := step.FixAs[Nat]("N")
						D := step.FixAs[Nat]("D")
						m := step.FixAs[Nat]("m")
						I := step.FixAs[Set[Nat]]("I")
						s := step.FixAs[Fun[Nat, Nat]]("s")
						step.FixAs[Fun2[Nat, Fun[Nat, Nat], Int]]("F")
						G := step.Fix("G")
						Φ := step.Fix("Φ")
						given := step.Conjuncts(
							step.Assume(),
							"the round m is before the last",
							"the scale is positive",
							"a separator scheme at rate 36α exists at every size",
							"the reserve fits the first budget",
							"the basic bound fits the first width",
							"the buffer at the last width fits the first cap",
							"the depth at the last width and the first quota fits D",
							"the label overhead of the last round fits the first width",
							"the patch width is at most twice the first width",
							"the gate and the kits are at the stage of round m")
						round, scale, separators := given[0], given[1], given[2]
						reserve, basic, buffer, depth, labels, patch :=
							given[3], given[4], given[5], given[6], given[7], given[8]
						stage := step.Conjuncts(
							step.Unfolded(given[9], DiskStageDef),
							"the gate has at most 4m coordinates",
							"it is bounded by D",
							"every slab's kit is well at the width, the cap and the area of round m",
							"on every bundle the sum is near the batch values and the accepted tuples keep the budget")
						dimension, gate, wells, bundles := stage[0], stage[1], stage[2], stage[3]
						schedule := step.Conjuncts(
							step.Have(
								"the schedule at round m",
								"4 * α * K * (N * diag_budget(T, z)) ≤ «quota»(α, T, N, z, m) ∧ "+
									"36 * K ≤ «width»(T, t, m) ∧ "+
									"«buffer»(α, K, M, «width»(T, t, m)) ≤ «cap»(K, T, t, m) ∧ "+
									"«depth»(α, K, M, «width»(T, t, m), «quota»(α, T, N, z, m)) ≤ D ∧ "+
									"«overhead»(K, E, «area»(T, p, m), «cap»(K, T, t, m), G.size + 1) ≤ 2 ^ «width»(T, t, m) ∧ "+
									"W ≤ 2 * «width»(T, t, m) ∧ "+
									"«width»(T, t, m + 1) = 16384 * «width»(T, t, m) ∧ "+
									"«cap»(K, T, t, m + 1) = (K + 2) * «cap»(K, T, t, m) ∧ "+
									"«area»(T, p, m + 1) = 36 * «area»(T, p, m) ∧ "+
									"«quota»(α, T, N, z, m) = α * «quota»(α, T, N, z, m + 1) ∧ "+
									"0 < «quota»(α, T, N, z, m + 1) ∧ "+
									"&1 / &2 ^ «quota»(α, T, N, z, m) + &1 / &2 ^ (2 * «quota»(α, T, N, z, m)) ≤ "+
									"&1 / &2 ^ «quota»(α, T, N, z, m + 1)",
								By(
									At(RoundSchedule, α, K, M, E, p, z, t, T, N, D, W, m, step.TermAs[Nat]("G.size")),
									round,
									dimension,
									shrink,
									scale,
									reserve,
									basic,
									buffer,
									depth,
									labels,
									patch)),
							"the reserve of the terminal budget fits the quota of round m",
							"the basic bound fits its width",
							"the buffer at its width fits its cap",
							"the depth at its width and quota fits D",
							"the label overhead at its area, cap and dimension fits its width",
							"the patch width is at most twice its width",
							"the next width is 16384 times its width",
							"the next cap is K + 2 times its cap",
							"the next area is 36 times its area",
							"its quota is α times the next quota",
							"the next quota is positive",
							"the errors at its quota sum to at most the error at the next quota")
						quotaFits, basicFits, bufferFits := schedule[0], schedule[1], schedule[2]
						depthFits, overheadFits, patchFits := schedule[3], schedule[4], schedule[5]
						nextWidth, nextCap, nextArea := schedule[6], schedule[7], schedule[8]
						quotaStep, errors := schedule[9], schedule[11]
						area := step.TermAs[Nat]("«area»(T, p, m)")
						separator := step.Have(
							"a separator scheme at the area of round m",
							"∃f:(num → num → (num → num) → (num → num) → (num → num) → bool). ∃ρ:(num → num). "+
								"    port_scheme(36 * α, K, «area»(T, p, m), («area»(T, p, m) + 2) ^ E, f, ρ)",
							By(separators.At(area)))
						Gʹ, Φʹ, output := step.Unpack2(
							GroupPremises(
								separator,
								quotaFits,
								basicFits,
								bufferFits,
								depthFits,
								overheadFits,
								patchFits,
								gate,
								wells,
								replaced.At(
									E,
									step.TermAs[Nat]("«width»(T, t, m)"),
									step.TermAs[Nat]("«cap»(K, T, t, m)"),
									area,
									step.TermAs[Nat]("«quota»(α, T, N, z, m)"),
									D,
									step.TermAs[Nat]("N * diag_budget(T, z)"),
									I,
									s,
									G,
									Φ)),
							"G'",
							"Φ'")
						replacement := step.Conjuncts(
							output,
							"the new gate has four more coordinates",
							"it is bounded by D",
							"the new kits are well at 16384 times the width, K + 2 times the cap and 36 times the area",
							"on every bundle within the budget the round compares the sums and bounds the new tuples")
						longer, newGate, newWells, newBundles :=
							replacement[0], replacement[1], replacement[2], replacement[3]
						step.Take(Gʹ)
						step.Take(Φʹ)
						step.Do(Unfold(DiskStageDef))
						step.Show(
							"the four clauses of the stage at round m + 1",
							SplitConjAll(
								Case(
									"four more coordinates stay within 4(m + 1)",
									ByArith(dimension, longer)),
								Case(
									"the new gate is bounded by D",
									By(newGate)),
								Case(
									"the kits are well at the width, the cap and the area of round m + 1",
									nextWidth.Rw(),
									nextCap.Rw(),
									nextArea.Rw(),
									By(newWells)),
								Case(
									"on every bundle the new sum is near the batch values and the accepted tuples keep the next budget",
									Derive(func(onBundle *Argument) {
										J := onBundle.FixAs[Set[Nat]]("J")
										occurrence := onBundle.FixAs[Fun[Nat, Nat]]("a")
										x := onBundle.FixAs[Fun2[Nat, Nat, Nat]]("x")
										exterior := onBundle.FixAs[Int]("b")
										bundle := onBundle.Conjuncts(
											onBundle.Assume(),
											"the bundle has finitely many occurrences",
											"each a slab of the batch",
											"with terminals within the budget",
											"and bit inputs",
											"and its exterior exponent is at most 0")
										finite, inside, terminals := bundle[0], bundle[1], bundle[2]
										inputs, nonpositive := bundle[3], bundle[4]
										old := onBundle.Conjuncts(
											GroupPremises(
												finite,
												inside,
												terminals,
												inputs,
												nonpositive,
												bundles.At(J, occurrence, x, exterior)),
											"the old sum is within 2^(-quota) of the batch values",
											"the accepted old tuples have volume within the quota, and depth after the first round")
										oldNear, oldBudget := old[0], old[1]
										volume := onBundle.Have(
											"so every accepted old tuple is within the quota of round m",
											Statement{
												Binders: "∀C:(num → set(num)).",
												Hypotheses: []string{
													"C ∈ «kit accepted»(s, G, Φ, J, a, x, b)",
												},
												Conclusion: "Σ_{i∈J} Σ_{j∈C(i)} «q»(α, K) ^ Φ(a(i)).heat(j) ≤ «quota»(α, T, N, z, m)",
											},
											Derive(func(tuple *Argument) {
												C := tuple.FixAs[Fun[Nat, Set[Nat]]]("C")
												accepted := tuple.Assume()
												tuple.Show(
													"the stage bounds the volume of this tuple",
													By(GroupPremises(accepted, oldBudget.At(C))))
											}))
										compared := onBundle.Conjuncts(
											GroupPremises(
												finite,
												inside,
												terminals,
												inputs,
												nonpositive,
												volume,
												newBundles.At(J, occurrence, x, exterior)),
											"the new sum is within 2^(-2·quota) of the old",
											"every accepted new tuple has α times its volume within the quota and depth at least -D")
										newNear, newBudget := compared[0], compared[1]
										onBundle.Show(
											"the errors compose and the budget passes to the next quota",
											SplitConj(
												Case(
													"the new sum is within the next error of the batch values",
													By(oldNear, newNear, errors, real_dyadic.NearCompose)),
												Case(
													"an accepted new tuple is within the next quota and its exponent at least -D",
													Derive(func(tuple *Argument) {
														C := tuple.FixAs[Fun[Nat, Set[Nat]]]("C")
														accepted := tuple.Assume()
														bound := tuple.Conjuncts(
															GroupPremises(accepted, newBudget.At(C)),
															"α times its volume is within the quota of round m",
															"its exponent is at least -D")
														scaled, deep := bound[0], bound[1]
														tuple.Show(
															"the quota of round m is α times the next, and α is positive",
															SplitConj(
																Case(
																	"its volume is within the next quota",
																	ByArith(scaled, quotaStep, shrink)),
																Case(
																	"its exponent is at least -D",
																	By(deep))))
													}))))
									}))))
					}))))
	}),
})}
