package disk_compression

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/certified_separator/certified_separator"
	"github.com/euc-ai/xugo/library/proofs/nat_num/diagonal_scale"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/registry"
)

// CircuitCompression — the compression of a batch of slabs under the crossing rule: with the
// shrink α = 2^(p + 1), the separator at rate 36α gives the cluster bound K and the label
// exponent E, the round step its window constant and patch width, and the schedule a threshold
// past which every round's inequalities hold, twice the last width among them. Past it the
// initial kits are the stage of round 0 (InitialStage), each round before the last gives the
// next stage (RoundStep), and the stage of round T is trimmed to disk records (CompressionTrim).
var CircuitCompression = circuitCompressionThm{family.Add(registry.ProofEntry{
	Name: "CircuitCompression",
	Key:  "prop_56a1d2f7861842b3",
	Reading: "Under the crossing rule, past a threshold on T, every batch of slabs q ∈ I at a " +
		"scale diagonal_scale_at(A, T, n, L, N, D), port disks on at most B(p) vertices at width " +
		"B(t) with s(q) terminals and boundary values F(q), has disk records of width B(t + 100) " +
		"and height B(1), with a gate of slopes at most 1 and limits at most D in size, whose " +
		"bundle at the budget N·B(z)·B(1), for every bundle of at most N·B(z) terminals at bit " +
		"inputs and a nonpositive exterior exponent b, is within two to the negative of that " +
		"budget, modulo 2, of 2^b times the product of the slabs' values. B(i) = diag_budget(T, i).",
	Build: family.Sections(Statement{
		Binders: "∀p z t:num.",
		Hypotheses: []string{
			"disk_crossing_rule",
		},
		Conclusion: "∃T₀:num. " +
			"∀A T n L N D:num. " +
			"∀I:set(num). " +
			"∀s:(num → num). " +
			"∀F:(num → (num → num) → int). " +
			"    T₀ ≤ T ∧ " +
			"    diagonal_scale_at(A, T, n, L, N, D) ∧ " +
			"    disk_batch(diag_budget(T, p), diag_budget(T, t), I, s, F) ⇒ " +
			"    ∃d:num. " +
			"    ∃r:(num → num). " +
			"    ∃e g:(num → num → int). " +
			"    ∃u v c:(num → num → num → int). " +
			"    ∃l h:(num → int). " +
			"        disk_records(diag_budget(T, t + 100), diag_budget(T, 1), d, I, s, r, e, g, u, v, c) ∧ " +
			"        (∀k:num. k < d ⇒ |l(k)| ≤ int_of_num(1) ∧ |h(k)| ≤ int_of_num(D)) ∧ " +
			"        (∀J:set(num). ∀a:(num → num). ∀x:(num → num → num). ∀b:int. " +
			"            finite(J) ∧ " +
			"            image(a, J) ⊆ I ∧ " +
			"            nat_sum(J, λi:num. s(a(i))) ≤ N * diag_budget(T, z) ∧ " +
			"            (∀i k:num. i ∈ J ∧ k < s(a(i)) ⇒ x(i, k) < 2) ∧ " +
			"            b ≤ int_of_num(0) ⇒ " +
			"            real_near(1, " +
			"                real_of_num(1) / &2 ^ (N * diag_budget(T, z) * diag_budget(T, 1)), " +
			"                real_zpow(real_of_num(2), b) * " +
			"                real_product(J, λi:num. real_of_int(F(a(i), x(i)))), " +
			"                disk_bundle(diag_budget(T, t + 100), " +
			"                    N * diag_budget(T, z) * diag_budget(T, 1), " +
			"                    D, " +
			"                    d, " +
			"                    s, " +
			"                    r, " +
			"                    e, " +
			"                    g, " +
			"                    u, " +
			"                    v, " +
			"                    c, " +
			"                    l, " +
			"                    h, " +
			"                    J, " +
			"                    a, " +
			"                    x, " +
			"                    b)))",
	}, func(ctx *Script, headline string) *GoalStackNode {
		// The area of the last round fits the width of the records: 36^T · B(p + 1) is at most
		// 2^((p + 7)·T), and (p + 7)·T ≤ T² ≤ 2^(2T) ≤ B(t + 100).
		lastArea := ctx.Lemma(Statement{
			Binders: "∀p t T:num.",
			Hypotheses: []string{
				"p + 7 ≤ T",
			},
			Conclusion: "«area»(T, p, T) ≤ 2 ^ diag_budget(T, t + 100)",
		}, func(a *Argument, p, t, T *Expr[Nat], large Fact) {
			two := a.TermAs[Nat]("2")
			base := a.Have(
				"36^T is at most 64^T = 2^(6T)",
				"36 ^ T ≤ 2 ^ (6 * T)",
				ByArith(
					nat_order.PowBaseMonotone.At(a.TermAs[Nat]("36"), a.TermAs[Nat]("64"), T),
					nat_arith.PowPow.At(two, a.TermAs[Nat]("6"), T)))
			area := a.Have(
				"so the area is at most 2^(6T + (p + 1)T)",
				"«area»(T, p, T) ≤ 2 ^ (6 * T + (p + 1) * T)",
				ByArith(
					base,
					diagonal_scale.DiagBudgetDef.At(T, a.TermAs[Nat]("p + 1")),
					nat_arith.PowAdd.At(two, a.TermAs[Nat]("6 * T"), a.TermAs[Nat]("(p + 1) * T"))))
			square := a.Have(
				"T² is at most 2^T · 2^T",
				"T * T ≤ 2 ^ (T + T)",
				ByArith(nat_order.LessThanPowTwoSelf.At(T), nat_arith.PowAdd.At(two, T, T)))
			budget := a.Have(
				"and 2^(2T) is at most B(t + 100)",
				"2 ^ (T + T) ≤ diag_budget(T, t + 100)",
				ByArith(
					diagonal_scale.DiagBudgetDef.At(T, a.TermAs[Nat]("t + 100")),
					nat_order.PowTwoMonotone.At(a.TermAs[Nat]("T + T"), a.TermAs[Nat]("(t + 100) * T"))))
			exponent := a.Have(
				"the exponent (p + 7)·T is at most T², hence at most B(t + 100)",
				"6 * T + (p + 1) * T ≤ diag_budget(T, t + 100)",
				ByArith(large, square, budget, nat_order.LessEqMulMono.At(T, a.TermAs[Nat]("p + 7"), T)))
			a.Show(
				"powers of two are monotone",
				ByArith(
					area,
					exponent,
					nat_order.PowTwoMonotone.At(
						a.TermAs[Nat]("6 * T + (p + 1) * T"), a.TermAs[Nat]("diag_budget(T, t + 100)"))))
		})
		// The shrink α = 2^(p + 1) pays for the first area and the first quota: B(p + 1) is
		// B(p)·B(1) = α^T, and B(1) is at least 5.
		shrink := ctx.Lemma(Statement{
			Binders: "∀α p T:num.",
			Hypotheses: []string{
				"α = 2 ^ (p + 1)",
				"5 ≤ diag_budget(T, 1)",
			},
			Conclusion: "5 * diag_budget(T, p) ≤ diag_budget(T, p + 1) ∧ 5 * diag_budget(T, p) ≤ α ^ T",
		}, func(a *Argument, α, p, T *Expr[Nat], power, five Fact) {
			two := a.TermAs[Nat]("2")
			one := a.TermAs[Nat]("1")
			next := a.TermAs[Nat]("p + 1")
			doubling := a.Have(
				"B(p + 1) is B(p) · B(1)",
				"diag_budget(T, p + 1) = diag_budget(T, p) * diag_budget(T, 1)",
				By(
					diagonal_scale.DiagBudgetDef.At(T, p),
					diagonal_scale.DiagBudgetDef.At(T, next),
					diagonal_scale.DiagBudgetDef.At(T, one),
					nat_arith.RightAddDistrib.At(p, one, T),
					nat_arith.PowAdd.At(two, a.TermAs[Nat]("p * T"), a.TermAs[Nat]("1 * T"))))
			shrunk := a.Have(
				"and α^T is B(p + 1)",
				"α ^ T = diag_budget(T, p + 1)",
				By(power, nat_arith.PowPow.At(two, next, T), diagonal_scale.DiagBudgetDef.At(T, next)))
			a.Show(
				"five times B(p) is at most B(p) · B(1)",
				ByArith(doubling, shrunk, five))
		})
		return ctx.Theorem(headline, func(arg *Argument, p, z, t *Expr[Nat], rule Fact) {
			one := arg.TermAs[Nat]("1")
			α, shrinkDef := arg.LetAs[Nat]("α", "2 ^ (p + 1)")
			rate := arg.TermAs[Nat]("36 * α")
			K, E, separator := arg.Unpack2As[Nat, Nat](
				certified_separator.CertifiedSeparator.At(rate), "K", "E")
			f, ρ, named := arg.Unpack2(separator.At(one), "f", "ρ")
			positive := arg.Have(
				"the cluster bound of the separator is positive",
				"0 < K",
				By(
					named,
					At(certified_separator.SchemeClusterPositive, rate, K, one, arg.TermAs[Nat]("(1 + 2) ^ E"), f, ρ)))
			M, round := arg.UnpackAs[Nat](GroupPremises(rule, positive, At(RoundStep, K)), "M")
			rounds := arg.Conjuncts(
				round,
				"the window constant is positive",
				"past a patch width, the stage of a round before the last gives the next")
			stepAt := rounds[1]
			two := arg.Have(
				"the shrink is at least 2",
				"2 ≤ α",
				ByArith(shrinkDef, nat_order.PowTwoMonotone.At(one, arg.TermAs[Nat]("p + 1"))))
			W, step := arg.UnpackAs[Nat](GroupPremises(two, stepAt.At(α)), "W")
			_, schedule := arg.UnpackAs[Nat](At(CompressionSchedule, α, K, M, E, p, z, t, W), "T₁")
			arg.Take(arg.TermAs[Nat]("T₁ + p + 7"))
			A := arg.FixAs[Nat]("A")
			T := arg.FixAs[Nat]("T")
			n := arg.FixAs[Nat]("n")
			L := arg.FixAs[Nat]("L")
			N := arg.FixAs[Nat]("N")
			D := arg.FixAs[Nat]("D")
			I := arg.FixAs[Set[Nat]]("I")
			s := arg.FixAs[Fun[Nat, Nat]]("s")
			F := arg.FixAs[Fun2[Nat, Fun[Nat, Nat], Int]]("F")
			given := arg.Conjuncts(
				arg.Assume(),
				"T is past the threshold",
				"the scale at T",
				"the batch of slabs")
			past, scaleAt, batch := given[0], given[1], given[2]
			thresholds := arg.Have(
				"T is past the schedule, past 3 and past p + 7",
				"T₁ ≤ T ∧ 3 ≤ T ∧ p + 7 ≤ T",
				ByArith(past))
			asked := arg.Conjuncts(
				GroupPremises(thresholds, scaleAt, schedule.At(A, T, n, L, N, D)),
				"the reserve",
				"the initial records fit the first width",
				"the basic bound",
				"the buffer",
				"the depth",
				"the label overhead",
				"the patch width",
				"the gate's charges fit B(1)",
				"twice (K + 1) times the last width, plus 3, fits B(t + 100)",
				"the last cap")
			reserve, initial, basic, buffer, depth := asked[0], asked[1], asked[2], asked[3], asked[4]
			overhead, patch, dimension, lastWidth, lastCap := asked[5], asked[6], asked[7], asked[8], asked[9]
			scale := arg.Have(
				"the scale N = 2^L is positive",
				"0 < N",
				ByArith(scaleAt, diagonal_scale.DiagonalScaleAtDef.At(A, T, n, L, N, D)))
			five := arg.Have(
				"B(1) is at least 5",
				"5 ≤ diag_budget(T, 1)",
				ByArith(thresholds, dimension))
			start := arg.Conjuncts(
				GroupPremises(shrinkDef, five, At(shrink, α, p, T)),
				"the first area holds five times B(p)",
				"and so does α^T, the factor of the first quota")
			firstArea, firstQuota := start[0], start[1]
			area := arg.Have(
				"the last area fits the width of the records",
				"«area»(T, p, T) ≤ 2 ^ diag_budget(T, t + 100)",
				By(thresholds, At(lastArea, p, t, T)))
			stages := arg.Have(
				"every round m ≤ T has a gate and kits at its stage",
				Statement{
					Binders: "∀m:num.",
					Hypotheses: []string{
						"m ≤ T",
					},
					Conclusion: "∃G:disk_gate. ∃Φ:(num → disk_slab_kit). " +
						"    disk_stage(α, K, T, N, D, p, z, t, I, s, F, m, G, Φ)",
				},
				Derive(func(b *Argument) {
					b.Induct("m")
					b.Base(
						"round 0: the initial kits of the batch",
						func(c *Argument) {
							c.Assume()
							c.Show(
								"the initial stage",
								By(batch, initial, firstArea, firstQuota, At(InitialStage, α, K, p, z, t, T, N, D, I, s, F)))
						})
					b.Step(
						"a round before the last gives the next stage",
						func(c *Argument, ih Fact) {
							c.Do(Simp(Fwd(nat_arith.Add1)))
							within := c.Assume()
							m := c.TermAs[Nat]("m")
							early := c.Have(
								"round m is before the last",
								"m < T ∧ m ≤ T",
								ByArith(within))
							reached := c.Have(
								"so it has a gate and kits at its stage",
								"∃G:disk_gate. ∃Φ:(num → disk_slab_kit). disk_stage(α, K, T, N, D, p, z, t, I, s, F, m, G, Φ)",
								By(early, ih))
							G, Φ, stage := c.Unpack2(reached, "G", "Φ")
							c.Show(
								"the round step at round m",
								By(
									step.At(E, p, z, t, T, N, D, m, I, s, F, G, Φ),
									early,
									scale,
									separator,
									reserve,
									basic,
									buffer,
									depth,
									overhead,
									patch,
									stage))
						})
				}))
			last := arg.Have(
				"T is a round, the shrink is positive and there are at least two rounds",
				"T ≤ T ∧ 0 < α ∧ 2 ≤ T",
				ByArith(two, thresholds))
			final := arg.Have(
				"the last round has a gate and kits at its stage",
				"∃G:disk_gate. ∃Φ:(num → disk_slab_kit). disk_stage(α, K, T, N, D, p, z, t, I, s, F, T, G, Φ)",
				By(last, stages.At(T)))
			G, Φ, stage := arg.Unpack2(final, "G", "Φ")
			arg.Show(
				"the stage of the last round is trimmed at the widths B(t + 100) and B(1)",
				By(
					At(
						CompressionTrim,
						α, K, T, N, D, p, z, t,
						arg.TermAs[Nat]("diag_budget(T, t + 100)"),
						arg.TermAs[Nat]("diag_budget(T, 1)"),
						I, s, F, G, Φ),
					last,
					lastWidth,
					lastCap,
					area,
					dimension,
					stage))
		})
	}),
})}
