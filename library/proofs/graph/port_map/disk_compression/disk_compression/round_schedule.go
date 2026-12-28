package disk_compression

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/diagonal_scale"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/real/real_pow"
	"github.com/euc-ai/xugo/library/registry"
)

// RoundSchedule — the schedule of the compression at a round before the last: let the scale meet
// the six inequalities at the extreme round of each quantity — the reserve at the first budget
// B(1), the basic bound and the patch width at the first width B(t + 1), the buffer at the last
// width against the first cap B(t + 50), the depth at the last width and the first quota
// α^T·N·B(z)·B(1), and the label overhead at the last area, cap and dimension against the first
// width. Then every round m before the last meets them at its own width, cap, area and quota,
// with the gate dimension d + 1 for d at most 4m; the width, the cap and the area of the
// next round are 16384, K + 2 and 36 times those of round m; the quota of round m is α times the
// next one, which is positive; and the errors 2^(-Q) and 2^(-2Q) at the quota Q of round m sum to
// at most 2^(-Q') at the next quota Q'.
var RoundSchedule = roundScheduleThm{family.Add(registry.ProofEntry{
	Name: "RoundSchedule",
	Key:  "prop_162548fd35f363",
	Reading: "The constants are RoundStep's: «width», «cap», «area» and «quota» at " +
		"a round, the buffer, the depth and the label overhead of the round parameters " +
		"α, K, M and E. The six inequalities assumed are RoundStep's schedule " +
		"hypotheses, CompressionSchedule's conjuncts at a = α, e = E and w₀ = W.",
	Build: family.Sections(Statement{
		Binders: "∀α K M E p z t T N D W m d:num.",
		Hypotheses: []string{
			"m < T",
			"d ≤ 4 * m",
			"2 ≤ α",
			"0 < N",
			"4 * α * K ≤ diag_budget(T, 1)",
			"36 * K ≤ diag_budget(T, t + 1)",
			"«buffer»(α, K, M, «width»(T, t, T)) ≤ diag_budget(T, t + 50)",
			"«depth»(α, K, M, «width»(T, t, T), α ^ T * (N * diag_budget(T, z) * diag_budget(T, 1))) ≤ D",
			"«overhead»(K, E, «area»(T, p, T), «cap»(K, T, t, T), 1 + 4 * T) ≤ 2 ^ diag_budget(T, t + 1)",
			"W ≤ 2 * diag_budget(T, t + 1)",
		},
		Conclusion: "4 * α * K * (N * diag_budget(T, z)) ≤ «quota»(α, T, N, z, m) ∧ " +
			"36 * K ≤ «width»(T, t, m) ∧ " +
			"«buffer»(α, K, M, «width»(T, t, m)) ≤ «cap»(K, T, t, m) ∧ " +
			"«depth»(α, K, M, «width»(T, t, m), «quota»(α, T, N, z, m)) ≤ D ∧ " +
			"«overhead»(K, E, «area»(T, p, m), «cap»(K, T, t, m), d + 1) ≤ 2 ^ «width»(T, t, m) ∧ " +
			"W ≤ 2 * «width»(T, t, m) ∧ " +
			"«width»(T, t, m + 1) = 16384 * «width»(T, t, m) ∧ " +
			"«cap»(K, T, t, m + 1) = (K + 2) * «cap»(K, T, t, m) ∧ " +
			"«area»(T, p, m + 1) = 36 * «area»(T, p, m) ∧ " +
			"«quota»(α, T, N, z, m) = α * «quota»(α, T, N, z, m + 1) ∧ " +
			"0 < «quota»(α, T, N, z, m + 1) ∧ " +
			"&1 / &2 ^ «quota»(α, T, N, z, m) + &1 / &2 ^ (2 * «quota»(α, T, N, z, m)) ≤ " +
			"&1 / &2 ^ «quota»(α, T, N, z, m + 1)",
	}, func(ctx *Script, headline string) *GoalStackNode {
		// The grade (ℓ·(4ℓ)⁴ + 2)^K that the overhead takes of a label count ℓ grows with ℓ.
		grade := ctx.Lemma(Statement{
			Binders: "∀a b K:num.",
			Hypotheses: []string{
				"a ≤ b",
			},
			Conclusion: "(a * (a * 4) ^ 4 + 2) ^ K ≤ (b * (b * 4) ^ 4 + 2) ^ K",
		}, func(arg *Argument, a, b, K *Expr[Nat], below Fact) {
			fourfold := arg.Have(
				"four times the smaller count is at most four times the larger",
				"a * 4 ≤ b * 4",
				ByArith(below))
			fourth := arg.Have(
				"and so are their fourth powers",
				"(a * 4) ^ 4 ≤ (b * 4) ^ 4",
				By(
					fourfold,
					nat_order.PowBaseMonotone.At(
						arg.TermAs[Nat]("a * 4"), arg.TermAs[Nat]("b * 4"), arg.TermAs[Nat]("4"))))
			product := arg.Have(
				"the products with the counts compare factor by factor",
				"a * (a * 4) ^ 4 ≤ b * (b * 4) ^ 4",
				By(
					below,
					fourth,
					nat_order.LessEqMul2.At(
						a, b, arg.TermAs[Nat]("(a * 4) ^ 4"), arg.TermAs[Nat]("(b * 4) ^ 4"))))
			base := arg.Have(
				"so the bases of the two grades compare",
				"a * (a * 4) ^ 4 + 2 ≤ b * (b * 4) ^ 4 + 2",
				ByArith(product))
			arg.Show(
				"and a power grows with its base",
				By(
					base,
					nat_order.PowBaseMonotone.At(
						arg.TermAs[Nat]("a * (a * 4) ^ 4 + 2"), arg.TermAs[Nat]("b * (b * 4) ^ 4 + 2"), K)))
		})

		// The label overhead grows with the area, the charge cap and the dimension.
		overheadMonotone := ctx.Lemma(Statement{
			Binders: "∀K E x y Z Y d k:num.",
			Hypotheses: []string{
				"x ≤ y",
				"Z ≤ Y",
				"d ≤ k",
			},
			Conclusion: "«overhead»(K, E, x, Z, d) ≤ «overhead»(K, E, y, Y, k)",
		}, func(arg *Argument, K, E, x, y, Z, Y, d, k *Expr[Nat], area, cap, dimension Fact) {
			bases := arg.Have(
				"the bases of the factors of a label count compare",
				"x + 1 ≤ y + 1 ∧ x + x + 2 ≤ y + y + 2 ∧ x + 2 ≤ y + 2 ∧ 2 * Z + 1 ≤ 2 * Y + 1",
				ByArith(area, cap))
			capBase := arg.Have(
				"the charges of d coordinates within the smaller cap are at most those within the larger",
				"(2 * Z + 1) ^ d ≤ (2 * Y + 1) ^ d",
				By(
					bases,
					nat_order.PowBaseMonotone.At(arg.TermAs[Nat]("2 * Z + 1"), arg.TermAs[Nat]("2 * Y + 1"), d)))
			capExponent := arg.Have(
				"which grow with the number of coordinates",
				"(2 * Y + 1) ^ d ≤ (2 * Y + 1) ^ k",
				ByArith(dimension, nat_order.LessEqPow.At(arg.TermAs[Nat]("2 * Y + 1"), d, k)))
			charges := arg.Have(
				"so the charge words compare",
				"(2 * Z + 1) ^ d ≤ (2 * Y + 1) ^ k",
				ByArith(capBase, capExponent))
			profile := arg.Have(
				"and with them the profiles",
				"(x + 1) * (2 * ((K + 1) * (2 * Z + 1) ^ d)) ≤ (y + 1) * (2 * ((K + 1) * (2 * Y + 1) ^ k))",
				ByArith(bases, charges))
			names := arg.Have(
				"the panel labels and the separator labels compare",
				"(x + x + 2) ^ 1000 ≤ (y + y + 2) ^ 1000 ∧ (x + 2) ^ E ≤ (y + 2) ^ E",
				By(
					bases,
					nat_order.PowBaseMonotone.At(
						arg.TermAs[Nat]("x + x + 2"), arg.TermAs[Nat]("y + y + 2"), arg.TermAs[Nat]("1000")),
					nat_order.PowBaseMonotone.At(arg.TermAs[Nat]("x + 2"), arg.TermAs[Nat]("y + 2"), E)))
			certificates := arg.Have(
				"so the pairs of certificate labels compare",
				"(x + x + 2) ^ 1000 * (x + 2) ^ E ≤ (y + y + 2) ^ 1000 * (y + 2) ^ E",
				By(
					names,
					nat_order.LessEqMul2.At(
						arg.TermAs[Nat]("(x + x + 2) ^ 1000"),
						arg.TermAs[Nat]("(y + y + 2) ^ 1000"),
						arg.TermAs[Nat]("(x + 2) ^ E"),
						arg.TermAs[Nat]("(y + 2) ^ E"))))
			label := arg.Have(
				"the label count is the product of the profiles and the certificate labels",
				"«label»(K, E, x, Z, d) ≤ «label»(K, E, y, Y, k)",
				By(
					profile,
					certificates,
					nat_order.LessEqMul2.At(
						arg.TermAs[Nat]("(x + 1) * (2 * ((K + 1) * (2 * Z + 1) ^ d))"),
						arg.TermAs[Nat]("(y + 1) * (2 * ((K + 1) * (2 * Y + 1) ^ k))"),
						arg.TermAs[Nat]("(x + x + 2) ^ 1000 * (x + 2) ^ E"),
						arg.TermAs[Nat]("(y + y + 2) ^ 1000 * (y + 2) ^ E"))))
			arg.Show(
				"and the overhead is the grade of the label count",
				By(
					label,
					At(grade, arg.TermAs[Nat]("«label»(K, E, x, Z, d)"), arg.TermAs[Nat]("«label»(K, E, y, Y, k)"), K)))
		})

		// The errors of a round: with Q = α·P, α at least 2 and P positive, 2^(-Q) and 2^(-2Q) are
		// each at most half of 2^(-P).
		errorSum := ctx.Lemma(Statement{
			Binders: "∀α Q P:num.",
			Hypotheses: []string{
				"2 ≤ α",
				"0 < P",
				"Q = α * P",
			},
			Conclusion: "&1 / &2 ^ Q + &1 / &2 ^ (2 * Q) ≤ &1 / &2 ^ P",
		}, func(arg *Argument, α, Q, P *Expr[Nat], shrink, positive, step Fact) {
			two := arg.TermAs[Real]("&2")
			exponents := arg.Have(
				"Q is at least 2P, so at least P + 1, and at most 2Q",
				"P + 1 ≤ Q ∧ Q ≤ 2 * Q",
				ByArith(shrink, positive, step))
			ordered := arg.Have(
				"so the powers of two are ordered",
				"&2 ^ (P + 1) ≤ &2 ^ Q ∧ &2 ^ Q ≤ &2 ^ (2 * Q)",
				ByArith(
					exponents,
					At(real_pow.PowMonoExp, two, arg.TermAs[Nat]("P + 1"), Q),
					At(real_pow.PowMonoExp, two, Q, arg.TermAs[Nat]("2 * Q"))))
			powers := arg.Have(
				"2^(P + 1) is twice 2^P, and the three powers are positive",
				"&2 ^ (P + 1) = &2 * &2 ^ P ∧ &0 < &2 ^ P ∧ &0 < &2 ^ Q ∧ &0 < &2 ^ (2 * Q)",
				ByArith(
					At(real_pow.PowAdd, two, P, arg.TermAs[Nat]("1")),
					At(real_pow.PowPos, two, P),
					At(real_pow.PowPos, two, Q),
					At(real_pow.PowPos, two, arg.TermAs[Nat]("2 * Q"))))
			second := arg.Have(
				"the second error is at most the first",
				"&1 / &2 ^ (2 * Q) ≤ &1 / &2 ^ Q",
				ByArith(ordered, powers))
			first := arg.Have(
				"and twice the first is at most 2^(-P)",
				"&2 / &2 ^ Q ≤ &1 / &2 ^ P",
				ByArith(ordered, powers))
			arg.Show(
				"so the two errors sum to at most 2^(-P)",
				ByArith(first, second, powers))
		})

		return ctx.Theorem(headline, func(
			arg *Argument,
			α, K, M, E, p, z, t, T, N, D, W, m, d *Expr[Nat],
			round, dimension, shrink, scale, reserve, basic, buffer, depth, labels, patch Fact,
		) {
			one := arg.TermAs[Nat]("1")
			budgets := arg.Have(
				"a budget is a power of two, so positive",
				"0 < diag_budget(T, z) ∧ "+
					"0 < diag_budget(T, 1) ∧ "+
					"0 < diag_budget(T, t + 1) ∧ "+
					"0 < diag_budget(T, t + 50) ∧ "+
					"0 < diag_budget(T, p + 1)",
				ByArith(
					diagonal_scale.DiagBudgetDef.At(T, z),
					diagonal_scale.DiagBudgetDef.At(T, one),
					diagonal_scale.DiagBudgetDef.At(T, arg.TermAs[Nat]("t + 1")),
					diagonal_scale.DiagBudgetDef.At(T, arg.TermAs[Nat]("t + 50")),
					diagonal_scale.DiagBudgetDef.At(T, arg.TermAs[Nat]("p + 1"))))
			powers := arg.Have(
				"a power of a positive base grows with its exponent, and m and T − m are at most T",
				"16384 ^ m ≤ 16384 ^ T ∧ 36 ^ m ≤ 36 ^ T ∧ (K + 2) ^ m ≤ (K + 2) ^ T ∧ α ^ (T - m) ≤ α ^ T",
				ByArith(
					round,
					shrink,
					nat_order.LessEqPow.At(arg.TermAs[Nat]("16384"), m, T),
					nat_order.LessEqPow.At(arg.TermAs[Nat]("36"), m, T),
					nat_order.LessEqPow.At(arg.TermAs[Nat]("K + 2"), m, T),
					nat_order.LessEqPow.At(α, arg.TermAs[Nat]("T - m"), T)))
			positive := arg.Have(
				"and the powers at round m are positive",
				"0 < 16384 ^ m ∧ 0 < 36 ^ m ∧ 0 < (K + 2) ^ m ∧ 0 < α ^ (T - m) ∧ 0 < α ^ (T - (m + 1))",
				ByArith(shrink))
			widths := arg.Have(
				"so the width, the area and the cap at round m lie between their first and their last values",
				"diag_budget(T, t + 1) ≤ «width»(T, t, m) ∧ "+
					"«width»(T, t, m) ≤ «width»(T, t, T) ∧ "+
					"«area»(T, p, m) ≤ «area»(T, p, T) ∧ "+
					"«cap»(K, T, t, m) ≤ «cap»(K, T, t, T) ∧ "+
					"diag_budget(T, t + 50) ≤ «cap»(K, T, t, m)",
				ByArith(powers, positive, budgets))
			quotaBound := arg.Have(
				"and the quota at round m is at most the first quota",
				"«quota»(α, T, N, z, m) ≤ α ^ T * (N * diag_budget(T, z) * diag_budget(T, 1))",
				ByArith(powers))
			grow := arg.Have(
				"one more round multiplies the width by 16384, the cap by K + 2 and the area by 36",
				"«width»(T, t, m + 1) = 16384 * «width»(T, t, m) ∧ "+
					"«cap»(K, T, t, m + 1) = (K + 2) * «cap»(K, T, t, m) ∧ "+
					"«area»(T, p, m + 1) = 36 * «area»(T, p, m)",
				ByArith(
					nat_arith.PowAdd.At(arg.TermAs[Nat]("16384"), m, one),
					nat_arith.PowAdd.At(arg.TermAs[Nat]("K + 2"), m, one),
					nat_arith.PowAdd.At(arg.TermAs[Nat]("36"), m, one)))
			successor := arg.Have(
				"T − m is one more than T − (m + 1), as m is below T",
				"T - m = suc(T - (m + 1))",
				ByArith(round))
			powerStep := arg.Have(
				"so the shrink power at round m is α times the next one",
				"α ^ (T - m) = α * α ^ (T - (m + 1))",
				By(successor, nat_arith.NatPow))
			quotaStep := arg.Have(
				"and the quota of round m is α times the next quota",
				"«quota»(α, T, N, z, m) = α * «quota»(α, T, N, z, m + 1)",
				By(
					powerStep,
					nat_arith.MulAssoc.At(
						α,
						arg.TermAs[Nat]("α ^ (T - (m + 1))"),
						arg.TermAs[Nat]("N * diag_budget(T, z) * diag_budget(T, 1)"))))
			quotaPositive := arg.Have(
				"the next quota is a product of positive numbers",
				"0 < «quota»(α, T, N, z, m + 1)",
				ByArith(positive, scale, budgets))
			reserved := arg.Have(
				"the reserve 4αK is at most B(1), times the terminal budget",
				"4 * α * K * (N * diag_budget(T, z)) ≤ diag_budget(T, 1) * (N * diag_budget(T, z))",
				ByArith(reserve))
			within := arg.Have(
				"which the quota holds at least once",
				"diag_budget(T, 1) * (N * diag_budget(T, z)) ≤ «quota»(α, T, N, z, m)",
				ByArith(positive))
			reserveHere := arg.Have(
				"so the reserve of the terminal budget fits the quota of round m",
				"4 * α * K * (N * diag_budget(T, z)) ≤ «quota»(α, T, N, z, m)",
				ByArith(reserved, within))
			basicHere := arg.Have(
				"the basic bound and the patch width fit the width of round m, which is at least the first",
				"36 * K ≤ «width»(T, t, m) ∧ W ≤ 2 * «width»(T, t, m)",
				ByArith(basic, patch, widths))
			bufferHere := arg.Have(
				"the buffer grows with the width, and the cap of round m is at least the first",
				"«buffer»(α, K, M, «width»(T, t, m)) ≤ «cap»(K, T, t, m)",
				ByArith(buffer, widths))
			depthHere := arg.Have(
				"the depth grows with the width and with the quota",
				"«depth»(α, K, M, «width»(T, t, m), «quota»(α, T, N, z, m)) ≤ D",
				ByArith(depth, widths, quotaBound))
			dimensionHere := arg.Have(
				"the dimension d + 1 is at most the last dimension",
				"d + 1 ≤ 1 + 4 * T",
				ByArith(dimension, round))
			overheadHere := arg.Have(
				"so the label overhead at round m is at most the last",
				"«overhead»(K, E, «area»(T, p, m), «cap»(K, T, t, m), d + 1) ≤ "+
					"«overhead»(K, E, «area»(T, p, T), «cap»(K, T, t, T), 1 + 4 * T)",
				By(
					widths,
					dimensionHere,
					At(
						overheadMonotone,
						K,
						E,
						arg.TermAs[Nat]("«area»(T, p, m)"),
						arg.TermAs[Nat]("«area»(T, p, T)"),
						arg.TermAs[Nat]("«cap»(K, T, t, m)"),
						arg.TermAs[Nat]("«cap»(K, T, t, T)"),
						arg.TermAs[Nat]("d + 1"),
						arg.TermAs[Nat]("1 + 4 * T"))))
			exponentHere := arg.Have(
				"and 2 to the first width is at most 2 to the width of round m",
				"2 ^ diag_budget(T, t + 1) ≤ 2 ^ «width»(T, t, m)",
				By(
					widths,
					nat_order.PowTwoMonotone.At(
						arg.TermAs[Nat]("diag_budget(T, t + 1)"), arg.TermAs[Nat]("«width»(T, t, m)"))))
			labelsHere := arg.Have(
				"so the label overhead of round m fits its width",
				"«overhead»(K, E, «area»(T, p, m), «cap»(K, T, t, m), d + 1) ≤ 2 ^ «width»(T, t, m)",
				By(overheadHere, labels, exponentHere, nat_order.LessEqTrans))
			errors := arg.Have(
				"the errors at the quota of round m sum to at most the error at the next quota",
				"&1 / &2 ^ «quota»(α, T, N, z, m) + &1 / &2 ^ (2 * «quota»(α, T, N, z, m)) ≤ "+
					"&1 / &2 ^ «quota»(α, T, N, z, m + 1)",
				By(
					shrink,
					quotaPositive,
					quotaStep,
					At(
						errorSum,
						α,
						arg.TermAs[Nat]("«quota»(α, T, N, z, m)"),
						arg.TermAs[Nat]("«quota»(α, T, N, z, m + 1)"))))
			arg.Show(
				"these are the claims of the schedule at round m",
				By(
					reserveHere,
					basicHere,
					bufferHere,
					depthHere,
					labelsHere,
					grow,
					quotaStep,
					quotaPositive,
					errors))
		})
	}),
})}
