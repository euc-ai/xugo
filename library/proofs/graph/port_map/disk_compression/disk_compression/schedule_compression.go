package disk_compression

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/diagonal_scale"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/registry"
)

// CompressionSchedule — the round schedule of the compression fits its scale: for round
// parameters a, K, M, a label exponent e, slab, terminal and width indices p, z, t and a patch
// threshold w₀, every scale far enough out meets each inequality the rounds ask of it — the
// reserve, the initial kit, the basic bound, the buffer, the depth, the label overhead, the patch
// width, the dimensions, twice (K + 1) times the final width, and the final cap. Every quantity
// is a fixed tower in T: bounds 2^(T^d) are closed under sums, products and powers, which puts
// the label overhead below 2^(T^101) and the depth budget, its factor N aside, below 2^(T^15),
// while the scale gives T^1000 < 2^T.
var CompressionSchedule = compressionScheduleThm{family.Add(registry.ProofEntry{
	Name: "CompressionSchedule",
	Key:  "prop_1b71e83693c59a0",
	Reading: "The constants are those of the round parameters: q = 4a(K + 1), the density " +
		"2·144aK·q^K, the factor cost «factor»(K), the windows «low»(a, K, M) and «high»(a, K, M), " +
		"with the patch width 2w at width w; width, area and cap are the schedule's values after T " +
		"rounds. A slab's initial kit has at most (K + s)(2^w + 2)^4 records at K = B(p) and w = " +
		"B(t), where s ≤ 4B(p), the terminals being open darts of at most B(p) vertices: these " +
		"5B(p)(2^B(t) + 2)^4 records fit the first width B(t + 1), and the area starts at B(p + 1), " +
		"past the K + s records a first configuration takes. The factor cost covers a contraction of " +
		"at most 36K tables bounded by 2^(«wide»(K)·2w) over the labels below it, at most " +
		"2^(180K·«wide»(K)·2w). A full record over a record of heat h is a labelling of its four " +
		"ports below 2^(1000(h + 1)·2w), so a round multiplies the width by at most 6 + 8000 ≤ 2^14. " +
		"The shrink a = 2^(p + 1) is not assumed, as no inequality needs it. The threshold grows with " +
		"every parameter through «buffer»(a, K, M, 1) and «low»(a, K, M); the scale's far exponent A " +
		"≥ 10^5000 gives T^1000 < 2^T, which every doubly exponential bound is closed against.",
	Build: family.Sections(Statement{
		Binders: "∀a K M e p z t w₀:num.",
		Conclusion: "∃T₀:num. ∀A T n L N D:num. " +
			"    T₀ ≤ T ∧ diagonal_scale_at(A, T, n, L, N, D) ⇒ " +
			"    4 * a * K ≤ diag_budget(T, 1) ∧ " +
			"    5 * diag_budget(T, p) * (2 ^ diag_budget(T, t) + 2) ^ 4 ≤ 2 ^ diag_budget(T, t + 1) ∧ " +
			"    36 * K ≤ diag_budget(T, t + 1) ∧ " +
			"    «buffer»(a, K, M, «width»(T, t, T)) ≤ diag_budget(T, t + 50) ∧ " +
			"    «depth»(a, K, M, «width»(T, t, T), a ^ T * (N * diag_budget(T, z) * diag_budget(T, 1))) ≤ " +
			"    D ∧ " +
			"    «overhead»(K, e, «area»(T, p, T), «cap»(K, T, t, T), 1 + 4 * T) ≤ " +
			"    2 ^ diag_budget(T, t + 1) ∧ " +
			"    w₀ ≤ 2 * diag_budget(T, t + 1) ∧ " +
			"    1 + 4 * T ≤ diag_budget(T, 1) ∧ " +
			"    2 * ((K + 1) * «width»(T, t, T)) + 3 ≤ diag_budget(T, t + 100) ∧ " +
			"    «cap»(K, T, t, T) ≤ 2 ^ diag_budget(T, 1)",
	}, func(ctx *Script, headline string) *GoalStackNode {
		// The label overhead at the final area, cap and dimension: each layer of its formula
		// raises the degree d of a bound 2^(T^d), from 5 at the area and the cap to 101.
		labelOverhead := ctx.Lemma(Statement{
			Binders: "∀K e p t T:num.",
			Hypotheses: []string{
				"1000 ≤ T",
				"K + 2 ≤ T",
				"e ≤ T",
				"p + 1 ≤ T",
				"t + 50 ≤ T",
			},
			Conclusion: "«cap»(K, T, t, T) ≤ 2 ^ T ^ 5 ∧ " +
				"«overhead»(K, e, «area»(T, p, T), «cap»(K, T, t, T), 1 + 4 * T) ≤ 2 ^ T ^ 101",
		}, func(a *Argument, K, e, p, t, T *Expr[Nat], large, capBase, labelExponent, slab, capIndex Fact) {
			degrees := a.Have(
				"the exponents of the overhead are at most T, and its dimension at most T²",
				"2 ≤ T ∧ T ≤ T ^ 1 ∧ 1000 ≤ T ^ 1 ∧ e ≤ T ^ 1 ∧ K ≤ T ^ 1 ∧ 4 ≤ T ^ 1 ∧ 1 + 4 * T ≤ T ^ 2",
				ByArith(large, capBase, labelExponent, nat_order.LessEqMulMono.At(T, a.TermAs[Nat]("5"), T)))
			constants := a.Have(
				"the constant factors of the overhead are below 2^T",
				"1 ≤ 2 ^ T ^ 1 ∧ "+
					"2 ≤ 2 ^ T ^ 1 ∧ "+
					"4 ≤ 2 ^ T ^ 1 ∧ "+
					"36 ≤ 2 ^ T ^ 1 ∧ "+
					"K + 1 ≤ 2 ^ T ^ 1 ∧ "+
					"K + 2 ≤ 2 ^ T ^ 1",
				ByArith(large, capBase, nat_order.LessThanPowTwoSelf.At(T)))
			base := a.Have(
				"the area and the cap are powers to the T times budgets of index at most T, so of degree 5",
				"«area»(T, p, T) ≤ 2 ^ T ^ 5 ∧ «cap»(K, T, t, T) ≤ 2 ^ T ^ 5",
				By(
					degrees,
					constants,
					slab,
					capIndex,
					At(
						nat_order.DoublyExponentialPower,
						T,
						a.TermAs[Nat]("1"),
						a.TermAs[Nat]("1"),
						a.TermAs[Nat]("36"),
						T),
					At(diagonal_scale.DiagBudgetDoublyExponential, T, a.TermAs[Nat]("p + 1")),
					At(
						nat_order.DoublyExponentialProduct,
						T,
						a.TermAs[Nat]("2"),
						a.TermAs[Nat]("2"),
						a.TermAs[Nat]("36 ^ T"),
						a.TermAs[Nat]("diag_budget(T, p + 1)")),
					At(
						nat_order.DoublyExponentialPower,
						T,
						a.TermAs[Nat]("1"),
						a.TermAs[Nat]("1"),
						a.TermAs[Nat]("K + 2"),
						T),
					At(diagonal_scale.DiagBudgetDoublyExponential, T, a.TermAs[Nat]("t + 50")),
					At(
						nat_order.DoublyExponentialProduct,
						T,
						a.TermAs[Nat]("2"),
						a.TermAs[Nat]("2"),
						a.TermAs[Nat]("(K + 2) ^ T"),
						a.TermAs[Nat]("diag_budget(T, t + 50)"))))
			profile := a.Have(
				"the profile is of degree 23: the cap raised to the dimension is of degree 11",
				"(«area»(T, p, T) + 1) * (2 * ((K + 1) * (2 * «cap»(K, T, t, T) + 1) ^ (1 + 4 * T))) ≤ 2 ^ T ^ 23",
				By(
					degrees,
					constants,
					base,
					At(
						nat_order.DoublyExponentialProduct,
						T,
						a.TermAs[Nat]("1"),
						a.TermAs[Nat]("5"),
						a.TermAs[Nat]("2"),
						a.TermAs[Nat]("«cap»(K, T, t, T)")),
					At(
						nat_order.DoublyExponentialSum,
						T,
						a.TermAs[Nat]("7"),
						a.TermAs[Nat]("1"),
						a.TermAs[Nat]("2 * «cap»(K, T, t, T)"),
						a.TermAs[Nat]("1")),
					At(
						nat_order.DoublyExponentialPower,
						T,
						a.TermAs[Nat]("9"),
						a.TermAs[Nat]("2"),
						a.TermAs[Nat]("2 * «cap»(K, T, t, T) + 1"),
						a.TermAs[Nat]("1 + 4 * T")),
					At(
						nat_order.DoublyExponentialProduct,
						T,
						a.TermAs[Nat]("1"),
						a.TermAs[Nat]("11"),
						a.TermAs[Nat]("K + 1"),
						a.TermAs[Nat]("(2 * «cap»(K, T, t, T) + 1) ^ (1 + 4 * T)")),
					At(
						nat_order.DoublyExponentialProduct,
						T,
						a.TermAs[Nat]("1"),
						a.TermAs[Nat]("13"),
						a.TermAs[Nat]("2"),
						a.TermAs[Nat]("(K + 1) * (2 * «cap»(K, T, t, T) + 1) ^ (1 + 4 * T)")),
					At(
						nat_order.DoublyExponentialSum,
						T,
						a.TermAs[Nat]("5"),
						a.TermAs[Nat]("1"),
						a.TermAs[Nat]("«area»(T, p, T)"),
						a.TermAs[Nat]("1")),
					At(
						nat_order.DoublyExponentialProduct,
						T,
						a.TermAs[Nat]("7"),
						a.TermAs[Nat]("15"),
						a.TermAs[Nat]("«area»(T, p, T) + 1"),
						a.TermAs[Nat]("2 * ((K + 1) * (2 * «cap»(K, T, t, T) + 1) ^ (1 + 4 * T))"))))
			certificate := a.Have(
				"the certificate factor is of degree 23: its two powers are of degrees 14 and 8",
				"(«area»(T, p, T) + «area»(T, p, T) + 2) ^ 1000 * («area»(T, p, T) + 2) ^ e ≤ 2 ^ T ^ 23",
				By(
					degrees,
					constants,
					base,
					At(
						nat_order.DoublyExponentialSum,
						T,
						a.TermAs[Nat]("5"),
						a.TermAs[Nat]("5"),
						a.TermAs[Nat]("«area»(T, p, T)"),
						a.TermAs[Nat]("«area»(T, p, T)")),
					At(
						nat_order.DoublyExponentialSum,
						T,
						a.TermAs[Nat]("11"),
						a.TermAs[Nat]("1"),
						a.TermAs[Nat]("«area»(T, p, T) + «area»(T, p, T)"),
						a.TermAs[Nat]("2")),
					At(
						nat_order.DoublyExponentialPower,
						T,
						a.TermAs[Nat]("13"),
						a.TermAs[Nat]("1"),
						a.TermAs[Nat]("«area»(T, p, T) + «area»(T, p, T) + 2"),
						a.TermAs[Nat]("1000")),
					At(
						nat_order.DoublyExponentialSum,
						T,
						a.TermAs[Nat]("5"),
						a.TermAs[Nat]("1"),
						a.TermAs[Nat]("«area»(T, p, T)"),
						a.TermAs[Nat]("2")),
					At(
						nat_order.DoublyExponentialPower,
						T,
						a.TermAs[Nat]("7"),
						a.TermAs[Nat]("1"),
						a.TermAs[Nat]("«area»(T, p, T) + 2"),
						e),
					At(
						nat_order.DoublyExponentialProduct,
						T,
						a.TermAs[Nat]("14"),
						a.TermAs[Nat]("8"),
						a.TermAs[Nat]("(«area»(T, p, T) + «area»(T, p, T) + 2) ^ 1000"),
						a.TermAs[Nat]("(«area»(T, p, T) + 2) ^ e"))))
			a.Show(
				"the label is of degree 47, and the overhead built from it of degree 101",
				By(
					degrees,
					constants,
					base,
					profile,
					certificate,
					At(
						nat_order.DoublyExponentialProduct,
						T,
						a.TermAs[Nat]("23"),
						a.TermAs[Nat]("23"),
						a.TermAs[Nat](
							"(«area»(T, p, T) + 1) * (2 * ((K + 1) * (2 * «cap»(K, T, t, T) + 1) ^ (1 + 4 * T)))"),
						a.TermAs[Nat]("(«area»(T, p, T) + «area»(T, p, T) + 2) ^ 1000 * («area»(T, p, T) + 2) ^ e")),
					At(
						nat_order.DoublyExponentialProduct,
						T,
						a.TermAs[Nat]("47"),
						a.TermAs[Nat]("1"),
						a.TermAs[Nat]("«label»(K, e, «area»(T, p, T), «cap»(K, T, t, T), 1 + 4 * T)"),
						a.TermAs[Nat]("4")),
					At(
						nat_order.DoublyExponentialPower,
						T,
						a.TermAs[Nat]("49"),
						a.TermAs[Nat]("1"),
						a.TermAs[Nat]("«label»(K, e, «area»(T, p, T), «cap»(K, T, t, T), 1 + 4 * T) * 4"),
						a.TermAs[Nat]("4")),
					At(
						nat_order.DoublyExponentialProduct,
						T,
						a.TermAs[Nat]("47"),
						a.TermAs[Nat]("50"),
						a.TermAs[Nat]("«label»(K, e, «area»(T, p, T), «cap»(K, T, t, T), 1 + 4 * T)"),
						a.TermAs[Nat]("(«label»(K, e, «area»(T, p, T), «cap»(K, T, t, T), 1 + 4 * T) * 4) ^ 4")),
					At(
						nat_order.DoublyExponentialSum,
						T,
						a.TermAs[Nat]("98"),
						a.TermAs[Nat]("1"),
						a.TermAs[Nat]("«label»(K, e, «area»(T, p, T), «cap»(K, T, t, T), 1 + 4 * T) * "+
							"(«label»(K, e, «area»(T, p, T), «cap»(K, T, t, T), 1 + 4 * T) * 4) ^ 4"),
						a.TermAs[Nat]("2")),
					At(
						nat_order.DoublyExponentialPower,
						T,
						a.TermAs[Nat]("100"),
						a.TermAs[Nat]("1"),
						a.TermAs[Nat]("«label»(K, e, «area»(T, p, T), «cap»(K, T, t, T), 1 + 4 * T) * "+
							"(«label»(K, e, «area»(T, p, T), «cap»(K, T, t, T), 1 + 4 * T) * 4) ^ 4 + "+
							"2"),
						K)))
		})
		// The depth budget at the final width, its factor N aside: the window and width factor is
		// of degree 6, the quota without the scale N of degree 8.
		depthBudget := ctx.Lemma(Statement{
			Binders: "∀a K M z t T:num.",
			Hypotheses: []string{
				"1000 ≤ T",
				"2 * «low»(a, K, M) ≤ T",
				"a ≤ T",
				"z ≤ T",
				"t + 15 ≤ T",
			},
			Conclusion: "«depth»(a, " +
				"    K, " +
				"    M, " +
				"    diag_budget(T, t + 15), " +
				"    a ^ T * (diag_budget(T, z) * diag_budget(T, 1))) ≤ " +
				"2 ^ T ^ 15",
		}, func(
			arg *Argument,
			a, K, M, z, t, T *Expr[Nat],
			large, window, shrink, terminal, widthIndex Fact,
		) {
			small := arg.Have(
				"T is at least 2, and the constants of the depth are below 2^T",
				"1 ≤ T ∧ 2 ≤ T ∧ T ≤ T ^ 1 ∧ 2 ≤ 2 ^ T ^ 1 ∧ 2 * «low»(a, K, M) ≤ 2 ^ T ^ 1 ∧ a ≤ 2 ^ T ^ 1",
				ByArith(large, window, shrink, nat_order.LessThanPowTwoSelf.At(T)))
			windowWidth := arg.Have(
				"the window times the patch width at B(t + 15) is of degree 6",
				"2 * «low»(a, K, M) * (2 * diag_budget(T, t + 15)) ≤ 2 ^ T ^ 6",
				ByArith(
					small,
					widthIndex,
					At(diagonal_scale.DiagBudgetDoublyExponential, T, arg.TermAs[Nat]("t + 15")),
					At(
						nat_order.DoublyExponentialProduct,
						T,
						arg.TermAs[Nat]("1"),
						arg.TermAs[Nat]("2"),
						arg.TermAs[Nat]("2"),
						arg.TermAs[Nat]("diag_budget(T, t + 15)")),
					At(
						nat_order.DoublyExponentialProduct,
						T,
						arg.TermAs[Nat]("1"),
						arg.TermAs[Nat]("4"),
						arg.TermAs[Nat]("2 * «low»(a, K, M)"),
						arg.TermAs[Nat]("2 * diag_budget(T, t + 15)"))))
			quota := arg.Have(
				"the quota without the scale N is of degree 8",
				"a ^ T * (diag_budget(T, z) * diag_budget(T, 1)) ≤ 2 ^ T ^ 8",
				ByArith(
					small,
					terminal,
					At(nat_order.DoublyExponentialPower, T, arg.TermAs[Nat]("1"), arg.TermAs[Nat]("1"), a, T),
					At(diagonal_scale.DiagBudgetDoublyExponential, T, z),
					At(diagonal_scale.DiagBudgetDoublyExponential, T, arg.TermAs[Nat]("1")),
					At(
						nat_order.DoublyExponentialProduct,
						T,
						arg.TermAs[Nat]("2"),
						arg.TermAs[Nat]("2"),
						arg.TermAs[Nat]("diag_budget(T, z)"),
						arg.TermAs[Nat]("diag_budget(T, 1)")),
					At(
						nat_order.DoublyExponentialProduct,
						T,
						arg.TermAs[Nat]("2"),
						arg.TermAs[Nat]("5"),
						arg.TermAs[Nat]("a ^ T"),
						arg.TermAs[Nat]("diag_budget(T, z) * diag_budget(T, 1)"))))
			arg.Show(
				"their product is of degree 15",
				By(
					small,
					windowWidth,
					quota,
					At(
						nat_order.DoublyExponentialProduct,
						T,
						arg.TermAs[Nat]("6"),
						arg.TermAs[Nat]("8"),
						arg.TermAs[Nat]("2 * «low»(a, K, M) * (2 * diag_budget(T, t + 15))"),
						arg.TermAs[Nat]("a ^ T * (diag_budget(T, z) * diag_budget(T, 1))"))))
		})
		return ctx.Theorem(headline, func(arg *Argument, a, K, M, e, p, z, t, w0 *Expr[Nat]) {
			arg.Take(
				arg.TermAs[Nat](
					"«buffer»(a, K, M, 1) + 2 * «low»(a, K, M) + 4 * a * K + 36 * K + a + e + p + z + t + w₀ + 100"))
			A := arg.FixAs[Nat]("A")
			T := arg.FixAs[Nat]("T")
			arg.FixAs[Nat]("n")
			L := arg.FixAs[Nat]("L")
			N := arg.FixAs[Nat]("N")
			arg.FixAs[Nat]("D")
			given := arg.Conjuncts(
				arg.Assume(),
				"T is past the threshold",
				"the scale at T")
			threshold, scaleAt := given[0], given[1]
			scale := arg.Conjuncts(
				arg.Unfolded(scaleAt, diagonal_scale.DiagonalScaleAtDef),
				"the far exponent A is at least 10^5000",
				"T exceeds A",
				"T^A is below B(1)",
				"n is the budget of index 10^1000",
				"L is the budget of index 10^6",
				"N is 2^L",
				"D is N²")
			farExponent, exceeds, tower := scale[0], scale[1], scale[2]
			lengthDef, scaleDef, depthDef := scale[4], scale[5], scale[6]
			growth := arg.Have(
				"T is past 1000, and T^1000 ≤ T^A is below 2^T",
				"1000 < T ∧ T ^ 1000 < 2 ^ T",
				ByArith(
					farExponent,
					exceeds,
					tower,
					nat_order.LessEqPow.At(arg.TermAs[Nat]("10"), arg.TermAs[Nat]("3"), arg.TermAs[Nat]("5000")),
					nat_order.LessEqPow.At(T, arg.TermAs[Nat]("1000"), A),
					diagonal_scale.DiagBudgetDef.At(T, arg.TermAs[Nat]("1"))))
			below := arg.Have(
				"T is below B(1), which is at most B(t + 1)",
				"T < diag_budget(T, 1) ∧ diag_budget(T, 1) ≤ diag_budget(T, t + 1)",
				ByArith(
					nat_order.LessThanPowTwoSelf.At(T),
					diagonal_scale.DiagBudgetDef.At(T, arg.TermAs[Nat]("1")),
					diagonal_scale.DiagBudgetDef.At(T, arg.TermAs[Nat]("t + 1")),
					nat_order.PowTwoMonotone.At(arg.TermAs[Nat]("1 * T"), arg.TermAs[Nat]("(t + 1) * T"))))
			linear := arg.Have(
				"the reserve, the basic bound and the patch threshold are below T, hence below the budgets",
				"4 * a * K ≤ diag_budget(T, 1) ∧ 36 * K ≤ diag_budget(T, t + 1) ∧ w₀ ≤ 2 * diag_budget(T, t + 1)",
				ByArith(threshold, below))
			square := arg.Have(
				"T² is below B(1)",
				"T * T < diag_budget(T, 1)",
				ByArith(
					growth,
					nat_order.LessEqPow.At(T, arg.TermAs[Nat]("2"), arg.TermAs[Nat]("1000")),
					diagonal_scale.DiagBudgetDef.At(T, arg.TermAs[Nat]("1"))))
			dimension := arg.Have(
				"the dimension 1 + 4T is at most T², hence below B(1)",
				"1 + 4 * T ≤ diag_budget(T, 1)",
				ByArith(growth, square, nat_order.LessEqMulMono.At(T, arg.TermAs[Nat]("5"), T)))
			slabIndex := arg.Have(
				"p·T + 11 is at most (p + 1)·T ≤ T², hence at most B(1)",
				"p * T + 11 ≤ diag_budget(T, 1)",
				ByArith(threshold, square, nat_order.LessEqMulMono.At(T, arg.TermAs[Nat]("p + 1"), T)))
			doubling := arg.Have(
				"B(t + 1) is B(t) · B(1)",
				"diag_budget(T, t + 1) = diag_budget(T, t) * diag_budget(T, 1)",
				By(
					diagonal_scale.DiagBudgetDef.At(T, t),
					diagonal_scale.DiagBudgetDef.At(T, arg.TermAs[Nat]("t + 1")),
					diagonal_scale.DiagBudgetDef.At(T, arg.TermAs[Nat]("1")),
					nat_arith.RightAddDistrib.At(t, arg.TermAs[Nat]("1"), T),
					nat_arith.PowAdd.At(arg.TermAs[Nat]("2"), arg.TermAs[Nat]("t * T"), arg.TermAs[Nat]("1 * T"))))
			exponent := arg.Have(
				"the exponent p·T + 3 + 4(B(t) + 1) is at most B(t) · (p·T + 11) ≤ B(t) · B(1)",
				"p * T + 3 + (diag_budget(T, t) + 1) * 4 ≤ diag_budget(T, t + 1)",
				ByArith(
					slabIndex,
					doubling,
					diagonal_scale.DiagBudgetDef.At(T, t),
					nat_order.PowPositive.At(arg.TermAs[Nat]("2"), arg.TermAs[Nat]("t * T")),
					nat_order.LessEqMulMono.At(
						arg.TermAs[Nat]("diag_budget(T, t)"),
						arg.TermAs[Nat]("p * T + 11"),
						arg.TermAs[Nat]("diag_budget(T, 1)")),
					nat_order.LessEqMulMono.At(
						arg.TermAs[Nat]("p * T"),
						arg.TermAs[Nat]("1"),
						arg.TermAs[Nat]("diag_budget(T, t)"))))
			doubled := arg.Have(
				"B(t) is positive, so 2^B(t) + 2 is at most twice 2^B(t)",
				"2 ^ diag_budget(T, t) + 2 ≤ 2 ^ (diag_budget(T, t) + 1)",
				ByArith(
					diagonal_scale.DiagBudgetDef.At(T, t),
					nat_order.PowPositive.At(arg.TermAs[Nat]("2"), arg.TermAs[Nat]("t * T")),
					nat_order.PowTwoMonotone.At(arg.TermAs[Nat]("1"), arg.TermAs[Nat]("diag_budget(T, t)")),
					nat_arith.PowAdd.At(
						arg.TermAs[Nat]("2"), arg.TermAs[Nat]("diag_budget(T, t)"), arg.TermAs[Nat]("1"))))
			labelling := arg.Have(
				"so the labellings of four ports, (2^B(t) + 2)^4, are at most 2^(4(B(t) + 1))",
				"(2 ^ diag_budget(T, t) + 2) ^ 4 ≤ 2 ^ ((diag_budget(T, t) + 1) * 4)",
				By(
					doubled,
					nat_order.PowBaseMonotone.At(
						arg.TermAs[Nat]("2 ^ diag_budget(T, t) + 2"),
						arg.TermAs[Nat]("2 ^ (diag_budget(T, t) + 1)"),
						arg.TermAs[Nat]("4")),
					nat_arith.PowPow.At(
						arg.TermAs[Nat]("2"), arg.TermAs[Nat]("diag_budget(T, t) + 1"), arg.TermAs[Nat]("4"))))
			vertices := arg.Have(
				"the vertices and terminals, 5 · B(p), are at most 8 · 2^(p·T) = 2^(p·T + 3)",
				"5 * diag_budget(T, p) ≤ 2 ^ (p * T + 3)",
				ByArith(
					diagonal_scale.DiagBudgetDef.At(T, p),
					nat_arith.PowAdd.At(arg.TermAs[Nat]("2"), arg.TermAs[Nat]("p * T"), arg.TermAs[Nat]("3"))))
			initial := arg.Have(
				"the initial records are at most 2^(p·T + 3) · 2^(4(B(t) + 1)), whose exponent is below B(t + 1)",
				"5 * diag_budget(T, p) * (2 ^ diag_budget(T, t) + 2) ^ 4 ≤ 2 ^ diag_budget(T, t + 1)",
				By(
					vertices,
					labelling,
					exponent,
					nat_order.LessEqMul2.At(
						arg.TermAs[Nat]("5 * diag_budget(T, p)"),
						arg.TermAs[Nat]("2 ^ (p * T + 3)"),
						arg.TermAs[Nat]("(2 ^ diag_budget(T, t) + 2) ^ 4"),
						arg.TermAs[Nat]("2 ^ ((diag_budget(T, t) + 1) * 4)")),
					nat_arith.PowAdd.At(
						arg.TermAs[Nat]("2"),
						arg.TermAs[Nat]("p * T + 3"),
						arg.TermAs[Nat]("(diag_budget(T, t) + 1) * 4")),
					nat_order.PowTwoMonotone.At(
						arg.TermAs[Nat]("p * T + 3 + (diag_budget(T, t) + 1) * 4"),
						arg.TermAs[Nat]("diag_budget(T, t + 1)")),
					nat_order.LessEqTrans.At(
						arg.TermAs[Nat]("5 * diag_budget(T, p) * (2 ^ diag_budget(T, t) + 2) ^ 4"),
						arg.TermAs[Nat]("2 ^ (p * T + 3 + (diag_budget(T, t) + 1) * 4)"),
						arg.TermAs[Nat]("2 ^ diag_budget(T, t + 1)"))))
			finalWidth := arg.Have(
				"the final width 16384^T · B(t + 1) is B(t + 15)",
				"«width»(T, t, T) = diag_budget(T, t + 15)",
				Derive(func(b *Argument) {
					power := b.Have(
						"16384^T is 2^(14T)",
						"16384 ^ T = 2 ^ (14 * T)",
						ByArith(nat_arith.PowPow.At(b.TermAs[Nat]("2"), b.TermAs[Nat]("14"), T)))
					split := b.Have(
						"the exponent of B(t + 15) splits as 14T + (t + 1)T",
						"(t + 15) * T = 14 * T + (t + 1) * T",
						ByArith())
					b.Show(
						"2^(14T) · B(t + 1) is B(t + 15)",
						By(
							power,
							split,
							diagonal_scale.DiagBudgetDef.At(T, b.TermAs[Nat]("t + 1")),
							diagonal_scale.DiagBudgetDef.At(T, b.TermAs[Nat]("t + 15")),
							nat_arith.PowAdd.At(b.TermAs[Nat]("2"), b.TermAs[Nat]("14 * T"), b.TermAs[Nat]("(t + 1) * T"))))
				}))
			spread := arg.Have(
				"T · B(t + 15) is below B(1) · B(t + 15) = B(t + 16), at most B(t + 50) and B(t + 100)",
				"T * diag_budget(T, t + 15) ≤ diag_budget(T, t + 50) ∧ "+
					"T * diag_budget(T, t + 15) ≤ diag_budget(T, t + 100)",
				ByArith(
					below,
					diagonal_scale.DiagBudgetDef.At(T, arg.TermAs[Nat]("1")),
					diagonal_scale.DiagBudgetDef.At(T, arg.TermAs[Nat]("t + 15")),
					diagonal_scale.DiagBudgetDef.At(T, arg.TermAs[Nat]("t + 50")),
					diagonal_scale.DiagBudgetDef.At(T, arg.TermAs[Nat]("t + 100")),
					nat_arith.PowAdd.At(
						arg.TermAs[Nat]("2"), arg.TermAs[Nat]("1 * T"), arg.TermAs[Nat]("(t + 15) * T")),
					nat_order.PowTwoMonotone.At(
						arg.TermAs[Nat]("1 * T + (t + 15) * T"), arg.TermAs[Nat]("(t + 50) * T")),
					nat_order.PowTwoMonotone.At(
						arg.TermAs[Nat]("1 * T + (t + 15) * T"), arg.TermAs[Nat]("(t + 100) * T")),
					nat_order.LessEqMulMono.At(
						arg.TermAs[Nat]("diag_budget(T, t + 15)"), T, arg.TermAs[Nat]("diag_budget(T, 1)"))))
			buffer := arg.Have(
				"the buffer at the final width is at most «buffer»(a, K, M, 1) · B(t + 15) ≤ T · B(t + 15)",
				"«buffer»(a, K, M, «width»(T, t, T)) ≤ diag_budget(T, t + 50)",
				ByArith(
					threshold,
					finalWidth,
					spread,
					diagonal_scale.DiagBudgetDef.At(T, arg.TermAs[Nat]("t + 15")),
					nat_order.PowPositive.At(arg.TermAs[Nat]("2"), arg.TermAs[Nat]("(t + 15) * T")),
					nat_order.LessEqMulMono.At(
						arg.TermAs[Nat]("K * «q»(a, K) ^ K + «density»(a, K)"),
						arg.TermAs[Nat]("1"),
						arg.TermAs[Nat]("diag_budget(T, t + 15)")),
					nat_order.LessEqMulMono.At(
						arg.TermAs[Nat]("diag_budget(T, t + 15)"), arg.TermAs[Nat]("«buffer»(a, K, M, 1)"), T)))
			lastWidth := arg.Have(
				"twice (K + 1) times the final width, plus 3, is at most (2K + 5) · B(t + 15) ≤ T · B(t + 15)",
				"2 * ((K + 1) * «width»(T, t, T)) + 3 ≤ diag_budget(T, t + 100)",
				ByArith(
					threshold,
					finalWidth,
					spread,
					diagonal_scale.DiagBudgetDef.At(T, arg.TermAs[Nat]("t + 15")),
					nat_order.PowPositive.At(arg.TermAs[Nat]("2"), arg.TermAs[Nat]("(t + 15) * T")),
					nat_order.LessEqMulMono.At(
						arg.TermAs[Nat]("diag_budget(T, t + 15)"), arg.TermAs[Nat]("2 * K + 5"), T)))
			sizes := arg.Have(
				"T is past every index and constant the two budgets read",
				"1000 ≤ T ∧ "+
					"K + 2 ≤ T ∧ "+
					"e ≤ T ∧ "+
					"p + 1 ≤ T ∧ "+
					"t + 50 ≤ T ∧ "+
					"2 * «low»(a, K, M) ≤ T ∧ "+
					"a ≤ T ∧ "+
					"z ≤ T ∧ "+
					"t + 15 ≤ T",
				ByArith(threshold, growth))
			labelBound := arg.Conjuncts(
				GroupPremises(sizes, At(labelOverhead, K, e, p, t, T)),
				"the cap is of degree 5",
				"the label overhead is of degree 101")
			capDegree, overheadDegree := labelBound[0], labelBound[1]
			depthBound := arg.Have(
				"the depth budget at B(t + 15), its factor N aside, is of degree 15",
				"«depth»(a, K, M, diag_budget(T, t + 15), a ^ T * (diag_budget(T, z) * diag_budget(T, 1))) ≤ "+
					"2 ^ T ^ 15",
				By(sizes, At(depthBudget, a, K, M, z, t, T)))
			finalCap := arg.Have(
				"the cap is below 2^(T^5), and T^5 is below B(1)",
				"«cap»(K, T, t, T) ≤ 2 ^ diag_budget(T, 1)",
				ByArith(
					capDegree,
					growth,
					nat_order.LessEqPow.At(T, arg.TermAs[Nat]("5"), arg.TermAs[Nat]("1000")),
					diagonal_scale.DiagBudgetDef.At(T, arg.TermAs[Nat]("1")),
					nat_order.PowTwoMonotone.At(arg.TermAs[Nat]("T ^ 5"), arg.TermAs[Nat]("diag_budget(T, 1)"))))
			ceiling := arg.Have(
				"T^101 is below B(1), which is at most B(t + 1)",
				"2 ^ T ^ 101 ≤ 2 ^ diag_budget(T, t + 1)",
				ByArith(
					growth,
					below,
					nat_order.LessEqPow.At(T, arg.TermAs[Nat]("101"), arg.TermAs[Nat]("1000")),
					diagonal_scale.DiagBudgetDef.At(T, arg.TermAs[Nat]("1")),
					nat_order.PowTwoMonotone.At(arg.TermAs[Nat]("T ^ 101"), arg.TermAs[Nat]("diag_budget(T, t + 1)"))))
			labels := arg.Have(
				"the overhead is below 2^(T^101), hence below 2^B(t + 1)",
				"«overhead»(K, e, «area»(T, p, T), «cap»(K, T, t, T), 1 + 4 * T) ≤ 2 ^ diag_budget(T, t + 1)",
				By(
					overheadDegree,
					ceiling,
					nat_order.LessEqTrans.At(
						arg.TermAs[Nat]("«overhead»(K, e, «area»(T, p, T), «cap»(K, T, t, T), 1 + 4 * T)"),
						arg.TermAs[Nat]("2 ^ T ^ 101"),
						arg.TermAs[Nat]("2 ^ diag_budget(T, t + 1)"))))
			scaleCovers := arg.Have(
				"2^(T^15) is at most N = 2^L, since T^15 is below B(1) ≤ L",
				"2 ^ T ^ 15 ≤ N",
				ByArith(
					growth,
					lengthDef,
					scaleDef,
					nat_order.LessEqPow.At(T, arg.TermAs[Nat]("15"), arg.TermAs[Nat]("1000")),
					diagonal_scale.DiagBudgetDef.At(T, arg.TermAs[Nat]("1")),
					diagonal_scale.DiagBudgetDef.At(T, arg.TermAs[Nat]("10 ^ 6")),
					nat_order.PowTwoMonotone.At(arg.TermAs[Nat]("1 * T"), arg.TermAs[Nat]("10 ^ 6 * T")),
					nat_order.PowTwoMonotone.At(arg.TermAs[Nat]("T ^ 15"), L)))
			depth := arg.Have(
				"the depth is the depth budget times N, at most N · N = D",
				"«depth»(a, K, M, «width»(T, t, T), a ^ T * (N * diag_budget(T, z) * diag_budget(T, 1))) ≤ D",
				ByArith(
					depthBound,
					scaleCovers,
					finalWidth,
					depthDef,
					nat_order.LessEqMulMono.At(
						N,
						arg.TermAs[Nat](
							"«depth»(a, K, M, diag_budget(T, t + 15), a ^ T * (diag_budget(T, z) * diag_budget(T, 1)))"),
						N)))
			arg.Show(
				"the ten inequalities the rounds ask of the scale",
				By(linear, initial, buffer, depth, labels, dimension, lastWidth, finalCap))
		})
	}),
})}
