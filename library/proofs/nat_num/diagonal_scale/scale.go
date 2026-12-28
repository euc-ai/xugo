package diagonal_scale

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_div_mod"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/registry"
)

// DiagonalScale — each exponent a past 10^5000 has the scales of the diagonal
// construction at every large T: cutting T into blocks of size 2(a + 1) bounds T^a
// below 2^T.
var DiagonalScale = diagonalScaleThm{family.Add(registry.ProofEntry{
	Name: "DiagonalScale",
	Key:  "prop_3730f3ce652ecf87",
	Reading: "The diagonal construction has a common scale: every " +
		"exponent past 10^5000 admits the scales at every large T.",
	Build: family.Sections(Statement{
		Binders:    "∀a:num.",
		Hypotheses: []string{"10 ^ 5000 ≤ a"},
		Conclusion: "∃M:num. ∀T:num. M ≤ T ⇒ ∃k L N D:num. diagonal_scale_at(a, T, k, L, N, D)",
	},
		func(ctx *Script, headline string) *GoalStackNode {
			growth := ctx.Lemma(Statement{
				Binders:    "∀a T:num.",
				Hypotheses: []string{"(2 * (a + 1)) ^ 2 ≤ T"},
				Conclusion: "a < T ∧ T ^ a < 2 ^ T",
			}, func(b *Argument, a, T *Expr[Nat], large Fact) {
				block, blockDef := b.LetAs[Nat]("B", "2 * (a + 1)")
				threshold := b.Have(
					"the scale contains a square of blocks",
					"B * B ≤ T",
					ByArith(blockDef, large, nat_arith.PowTwo.At(block)))
				nonzero := b.Have(
					"the block size is positive",
					"B ≠ 0",
					ByArith(blockDef))
				_, _, division := b.Unpack2As[Nat, Nat](
					GroupPremises(nonzero, nat_div_mod.DivModExist.At(T, block)), "q", "s")
				bound := b.Have(
					"T is below the end of its block",
					"T < (q + 1) * B",
					ByArith(division))
				next := b.TermAs[Nat]("q + 1")
				largeQuotient := b.Have(
					"at least B blocks have been completed",
					"B ≤ q",
					ByArith(threshold, bound, nat_order.LessThanMulCancel.At(block, block, next)))
				covers := b.Have(
					"the end of this block is at most the square of q plus one",
					"(q + 1) * B ≤ (q + 1) ^ 2",
					ByArith(largeQuotient, nat_arith.PowTwo.At(next), nat_order.LessEqMulMono.At(next, block, next)))
				squareBound := b.Have(
					"the square of the next block index covers T",
					"T ≤ (q + 1) ^ 2",
					ByArith(bound, covers))
				two := b.TermAs[Nat]("2")
				dyadic := b.TermAs[Nat]("2 ^ (q + 1)")
				squared := b.TermAs[Nat]("(2 ^ (q + 1)) ^ 2")
				binaryBound := b.Have(
					"the dyadic square also covers T",
					"T ≤ (2 ^ (q + 1)) ^ 2",
					ByArith(
						squareBound,
						nat_order.LessThanPowTwoSelf.At(next),
						nat_order.PowBaseMonotone.At(next, dyadic, two)))
				lifted := b.Have(
					"raise the dyadic bound to the power a",
					"T ^ a ≤ 2 ^ (((q + 1) * 2) * a)",
					By(
						binaryBound,
						nat_order.PowBaseMonotone.At(T, squared, a),
						nat_arith.PowPow.At(two, next, two),
						nat_arith.PowPow.At(two, b.TermAs[Nat]("(q + 1) * 2"), a)))
				degreeBudget := b.Have(
					"the q completed blocks cover q·B indices, which exceed the exponent 2(q + 1)a by 2(q − a) > 0",
					"((q + 1) * 2) * a < T",
					ByArith(blockDef, largeQuotient, division))
				strictBound := b.Have(
					"the remaining exponent gives a strict bound",
					"2 ^ (((q + 1) * 2) * a) < 2 ^ T",
					ByArith(degreeBudget, nat_order.LessThanPow.At(two, b.TermAs[Nat]("((q + 1) * 2) * a"), T)))
				b.Show(
					"the scale exceeds a and T to the power a lies below 2 to the power T",
					ByArith(blockDef, large, nat_order.LessEqSelfPow.At(block, two), lifted, strictBound))
			})
			return ctx.Theorem(headline, func(b *Argument, a *Expr[Nat], minimum Fact) {
				b.Do(Witness(b.TermAs[Nat]("(2 * (a + 1)) ^ 2")))
				T := b.FixAs[Nat]("T")
				beyond := b.Assume()
				estimates := b.Have(
					"the threshold supplies the two strict inequalities",
					"a < T ∧ T ^ a < 2 ^ T",
					By(beyond, At(growth, a, T)))
				b.Show(
					"choose the four scales from the budget",
					Witness(b.TermAs[Nat]("diag_budget(T, 10 ^ 1000)")),
					Witness(b.TermAs[Nat]("diag_budget(T, 10 ^ 6)")),
					Witness(b.TermAs[Nat]("2 ^ diag_budget(T, 10 ^ 6)")),
					Witness(b.TermAs[Nat]("(2 ^ diag_budget(T, 10 ^ 6)) ^ 2")),
					Simp(Fwd(DiagonalScaleAtDef), Fwd(DiagBudgetDef)),
					ByArith(minimum, estimates))
			})
		}),
})}
