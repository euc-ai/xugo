// log_budget.go — the logarithm of n + 1 is eventually below any positive
// multiple of n, as log(n + 1)/(n + 1) tends to zero.

package real_rpow

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_field"
	"github.com/euc-ai/xugo/library/proofs/real/real_sequences"
	"github.com/euc-ai/xugo/library/registry"
)

// LogSuccEventuallyBelow — log(n + 1) is eventually below any positive
// multiple e·n of n, since log(n + 1)/(n + 1) tends to zero.
var LogSuccEventuallyBelow = logSuccEventuallyBelowThm{family.Add(registry.ProofEntry{
	Name: "LogSuccEventuallyBelow",
	Key:  "prop_b8d84957c6e2d509",
	Build: family.Theorem(Statement{
		Binders:    "∀e:real.",
		Hypotheses: []string{"&0 < e"},
		Conclusion: "∃N:num. ∀n:num. N ≤ n ⇒ log(&(n + 1)) ≤ e * &n",
	}, func(arg *Argument, e *Expr[Real], positive Fact) {
		halfPositive := arg.Have(
			"half the rate is positive",
			"&0 < e / &2",
			ByArith(positive))
		vanishing := arg.Have(
			"log(n + 1) / (n + 1) tends to zero",
			"real_converges_to(λi:num.(real_log(&(i + 1)) / real_rpow(&(i + 1), &1)), &0)",
			ByArith(At(LogOverRpowTendsToZero, arg.TermAs[Real]("&1"))))
		_, eventually := arg.ObtainAs[Nat](
			"from some index on the ratio stays below half the rate",
			"∃N:num. ∀n:num. N ≤ n ⇒ |log(&(n + 1)) / real_rpow(&(n + 1), &1) - &0| < e / &2",
			By(
				vanishing,
				halfPositive,
				At(
					real_sequences.RealConvergesToDef,
					arg.TermAs[Fun[Nat, Real]]("λi:num. log(&(i + 1)) / real_rpow(&(i + 1), &1)"),
					arg.TermAs[Real]("&0"))))
		arg.Take(arg.TermAs[Nat]("N + 1"))
		n := arg.FixAs[Nat]("n")
		late := arg.Assume()
		pastIndex := arg.Have(
			"n is past the convergence index",
			"N ≤ n",
			ByArith(late))
		ratio := arg.Have(
			"the ratio at n is below half the rate",
			"|log(&(n + 1)) / real_rpow(&(n + 1), &1) - &0| < e / &2",
			By(pastIndex, At(eventually, n)))
		firstPower := arg.Have(
			"a real to the first power is itself",
			"real_rpow(&(n + 1), &1) = &(n + 1)",
			ByArith(At(RpowOneExponent, arg.TermAs[Real]("&(n + 1)"))))
		ratioBound := arg.Have(
			"log(n + 1) / (n + 1) is below half the rate",
			"log(&(n + 1)) / &(n + 1) < e / &2",
			ByArith(firstPower, ratio))
		denominatorPositive := arg.Have(
			"n + 1 is positive",
			"real_of_num(0) < real_of_num(n + 1)",
			ByArith())
		logBound := arg.Have(
			"log(n + 1) is below half the rate times n + 1",
			"log(&(n + 1)) < e / &2 * &(n + 1)",
			ByArith(
				ratioBound,
				denominatorPositive,
				At(
					real_order_field.LessThanDivMulRight,
					arg.TermAs[Real]("log(&(n + 1))"),
					arg.TermAs[Real]("e / &2"),
					arg.TermAs[Real]("&(n + 1)"))))
		arg.Show(
			"n + 1 ≤ 2n absorbs the bound",
			ByArith(logBound, late, positive))
	}),
})}
