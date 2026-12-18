// magnitude.go — an integer read through its magnitude, the natural its
// definition names: one smaller than 1 is 0, so a nonzero one has square at
// least 1.

package real_int

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_sgn_abs"
	"github.com/euc-ai/xugo/library/registry"
)

// IntegerAbsLessOne — an integer of absolute value below 1 is 0: its
// absolute value is a natural number n, and n < 1.
var IntegerAbsLessOne = integerAbsLessOneThm{family.Add(registry.ProofEntry{
	Name: "IntegerAbsLessOne",
	Key:  "prop_a5e1118587ef0067",
	Build: family.Theorem(Statement{
		Binders:    "∀k:real.",
		Hypotheses: []string{"integer(k)", "|k| < &1"},
		Conclusion: "k = &0",
	}, func(a *Argument, k *Expr[Real], integral, small Fact) {
		n, magnitude := a.UnpackAs[Nat](a.Unfolded(integral, IntegerDef), "n")
		below := a.Have(
			"the natural number n = |k| is below 1",
			"n < 1",
			By(Normalized, magnitude, small, real_order_ring.OfNumLessThan.At(n, a.TermAs[Nat]("1"))))
		a.Show(
			"so n = 0, and |k| = 0",
			ByArith(below, magnitude))
	}),
})}

// IntegerSquareAtLeastOne — a nonzero integer has square at least 1: its
// absolute value is not below 1 (IntegerAbsLessOne), and x² = |x|·|x| ≥ |x|.
var IntegerSquareAtLeastOne = integerSquareAtLeastOneThm{family.Add(registry.ProofEntry{
	Name: "IntegerSquareAtLeastOne",
	Key:  "prop_2287aabdd2c6825f",
	Build: family.Theorem(Statement{
		Binders:    "∀x:real.",
		Hypotheses: []string{"integer(x)", "x ≠ &0"},
		Conclusion: "&1 ≤ x * x",
	}, func(a *Argument, x *Expr[Real], integral, nonzero Fact) {
		size := a.TermAs[Real]("|x|")
		large := a.Have(
			"an integer of size below 1 is 0, so |x| ≥ 1",
			"&1 ≤ |x|",
			Derive(func(c *Argument) {
				small := c.SupposeNot()
				below := c.Have(
					"then |x| < 1",
					"|x| < &1",
					ByArith(small))
				c.Show(
					"x would be 0",
					By(integral, nonzero, below, IntegerAbsLessOne.At(x)))
			}))
		same := a.Have(
			"|x|·|x| = x·x",
			"|x| * |x| = x * x",
			Derive(func(c *Argument) {
				c.Cases(c.Term("&0 ≤ x"))
				c.When(
					"for x ≥ 0, |x| = x",
					func(d *Argument, sign Fact) {
						d.Show(
							"square x",
							ByArith(sign, real_sgn_abs.AbsFixedIffNonneg.At(x)))
					})
				c.Otherwise(
					"for x < 0, |x| = −x",
					func(d *Argument, sign Fact) {
						d.Show(
							"square −x",
							ByArith(sign, real_sgn_abs.AbsNegatedIffNonpos.At(x)))
					})
			}))
		a.Show(
			"1 ≤ |x| ≤ |x|·|x|",
			ByArith(
				large,
				same,
				real_sgn_abs.AbsNonneg.At(x),
				real_order_ring.LessEqMulRight.At(a.TermAs[Real]("&1"), size, size)))
	}),
})}
