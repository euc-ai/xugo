// powers_of_two.go — division by a power of two and the growth of 2^w: a
// residue modulo 2^k is a k-bit number, and 2^w eventually overtakes a
// power of a linear function of w.

package nat_div_mod

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/registry"
)

// ModPowTwoLess — a residue modulo 2^k is a k-bit number: 2^k is not zero,
// and a remainder lies below its divisor.
var ModPowTwoLess = modPowTwoLessThm{family.Add(registry.ProofEntry{
	Name: "ModPowTwoLess",
	Key:  "prop_7e5edc2d67a41fdc",
	Build: family.Theorem("∀k y:num. rem(y, 2 ^ k) < 2 ^ k", func(a *Argument, k, y *Expr[Nat]) {
		a.Show(
			"the division by 2^k",
			By(nat_arith.PowTwoNonzero.At(k), Division.At(y, a.TermAs[Nat]("2 ^ k"))))
	}),
})}

// PowTwoOvertakesPolynomial — a power of a linear function of w, doubled, is
// eventually below 2^w. With t = ⌊w/(d + 1)⌋, aw + 1 ≤ (a(d + 1) + 1)(t + 1) ≤
// 2^t once t is past the threshold of nat_order.PowTwoOvertakesLinear, so
// 2(aw + 1)^d ≤ 2^(td + 1) ≤ 2^((d + 1)t) ≤ 2^w.
var PowTwoOvertakesPolynomial = powTwoOvertakesPolynomialThm{family.Add(registry.ProofEntry{
	Name: "PowTwoOvertakesPolynomial",
	Key:  "prop_36a90e137bccf8b9",
	Build: family.Theorem("∀a d:num. ∃W:num. ∀w:num. W ≤ w ⇒ 2 * (a * w + 1) ^ d ≤ 2 ^ w",
		func(arg *Argument, a, d *Expr[Nat]) {
			_, linear := arg.UnpackAs[Nat](
				nat_order.PowTwoOvertakesLinear.At(arg.TermAs[Nat]("a * (d + 1) + 1")),
				"I")
			arg.Take(arg.TermAs[Nat]("(d + 1) * (I + 1)"))
			w := arg.FixAs[Nat]("w")
			large := arg.Assume()
			steps := arg.TermAs[Nat]("d + 1")
			t := arg.TermAs[Nat]("div(w, d + 1)")
			division := arg.Have(
				"w lies below (d + 1)(t + 1) for t = ⌊w/(d + 1)⌋, and t is past I",
				"w < (d + 1) * (div(w, d + 1) + 1) ∧ (d + 1) * div(w, d + 1) ≤ w ∧ I + 1 ≤ div(w, d + 1)",
				ByArith(
					large,
					Division.At(w, steps),
					DivMulLessEq.At(w, steps),
					LessEqRightDivEq.At(steps, w, arg.TermAs[Nat]("I + 1"))))
			base := arg.Have(
				"so aw + 1 ≤ (a(d + 1) + 1)(t + 1) ≤ 2^t",
				"a * w + 1 ≤ 2 ^ div(w, d + 1)",
				ByArith(division, linear.At(t)))
			two := arg.TermAs[Nat]("2")
			arg.Show(
				"raised to the d-th power and doubled it is at most 2^(td + 1) ≤ 2^w",
				ByArith(
					division,
					base,
					nat_order.PowBaseMonotone.At(arg.TermAs[Nat]("a * w + 1"), arg.TermAs[Nat]("2 ^ div(w, d + 1)"), d),
					nat_arith.PowPow.At(two, t, d),
					nat_order.PowTwoMonotone.At(arg.TermAs[Nat]("div(w, d + 1) * d + 1"), w),
					nat_arith.PowAdd.At(two, arg.TermAs[Nat]("div(w, d + 1) * d"), arg.TermAs[Nat]("1"))))
		}),
})}
