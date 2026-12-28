package nat_order

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/registry"
)

// DoublyExponentialSum — for T at least 2, two numbers bounded by 2^(T^d) and by 2^(T^e) have
// their sum bounded by 2^(T^(d + e + 1)): both lie below 2^m for m = T^(d + e), and since
// 2 ≤ 2^m their sum is at most 2^m · 2^m = 2^(2m) ≤ 2^(mT).
var DoublyExponentialSum = doublyExponentialSumThm{family.Add(registry.ProofEntry{
	Name: "DoublyExponentialSum",
	Key:  "prop_ff65277853035098",
	Build: family.Theorem(Statement{
		Binders: "∀T d e x y:num.",
		Hypotheses: []string{
			"2 ≤ T",
			"x ≤ 2 ^ T ^ d",
			"y ≤ 2 ^ T ^ e",
		},
		Conclusion: "x + y ≤ 2 ^ T ^ (d + e + 1)",
	}, func(a *Argument, T, d, e, x, y *Expr[Nat], large, xBound, yBound Fact) {
		degree := a.TermAs[Nat]("d + e")
		exponent := a.TermAs[Nat]("T ^ (d + e)")
		common := a.Have(
			"both numbers lie below the common budget 2^m, m = T^(d + e)",
			"x ≤ 2 ^ T ^ (d + e) ∧ y ≤ 2 ^ T ^ (d + e)",
			ByArith(
				large,
				xBound,
				yBound,
				LessEqPow.At(T, d, degree),
				LessEqPow.At(T, e, degree),
				PowTwoMonotone.At(a.TermAs[Nat]("T ^ d"), exponent),
				PowTwoMonotone.At(a.TermAs[Nat]("T ^ e"), exponent)))
		square := a.Have(
			"the common budget is at least 2, and its square 2^(2m) is at most 2^(mT)",
			"2 ≤ 2 ^ T ^ (d + e) ∧ 2 ^ T ^ (d + e) * 2 ^ T ^ (d + e) ≤ 2 ^ T ^ (d + e + 1)",
			ByArith(
				large,
				PowPositive.At(T, degree),
				PowTwoMonotone.At(a.TermAs[Nat]("1"), exponent),
				nat_arith.PowAdd.At(a.TermAs[Nat]("2"), exponent, exponent),
				PowTwoMonotone.At(
					a.TermAs[Nat]("T ^ (d + e) + T ^ (d + e)"),
					a.TermAs[Nat]("T ^ (d + e + 1)")),
				nat_arith.PowAdd.At(T, degree, a.TermAs[Nat]("1"))))
		a.Show(
			"the sum stays below twice the common budget, hence below its square",
			ByArith(common, square))
	}),
})}

// DoublyExponentialProduct — for T at least 2, two numbers bounded by 2^(T^d) and by 2^(T^e)
// have their product bounded by 2^(T^(d + e + 1)): both lie below 2^m for m = T^(d + e), and
// their product is at most 2^m · 2^m = 2^(2m) ≤ 2^(mT).
var DoublyExponentialProduct = doublyExponentialProductThm{family.Add(registry.ProofEntry{
	Name: "DoublyExponentialProduct",
	Key:  "prop_17ab9941fd1a8836",
	Build: family.Theorem(Statement{
		Binders: "∀T d e x y:num.",
		Hypotheses: []string{
			"2 ≤ T",
			"x ≤ 2 ^ T ^ d",
			"y ≤ 2 ^ T ^ e",
		},
		Conclusion: "x * y ≤ 2 ^ T ^ (d + e + 1)",
	}, func(a *Argument, T, d, e, x, y *Expr[Nat], large, xBound, yBound Fact) {
		degree := a.TermAs[Nat]("d + e")
		exponent := a.TermAs[Nat]("T ^ (d + e)")
		common := a.Have(
			"both numbers lie below the common budget 2^m, m = T^(d + e)",
			"x ≤ 2 ^ T ^ (d + e) ∧ y ≤ 2 ^ T ^ (d + e)",
			ByArith(
				large,
				xBound,
				yBound,
				LessEqPow.At(T, d, degree),
				LessEqPow.At(T, e, degree),
				PowTwoMonotone.At(a.TermAs[Nat]("T ^ d"), exponent),
				PowTwoMonotone.At(a.TermAs[Nat]("T ^ e"), exponent)))
		square := a.Have(
			"the square 2^(2m) of the common budget is at most 2^(mT)",
			"2 ^ T ^ (d + e) * 2 ^ T ^ (d + e) ≤ 2 ^ T ^ (d + e + 1)",
			ByArith(
				large,
				PowPositive.At(T, degree),
				nat_arith.PowAdd.At(a.TermAs[Nat]("2"), exponent, exponent),
				PowTwoMonotone.At(
					a.TermAs[Nat]("T ^ (d + e) + T ^ (d + e)"),
					a.TermAs[Nat]("T ^ (d + e + 1)")),
				nat_arith.PowAdd.At(T, degree, a.TermAs[Nat]("1"))))
		a.Show(
			"the product stays below the square of the common budget",
			ByArith(common, square))
	}),
})}

// DoublyExponentialPower — a number bounded by 2^(T^d), raised to an exponent at most T^e, is
// bounded by 2^(T^(d + e)): its power is at most (2^(T^d))^k = 2^(T^d · k), and T^d · k is at
// most T^d · T^e = T^(d + e).
var DoublyExponentialPower = doublyExponentialPowerThm{family.Add(registry.ProofEntry{
	Name: "DoublyExponentialPower",
	Key:  "prop_4b994a73035c822c",
	Build: family.Theorem(Statement{
		Binders: "∀T d e x k:num.",
		Hypotheses: []string{
			"x ≤ 2 ^ T ^ d",
			"k ≤ T ^ e",
		},
		Conclusion: "x ^ k ≤ 2 ^ T ^ (d + e)",
	}, func(a *Argument, T, d, e, x, k *Expr[Nat], xBound, kBound Fact) {
		a.Show(
			"raise the bound to the power k and compare the exponents T^d · k and T^(d + e)",
			ByArith(
				xBound,
				kBound,
				PowBaseMonotone.At(x, a.TermAs[Nat]("2 ^ T ^ d"), k),
				nat_arith.PowPow.At(a.TermAs[Nat]("2"), a.TermAs[Nat]("T ^ d"), k),
				PowTwoMonotone.At(a.TermAs[Nat]("T ^ d * k"), a.TermAs[Nat]("T ^ (d + e)")),
				nat_arith.PowAdd.At(T, d, e)))
	}),
})}
