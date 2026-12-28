// digits.go — the digits of a number in base b: digit j of x is the
// quotient of x by b^j, reduced mod b. A digit lies below the base, a base
// that is a power reads its digits off the matching powers, dividing by
// b^k moves the digits down by k, reducing mod b^k keeps the digits below
// k, and a number below b^n is determined by its first n digits.

package nat_div_mod

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/registry"
)

// DigitDef — digit j of x in base b: the quotient of x by b^j, reduced mod b.
var DigitDef = digitDefThm{family.Define(registry.DefEntry{
	Name:      "DigitDef",
	Key:       "prop_775d4e6afaba38f4",
	Const:     "nat_digit",
	Type:      "num → num → num → num",
	Deps:      []registry.EntryLike{divModSpec},
	Equations: []string{"∀b x j:num. nat_digit(b, x, j) = rem(div(x, b ^ j), b)"},
})}

// DigitZero — the lowest digit of x is its remainder by the base: b^0 is 1.
var DigitZero = digitZeroThm{family.Add(registry.ProofEntry{
	Name: "DigitZero",
	Key:  "prop_533662e115f4b2",
	Build: family.Theorem("∀b x:num. nat_digit(b, x, 0) = rem(x, b)", func(
		a *Argument,
		b, x *Expr[Nat],
	) {
		a.Show(
			"dividing by b^0 = 1 leaves x",
			Unfold(DigitDef),
			ByArith(DivOne.At(x)))
	}),
})}

// ZeroDigit — every digit of 0 is 0: 0 divided by anything is 0, and so is its
// remainder.
var ZeroDigit = zeroDigitThm{family.Add(registry.ProofEntry{
	Name: "ZeroDigit",
	Key:  "prop_4d962d3f8c656aa0",
	Build: family.Theorem("∀b j:num. nat_digit(b, 0, j) = 0", func(a *Argument, b, j *Expr[Nat]) {
		a.Show(
			"0 divides to 0 and leaves 0",
			Unfold(DigitDef),
			By(ZeroDiv, ZeroMod))
	}),
})}

// DigitLess — a digit lies below a nonzero base: it is a remainder by the base.
var DigitLess = digitLessThm{family.Add(registry.ProofEntry{
	Name: "DigitLess",
	Key:  "prop_17b6a90c4b36cc50",
	Build: family.Theorem(Statement{
		Binders:    "∀b x j:num.",
		Hypotheses: []string{"b ≠ 0"},
		Conclusion: "nat_digit(b, x, j) < b",
	}, func(a *Argument, b, x, j *Expr[Nat], nonzero Fact) {
		a.Show(
			"a remainder by b lies below b",
			Unfold(DigitDef),
			By(nonzero, Division.At(a.TermAs[Nat]("div(x, b ^ j)"), b)))
	}),
})}

// DigitPowBase — in a base that is a power b^w, digit j is the quotient by
// b^(wj) reduced mod b^w, as (b^w)^j is b^(wj).
var DigitPowBase = digitPowBaseThm{family.Add(registry.ProofEntry{
	Name: "DigitPowBase",
	Key:  "prop_b6badd5e6918eb68",
	Build: family.Theorem("∀b w x j:num. nat_digit(b ^ w, x, j) = rem(div(x, b ^ (w * j)), b ^ w)",
		func(a *Argument, b, w, x, j *Expr[Nat]) {
			a.Show(
				"(b^w)^j is b^(wj)",
				Unfold(DigitDef),
				By(Normalized, nat_arith.PowPow.At(b, w, j)))
		}),
})}

// DigitShift — dividing by b^k moves the digits down by k: digit j of the
// quotient is digit j + k of the number, as dividing by b^k and then by b^j
// divides by b^(j + k).
var DigitShift = digitShiftThm{family.Add(registry.ProofEntry{
	Name: "DigitShift",
	Key:  "prop_632c6a59105c2545",
	Build: family.Theorem("∀b k x j:num. nat_digit(b, div(x, b ^ k), j) = nat_digit(b, x, j + k)",
		func(a *Argument, b, k, x, j *Expr[Nat]) {
			a.Show(
				"dividing by b^k and then by b^j divides by b^j·b^k",
				Unfold(DigitDef),
				ByArith(DivDiv.At(x, a.TermAs[Nat]("b ^ k"), a.TermAs[Nat]("b ^ j")), nat_arith.PowAdd.At(b, j, k)))
		}),
})}

// DigitMod — reducing mod b^k keeps the digits below k: with k = j + 1 + d,
// b^k is b^j times b·b^d, so the quotient by b^j is reduced mod a multiple of
// b and keeps its remainder by b.
var DigitMod = digitModThm{family.Add(registry.ProofEntry{
	Name: "DigitMod",
	Key:  "prop_b1bfba56f99ae49e",
	Build: family.Theorem(Statement{
		Binders:    "∀b k x j:num.",
		Hypotheses: []string{"j < k"},
		Conclusion: "nat_digit(b, rem(x, b ^ k), j) = nat_digit(b, x, j)",
	}, func(a *Argument, b, k, x, j *Expr[Nat], below Fact) {
		_, split := a.ObtainAs[Nat](
			"k is j + 1 + d for some d",
			"∃d:num. k = j + 1 + d",
			Witness(a.TermAs[Nat]("k - (j + 1)")),
			ByArith(below))
		a.Show(
			"b^k is b^j times b·b^d, so digit j survives the reduction",
			Unfold(DigitDef),
			ByArith(
				split,
				nat_arith.PowAdd.At(b, j, a.TermAs[Nat]("1 + d")),
				nat_arith.PowAdd.At(b, a.TermAs[Nat]("1"), a.TermAs[Nat]("d")),
				DivMod.At(x, a.TermAs[Nat]("b ^ j"), a.TermAs[Nat]("b * b ^ d")),
				ModMod.At(a.TermAs[Nat]("div(x, b ^ j)"), b, a.TermAs[Nat]("b ^ d"))))
	}),
})}

// DigitsDetermine — a number below b^n is determined by its first n digits:
// by induction on n, the quotients by b lie below b^(n - 1) and agree in their
// digits (DigitShift by one digit), and the lowest digits agree.
var DigitsDetermine = digitsDetermineThm{family.Add(registry.ProofEntry{
	Name: "DigitsDetermine",
	Key:  "prop_8365b1788b05b0",
	Build: family.Theorem(Statement{
		Binders: "∀b n x y:num.",
		Hypotheses: []string{
			"x < b ^ n",
			"y < b ^ n",
			"∀j:num. j < n ⇒ nat_digit(b, x, j) = nat_digit(b, y, j)",
		},
		Conclusion: "x = y",
	}, func(a *Argument, b *Expr[Nat]) {
		a.Induct("n")
		a.Base(
			"below b^0 = 1 both numbers are 0",
			func(c *Argument) {
				c.FixAs[Nat]("x")
				c.FixAs[Nat]("y")
				bounded := c.Assume()
				c.Show(
					"both are 0",
					ByArith(bounded))
			})
		a.Step(
			"one more digit is the lowest digit below the quotient by b",
			func(c *Argument, ih Fact) {
				x := c.FixAs[Nat]("x")
				y := c.FixAs[Nat]("y")
				given := c.Conjuncts(
					c.Assume(),
					"x lies below b^(n + 1)",
					"y lies below b^(n + 1)",
					"x and y agree in their n + 1 digits")
				rest := c.TermAs[Nat]("b ^ n")
				power := c.Have(
					"b^(n + 1) is b·b^n",
					"b ^ suc(n) = b * b ^ n",
					By(nat_arith.NatPow))
				nonzero := c.Have(
					"so the base is not 0, as x lies below b·b^n",
					"b ≠ 0",
					ByArith(given[0], power))
				quotients := c.Have(
					"the quotients by b lie below b^n",
					"div(x, b) < b ^ n ∧ div(y, b) < b ^ n",
					ByArith(
						given[0],
						given[1],
						power,
						nonzero,
						LessEqRightDivEq.At(b, x, rest),
						LessEqRightDivEq.At(b, y, rest)))
				shifted := c.Have(
					"the quotients agree in their n digits",
					"∀j:num. j < n ⇒ nat_digit(b, div(x, b), j) = nat_digit(b, div(y, b), j)",
					Derive(func(d *Argument) {
						j := d.FixAs[Nat]("j")
						below := d.Assume()
						one := d.TermAs[Nat]("1")
						d.Show(
							"digit j of a quotient is digit j + 1 of the number",
							ByArith(
								below,
								given[2].At(d.TermAs[Nat]("j + 1")),
								DigitShift.At(b, one, x, j),
								DigitShift.At(b, one, y, j)))
					}))
				high := c.Have(
					"so the quotients are equal",
					"div(x, b) = div(y, b)",
					By(quotients, shifted, ih.At(c.TermAs[Nat]("div(x, b)"), c.TermAs[Nat]("div(y, b)"))))
				zero := c.TermAs[Nat]("0")
				low := c.Have(
					"and so are the lowest digits",
					"rem(x, b) = rem(y, b)",
					ByArith(given[2].At(zero), DigitZero.At(b, x), DigitZero.At(b, y)))
				c.Show(
					"a number is its quotient by b times b plus its lowest digit",
					By(high, low, nonzero, Division.At(x, b), Division.At(y, b)))
			})
	}),
})}

// DigitOfDigit — the digits of a digit in base b^m are digits in base b: digit
// k of x in base b^m is the remainder of the quotient by b^(mk) mod b^m, and
// below m its digit j is digit mk + j of that quotient, which is digit mk + j
// of x.
var DigitOfDigit = digitOfDigitThm{family.Add(registry.ProofEntry{
	Name: "DigitOfDigit",
	Key:  "prop_7b8ffd3625ef140e",
	Build: family.Theorem(Statement{
		Binders:    "∀b m x k j:num.",
		Hypotheses: []string{"j < m"},
		Conclusion: "nat_digit(b, nat_digit(b ^ m, x, k), j) = nat_digit(b, x, m * k + j)",
	}, func(a *Argument, b, m, x, k, j *Expr[Nat], below Fact) {
		quotient := a.TermAs[Nat]("div(x, b ^ (m * k))")
		a.Show(
			"digit k in base b^m is the quotient by b^(mk) reduced mod b^m",
			ByArith(
				below,
				DigitPowBase.At(b, m, x, k),
				DigitMod.At(b, m, quotient, j),
				DigitShift.At(b, a.TermAs[Nat]("m * k"), x, j)))
	}),
})}
