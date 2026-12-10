// pow.go — ℤ's power, read in definition order: the recursion
// equations that say what it computes, the law that it agrees with
// ℕ's power on the embedded naturals, and a first consequence read
// back across that law. Then the laws of exponents — a sum of
// exponents, a power of a power, the powers of 1 and a power of a
// product, each by induction on an exponent — and the powers of −1,
// which alternate with the parity of the exponent.

package int_pow

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_embed"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_ring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_parity"
	"github.com/euc-ai/xugo/library/registry"
)

// PowClauses — the empty product is &1, and each further factor is one
// more multiplication by the base. Everything an exponent means at ℤ is
// these two clauses, and a consumer reasoning about a power reaches for
// them and then for the ring.
var PowClauses = powClausesThm{family.Add(registry.ProofEntry{
	Name: "PowClauses",
	Key:  "prop_6bcc5b24205310d7",
	Build: family.Theorem(
		"∀x:int. int_pow(x, 0) = &1 ∧ ∀n:num. int_pow(x, suc(n)) = x * int_pow(x, n)",
		func(a *Argument) {
			a.Show(
				"the monoid power's own two clauses, at ℤ's product",
				Simp(Fwd(IntPowDef), Fwd(comm_monoid.MonoidPowDef)),
				TrivialNormalized())
		}),
})}

// OfNumPow — & commutes with iterating a product, by induction on the
// exponent. Only the base is embedded: the exponent is an ℕ index and
// stays one on both sides.
var OfNumPow = ofNumPowThm{family.Add(registry.ProofEntry{
	Name: "OfNumPow",
	Key:  "prop_9adcc8681aa13d3c",
	Build: family.Theorem("∀x n:num. &(nat_pow(x, n)) = int_pow(&x, n)",
		func(a *Argument) {
			a.Induct("n")
			a.Base(
				"both powers at 0 are 1",
				Simp(Fwd(nat_arith.NatPow), Fwd(PowClauses)),
				TrivialNormalized())
			a.Step(
				"one more factor x on each side, and & carries the product",
				func(a *Argument, ih Fact) {
					a.Show(
						"&(x · xⁿ) is &x · &(xⁿ), which the hypothesis reads",
						Simp(Fwd(nat_arith.NatPow), Fwd(PowClauses), Fwd(int_embed.OfNumMul), Fwd(ih)),
						TrivialNormalized())
				})
		}),
})}

// PowTwoNonzero — nat_arith.PowTwoNonzero carried into ℤ: OfNumPow above
// reads the power of the embedded base as an embedded power, so the ℕ
// fact plus the embedding's injectivity (int_embed.OfNumEq) refute the
// vanishing.
var PowTwoNonzero = powTwoNonzeroThm{family.Add(registry.ProofEntry{
	Name: "PowTwoNonzero",
	Key:  "prop_1b7ffe08494da1ae",
	Build: family.Theorem("∀n:num. int_pow(&2, n) ≠ &0",
		func(a *Argument) {
			a.Show(
				"read the power through & — nonzero there — and & is injective",
				By(OfNumPow, nat_arith.PowTwoNonzero, int_embed.OfNumEq))
		}),
})}

// PowAdd — a power of an integer splits over a sum of exponents: the
// monoid's law of exponents.
var PowAdd = powAddThm{family.Add(registry.ProofEntry{
	Name: "PowAdd",
	Key:  "prop_351fee3da345962f",
	Build: family.Theorem("∀x:int. ∀m n:num. x ^ (m + n) = x ^ m * x ^ n",
		func(a *Argument) {
			a.Show(
				"the monoid's law of exponents, at ℤ's product",
				Simp(Fwd(IntPowDef)),
				By(comm_monoid.PowAdd, int_ring.MulMonoid))
		}),
})}

// PowPow — a power of a power of an integer is the power at the product
// of the exponents.
var PowPow = powPowThm{family.Add(registry.ProofEntry{
	Name: "PowPow",
	Key:  "prop_777cb928122a2f8d",
	Build: family.Theorem("∀x:int. ∀m n:num. (x ^ m) ^ n = x ^ (m * n)",
		func(a *Argument) {
			a.Show(
				"the monoid's power of a power, at ℤ's product",
				Simp(Fwd(IntPowDef)),
				By(comm_monoid.PowPow, int_ring.MulMonoid))
		}),
})}

// OnePow — every power of 1 is 1.
var OnePow = onePowThm{family.Add(registry.ProofEntry{
	Name: "OnePow",
	Key:  "prop_f7d6b4145abc0920",
	Build: family.Theorem("∀n:num. &1 ^ n = int_of_num(1)",
		func(a *Argument) {
			a.Show(
				"every power of the monoid's unit is the unit",
				Simp(Fwd(IntPowDef)),
				By(comm_monoid.IdentityPow, int_ring.MulMonoid))
		}),
})}

// MulPow — a power of a product of integers is the product of the
// powers: by induction, (xy)^(n+1) = xy·(xy)ⁿ = xy·xⁿyⁿ = x^(n+1)·y^(n+1).
var MulPow = mulPowThm{family.Add(registry.ProofEntry{
	Name: "MulPow",
	Key:  "prop_d393e42af5cabad6",
	Build: family.Theorem("∀x y:int. ∀n:num. (x * y) ^ n = x ^ n * y ^ n",
		func(arg *Argument, x, y *Expr[Int]) {
			arg.Induct("n")
			arg.Base(
				"each power at zero is one",
				ByArith(PowClauses))
			arg.Step(
				"one more factor xy on the left is one more x and one more y on the right",
				func(b *Argument, power Fact) {
					b.Show(
						"multiply the inductive hypothesis by xy",
						Simp(Fwd(PowClauses)),
						ByArith(Scaled(b.TermAs[Int]("x * y"), power)))
				})
		}),
})}

// NegOnePowParity — (−1)ⁿ is 1 for even n and −1 for odd n: by induction,
// each further factor −1 changes the sign and the parity.
var NegOnePowParity = negOnePowParityThm{family.Add(registry.ProofEntry{
	Name: "NegOnePowParity",
	Key:  "prop_44bd1ce73249f50f",
	Build: family.Theorem("∀n:num. (-1) ^ n = COND(nat_even(n), int_of_num(1), -1)",
		func(arg *Argument) {
			arg.Induct("n")
			arg.Base(
				"(−1)⁰ = 1, and 0 is even",
				ByArith(nat_parity.NatEven, PowClauses.At(arg.TermAs[Int]("-1"))))
			arg.Step(
				"one more factor −1 flips both the sign and the parity",
				func(b *Argument, ih Fact) {
					b.Do(Simp(Fwd(PowClauses), Fwd(nat_parity.NatEven)))
					b.Cases(b.TermAs[Bool]("nat_even(n)"))
					b.When(
						"n even: (−1)ⁿ = 1, and n + 1 is odd",
						func(c *Argument, even Fact) {
							c.Show(
								"so (−1)ⁿ⁺¹ = −1",
								ByArith(even, ih))
						})
					b.Otherwise(
						"n odd: (−1)ⁿ = −1, and n + 1 is even",
						func(c *Argument, oddN Fact) {
							c.Show(
								"so (−1)ⁿ⁺¹ = 1",
								ByArith(oddN, ih))
						})
				})
		}),
})}

// NegOnePowValues — every power of −1 is 1 or −1, as the parity formula shows.
var NegOnePowValues = negOnePowValuesThm{family.Add(registry.ProofEntry{
	Name: "NegOnePowValues",
	Key:  "prop_f3cee7cde05661",
	Build: family.Theorem("∀n:num. (-1) ^ n = int_of_num(1) ∨ (-1) ^ n = -int_of_num(1)",
		func(arg *Argument, n *Expr[Nat]) {
			arg.Show(
				"the parity formula takes one of its two values",
				By(NegOnePowParity.At(n)))
		}),
})}

// PowTwo — a square is the base times itself.
var PowTwo = powTwoThm{family.Add(registry.ProofEntry{
	Name: "PowTwo",
	Key:  "prop_232a16ff05bb3ca1",
	Build: family.Theorem("∀x:int. x ^ 2 = x * x",
		func(a *Argument) {
			a.Show(
				"the monoid's square, at ℤ's product",
				Simp(Fwd(IntPowDef)),
				By(comm_monoid.PowTwo, int_ring.MulMonoid))
		}),
})}

// PowNonneg — a power of a nonnegative integer is nonnegative, by
// induction on the exponent: 1 is nonnegative, and so is a product of
// nonnegatives.
var PowNonneg = powNonnegThm{family.Add(registry.ProofEntry{
	Name: "PowNonneg",
	Key:  "prop_604956a6993ffba4",
	Build: family.Theorem(Statement{
		Binders:    "∀x:int. ∀n:num.",
		Hypotheses: []string{"&0 ≤ x"},
		Conclusion: "&0 ≤ x ^ n",
	}, func(a *Argument, x *Expr[Int], n *Expr[Nat], nonneg Fact) {
		a.Induct(n)
		a.Base(
			"x⁰ is 1",
			Simp(Fwd(PowClauses)),
			By(int_ring.ZeroLessEqOne))
		a.Step(
			"xⁿ⁺¹ is x · xⁿ, a product of nonnegatives",
			func(a *Argument, ih Fact) {
				a.Show(
					"both factors are nonnegative",
					Simp(Fwd(PowClauses)),
					By(nonneg, ih, int_ring.LessEqMul))
			})
	}),
})}

// PowPos — a power of a positive integer is positive, by induction on
// the exponent: 1 is positive, and so is a product of positives.
var PowPos = powPosThm{family.Add(registry.ProofEntry{
	Name: "PowPos",
	Key:  "prop_aada7f47a6448fe1",
	Build: family.Theorem(Statement{
		Binders:    "∀x:int. ∀n:num.",
		Hypotheses: []string{"&0 < x"},
		Conclusion: "&0 < x ^ n",
	}, func(a *Argument, x *Expr[Int], n *Expr[Nat], positive Fact) {
		a.Induct(n)
		a.Base(
			"x⁰ is 1",
			Simp(Fwd(PowClauses)),
			By(int_ring.ZeroLessThanOne))
		a.Step(
			"xⁿ⁺¹ is x · xⁿ, a product of positives",
			func(a *Argument, ih Fact) {
				a.Show(
					"both factors are positive",
					Simp(Fwd(PowClauses)),
					By(positive, ih, int_ring.MulPos))
			})
	}),
})}

// PowTwoNonneg — a square is nonnegative.
var PowTwoNonneg = powTwoNonnegThm{family.Add(registry.ProofEntry{
	Name: "PowTwoNonneg",
	Key:  "prop_5b9ed44fbcf8a951",
	Build: family.Theorem("∀x:int. &0 ≤ x ^ 2",
		func(a *Argument) {
			a.Show(
				"x² is x · x",
				Simp(Fwd(PowTwo)),
				By(int_ring.SquareNonneg))
		}),
})}

// SquareOfAbs — a square is the square of the absolute value: |x| · |x|
// is |x · x|, and x · x is nonnegative, so its own absolute value.
var SquareOfAbs = squareOfAbsThm{family.Add(registry.ProofEntry{
	Name: "SquareOfAbs",
	Key:  "prop_a80e9936fc0133f4",
	Build: family.Theorem("∀x:int. x ^ 2 = |x| ^ 2",
		func(a *Argument, x *Expr[Int]) {
			a.Show(
				"|x|² is |x · x|, which is x · x",
				Simp(Fwd(PowTwo)),
				By(int_ring.AbsMul, int_ring.AbsFixedIffNonneg, At(int_ring.SquareNonneg, x)))
		}),
})}

// AbsLessEqIffPowTwoLessEq — of two integers, the smaller in size has
// the smaller square: squares are squares of absolute values, and on
// the nonnegatives squaring keeps the order both ways — a ≤ b gives
// a·a ≤ a·b ≤ b·b, and b < a gives b·b ≤ b·a < a·a.
var AbsLessEqIffPowTwoLessEq = absLessEqIffPowTwoLessEqThm{family.Add(registry.ProofEntry{
	Name: "AbsLessEqIffPowTwoLessEq",
	Key:  "prop_b83500b5b4c16a62",
	Build: family.Theorem("∀x y:int. |x| ≤ |y| ⇔ x ^ 2 ≤ y ^ 2",
		func(a *Argument, x, y *Expr[Int]) {
			ax, ay := a.TermAs[Int]("|x|"), a.TermAs[Int]("|y|")
			sizeX := At(int_ring.AbsNonneg, x)
			sizeY := At(int_ring.AbsNonneg, y)
			squareX := a.Have(
				"x² is |x| · |x|",
				"x ^ 2 = |x| * |x|",
				By(At(SquareOfAbs, x), At(PowTwo, ax)))
			squareY := a.Have(
				"y² is |y| · |y|",
				"y ^ 2 = |y| * |y|",
				By(At(SquareOfAbs, y), At(PowTwo, ay)))
			a.Do(Simp(Fwd(squareX), Fwd(squareY)))
			a.Iff()
			a.Forward(
				"|x| ≤ |y|: |x|·|x| ≤ |x|·|y| ≤ |y|·|y|",
				func(a *Argument, below Fact) {
					first := a.Have(
						"scaling by |x|",
						"|x| * |x| ≤ |x| * |y|",
						By(sizeX, below, At(int_ring.LessEqMulLeft, ax, ax, ay)))
					second := a.Have(
						"scaling by |y|",
						"|x| * |y| ≤ |y| * |y|",
						By(sizeY, below, At(int_ring.LessEqMulLeft, ay, ax, ay), At(int_ring.MulSym, ay, ax)))
					a.Show(
						"the two bounds in a row",
						By(
							first,
							second,
							At(
								int_ring.LessEqTrans,
								a.TermAs[Int]("|x| * |x|"),
								a.TermAs[Int]("|x| * |y|"),
								a.TermAs[Int]("|y| * |y|"))))
				})
			a.Backward(
				"were |y| < |x|, then |y|·|y| ≤ |y|·|x| < |x|·|x|",
				func(a *Argument, squares Fact) {
					notBelow := a.SupposeNot()
					above := a.Have(
						"|y| < |x|",
						"|y| < |x|",
						By(notBelow, int_ring.NotLessEq))
					positive := a.Have(
						"so |x| is positive",
						"&0 < |x|",
						By(sizeY, above, int_ring.LessEqLessThanTrans))
					first := a.Have(
						"scaling by |y|",
						"|y| * |y| ≤ |y| * |x|",
						By(sizeY, above, int_ring.LessEqOfLessThan, At(int_ring.LessEqMulLeft, ay, ay, ax)))
					second := a.Have(
						"scaling by |x|",
						"|y| * |x| < |x| * |x|",
						By(positive, above, At(int_ring.LessThanMulLeft, ax, ay, ax), At(int_ring.MulSym, ax, ay)))
					a.Show(
						"against |x|·|x| ≤ |y|·|y|",
						By(squares, first, second, int_ring.LessEqLessThanTrans, int_ring.NotLessEq))
				})
		}),
})}
