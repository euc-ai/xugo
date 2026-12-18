package tensor_rational_modular

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_div_rem"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_divides"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/real/real_int"
	"github.com/euc-ai/xugo/library/proofs/real/real_sgn_abs"
	"github.com/euc-ai/xugo/library/registry"
)

// VanishingIntegerSum: a finite sum of integers vanishes when its terms lie within e of real numbers whose
// sum vanishes and the total error card(S) · e is below one — the integer sum is then an integer of
// absolute value below one.
var VanishingIntegerSum = vanishingIntegerSumThm{family.Add(registry.ProofEntry{
	Name: "VanishingIntegerSum",
	Key:  "prop_b8cdf18fd1dbc8cc",
	Build: family.Theorem(Statement{
		Binders: "∀S:set(A). ∀F:(A → int). ∀G:(A → real). ∀e:real.",
		Hypotheses: []string{
			"finite(S)",
			"∀x:A. x ∈ S ⇒ |real_of_int(F(x)) - G(x)| ≤ e",
			"sum(S, G) = &0",
			"&card(S) * e < &1",
		},
		Conclusion: "sum(S, F) = 0",
	},
		func(
			a *Argument,
			S *Expr[Set[A]],
			F *Arrow[A, Int],
			G *Arrow[A, Real],
			e *Expr[Real],
			finiteS, near, vanishing, small Fact,
		) {
			total := a.Have(
				"the differences sum to at most card(S) · e in absolute value",
				"|Σ_{x∈S} (real_of_int(F(x)) - G(x))| ≤ &card(S) * e",
				By(
					finiteS,
					near,
					real_sum.TriangleBound.At(S, a.TermAs[Fun[A, Real]]("λx:A. real_of_int(F(x)) - G(x)"), e)),
			)
			embedded := a.Have(
				"the sum of the integers, read in ℝ",
				"Σ_{x∈S} real_of_int(F(x)) = real_of_int(sum(S, F))",
				By(finiteS, real_int.IntSumBridge),
			)
			difference := a.Have(
				"as the real sum vanishes, the differences sum to the integer sum",
				"Σ_{x∈S} (real_of_int(F(x)) - G(x)) = real_of_int(sum(S, F))",
				ByArith(
					embedded,
					finiteS,
					vanishing,
					real_sum.Sub.At(S, a.TermAs[Fun[A, Real]]("λx:A. real_of_int(F(x))"), G)),
			)
			belowOne := a.Have(
				"so the integer sum is below one in absolute value",
				"|real_of_int(sum(S, F))| < &1",
				ByArith(total, small, difference),
			)
			zero := a.Have(
				"an integer of absolute value below one is zero",
				"real_of_int(sum(S, F)) = &0",
				By(belowOne, real_int.RepresentativeIsInteger, real_int.IntegerAbsLessOne),
			)
			a.Show(
				"read back in ℤ",
				By(
					Normalized,
					zero,
					real_int.RepresentativeInjective.At(a.TermAs[Int]("sum(S, F)"), a.TermAs[Int]("0")),
					real_int.OfNumBridge.At(a.TermAs[Nat]("0"))),
			)
		}),
})}

// RoundedRowKernel: a row B of integers that rounds a real multiple r · P of an integer row P, each entry
// within e, annihilates every vector of coordinates −1, 0 and 1 that P annihilates, once the total error
// card(S) · e is below one.
var RoundedRowKernel = roundedRowKernelThm{family.Add(registry.ProofEntry{
	Name: "RoundedRowKernel",
	Key:  "prop_829c845fc6661164",
	Build: family.Theorem(Statement{
		Binders: "∀S:set(A). ∀P B v:(A → int). ∀r e:real.",
		Hypotheses: []string{
			"finite(S)",
			"∀j:A. j ∈ S ⇒ -1 ≤ v(j) ∧ v(j) ≤ 1 ∧ |real_of_int(B(j)) - r * real_of_int(P(j))| ≤ e",
			"Σ_{j∈S} P(j) * v(j) = 0",
			"&card(S) * e < &1",
		},
		Conclusion: "Σ_{j∈S} B(j) * v(j) = 0",
	},
		func(
			a *Argument,
			S *Expr[Set[A]],
			P, B, v *Arrow[A, Int],
			r, e *Expr[Real],
			finiteS, rounded, exact, small Fact,
		) {
			termwise := a.Have(
				"each term B(j) · v(j) is within e of r · P(j) · v(j)",
				"∀j:A. j ∈ S ⇒ |real_of_int((λj:A. B(j) * v(j))(j)) - (λj:A. r * real_of_int(P(j) * v(j)))(j)| ≤ e",
				Derive(func(b *Argument) {
					j := b.FixAs[A]("j")
					inS := b.Assume()
					sign := b.Have(
						"the coordinate v(j) is at most one in absolute value",
						"|real_of_int(v(j))| ≤ &1",
						Derive(func(c *Argument) {
							interval := c.Have(
								"−1 ≤ v(j) ≤ 1, read in ℝ",
								"-&1 ≤ real_of_int(v(j)) ∧ real_of_int(v(j)) ≤ &1",
								By(
									Normalized,
									inS,
									rounded.At(j),
									real_int.LessEqBridge.At(c.TermAs[Int]("-1"), c.TermAs[Int]("v(j)")),
									real_int.LessEqBridge.At(c.TermAs[Int]("v(j)"), c.TermAs[Int]("1")),
									real_int.OfNumBridge.At(c.TermAs[Nat]("1")),
									real_int.NegBridge.At(c.TermAs[Int]("1"))),
							)
							c.Show(
								"an interval about zero bounds the absolute value",
								By(interval, real_sgn_abs.AbsBounds.At(c.TermAs[Real]("real_of_int(v(j))"), c.TermAs[Real]("&1"))),
							)
						}),
					)
					factored := b.Have(
						"the error of the term is the error of the entry times v(j)",
						"real_of_int(B(j) * v(j)) - r * real_of_int(P(j) * v(j)) = "+
							"(real_of_int(B(j)) - r * real_of_int(P(j))) * real_of_int(v(j))",
						Simp(Fwd(real_int.MulBridge)),
						ByArith(Normalized),
					)
					b.Show(
						"an error of at most e times a factor of at most one",
						ByArith(
							Normalized,
							inS,
							rounded.At(j),
							sign,
							factored,
							real_sgn_abs.AbsMul.At(
								b.TermAs[Real]("real_of_int(B(j)) - r * real_of_int(P(j))"),
								b.TermAs[Real]("real_of_int(v(j))"))),
					)
				}),
			)
			exactReal := a.Have(
				"the exact row annihilates v in ℝ",
				"Σ_{j∈S} real_of_int(P(j) * v(j)) = &0",
				By(
					finiteS,
					exact,
					real_int.IntSumBridge.At(S, a.TermAs[Fun[A, Int]]("λj:A. P(j) * v(j)")),
					real_int.OfNumBridge.At(a.TermAs[Nat]("0"))),
			)
			scaledReal := a.Have(
				"and so does its multiple by r",
				"Σ_{j∈S} r * real_of_int(P(j) * v(j)) = &0",
				ByArith(
					Normalized,
					exactReal,
					real_sum.ScalarLeft.At(r, a.TermAs[Fun[A, Real]]("λj:A. real_of_int(P(j) * v(j))"), S)),
			)
			a.Show(
				"the integer terms B(j) · v(j) stay within e of a vanishing real sum",
				By(
					finiteS,
					small,
					termwise,
					scaledReal,
					VanishingIntegerSum.At(S,
						a.TermAs[Fun[A, Int]]("λj:A. B(j) * v(j)"),
						a.TermAs[Fun[A, Real]]("λj:A. r * real_of_int(P(j) * v(j))"),
						e)),
			)
		}),
})}

// SignParity: an odd multiple of an integer of absolute value at most one is even only when that integer is
// zero, since 2 then divides it.
var SignParity = signParityThm{family.Add(registry.ProofEntry{
	Name: "SignParity",
	Key:  "prop_1c3926563b70979f",
	Build: family.Theorem(Statement{
		Binders: "∀d x z:int.",
		Hypotheses: []string{
			"¬(2 ∣ d)",
			"-1 ≤ x",
			"x ≤ 1",
			"d * x = 2 * z",
		},
		Conclusion: "x = 0",
	},
		func(a *Argument, d, x, z *Expr[Int], odd, lower, upper, even Fact) {
			productEven := a.Have(
				"2 divides d · x",
				"2 ∣ d * x",
				Simp(Fwd(int_divides.IntDividesDef)),
				Witness(z),
				By(even),
			)
			xEven := a.Have(
				"so 2 divides x, as d is odd",
				"2 ∣ x",
				By(odd, productEven, int_div_rem.TwoDividesProduct.At(d, x)),
			)
			_, half := a.UnpackAs[Int](a.Simplified(xEven, Fwd(int_divides.IntDividesDef)), "y")
			a.Show(
				"the only even integer between −1 and 1 is 0",
				ByArith(upper, lower, half))
		}),
})}
