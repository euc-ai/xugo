package finite_spectral_geometry

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/real/real_exp_log"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_pow"
	"github.com/euc-ai/xugo/library/proofs/real/real_rpow"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/registry"
)

// The real inequalities behind the price of a direct sum: a real power commutes with a natural
// one, a comparison survives subexponential factors raised to a fixed power, and a binomial row
// whose terms and whose sum bound the same power pins its base down.

// RpowPowBase — raising xⁿ to a real power is raising x to it and then to the n-th power: both
// are x to the product of the two exponents.
var RpowPowBase = rpowPowBaseThm{family.Add(registry.ProofEntry{
	Name: "RpowPowBase",
	Key:  "prop_fb9f08251fee4e30",
	Build: family.Theorem(Statement{
		Binders:    "∀x a:real. ∀n:num.",
		Hypotheses: []string{"&0 ≤ x"},
		Conclusion: "real_rpow(x ^ n, a) = real_rpow(x, a) ^ n",
	}, func(arg *Argument, x, a *Expr[Real], n *Expr[Nat], nonnegative Fact) {
		natural := arg.TermAs[Real]("&n")
		arg.Show(
			"both sides are x to the power a times n",
			ByArith(
				nonnegative,
				real_rpow.RpowNonneg.At(x, a),
				real_rpow.RpowNat.At(x, n),
				real_rpow.RpowNat.At(arg.TermAs[Real]("real_rpow(x, a)"), n),
				real_rpow.RpowRpow.At(x, natural, a),
				real_rpow.RpowRpow.At(x, a, natural)))
	}),
})}

// RpowSubexponentialFactorsKeepOrder — a ≤ b for positive b when, for every ε > 0, some positive
// power aⁿ is at most k^w·bⁿ with log k ≤ εn: a strict gap would make n·(log a − log b) at most
// w·log k, which a small enough ε keeps below half the gap times n.
var RpowSubexponentialFactorsKeepOrder = rpowSubexponentialFactorsKeepOrderThm{family.Add(registry.ProofEntry{
	Name: "RpowSubexponentialFactorsKeepOrder",
	Key:  "prop_595641b49af70159",
	Build: family.Theorem(Statement{
		Binders: "∀a b w:real.",
		Hypotheses: []string{
			"&0 < b",
			"&0 < w",
			"∀e:real. &0 < e ⇒ ∃n k:num. 0 < n ∧ 0 < k ∧ log(&k) ≤ e * &n ∧ a ^ n ≤ real_rpow(&k, w) * b ^ n",
		},
		Conclusion: "a ≤ b",
	}, func(arg *Argument, a, b, w *Expr[Real], bPositive, wPositive, smallFactors Fact) {
		above := arg.SupposeNot()
		aPositive := arg.Have(
			"a lies above the positive b",
			"&0 < a",
			ByArith(above, bPositive))
		logGap := arg.Have(
			"the logarithm keeps the strict order",
			"log(b) < log(a)",
			ByArith(aPositive, bPositive, above, real_exp_log.LogLessIff.At(b, a)))
		allowance := arg.TermAs[Real]("(log(a) - log(b)) / (&2 * w)")
		allowancePositive := arg.Have(
			"half the logarithmic gap, divided by w, is a positive allowance",
			"&0 < (log(a) - log(b)) / (&2 * w)",
			ByArith(logGap, wPositive))
		n, _, chosen := arg.Obtain2As[Nat, Nat](
			"choose a power whose factor costs at most the allowance per degree",
			"∃n k:num. "+
				"    0 < n ∧ "+
				"    0 < k ∧ "+
				"    log(&k) ≤ (log(a) - log(b)) / (&2 * w) * &n ∧ "+
				"    a ^ n ≤ real_rpow(&k, w) * b ^ n",
			By(smallFactors.At(allowance), allowancePositive))
		count := arg.TermAs[Real]("&k")
		factor := arg.TermAs[Real]("real_rpow(&k, w)")
		bPower := arg.TermAs[Real]("b ^ n")
		powersPositive := arg.Have(
			"the two powers are positive",
			"&0 < a ^ n ∧ &0 < b ^ n",
			ByArith(aPositive, bPositive, real_pow.PowPos.At(a, n), real_pow.PowPos.At(b, n)))
		factorPositive := arg.Have(
			"the factor k^w is positive",
			"&0 < &k ∧ &0 < real_rpow(&k, w)",
			ByArith(chosen, real_rpow.RpowPositive.At(count, w)))
		boundPositive := arg.Have(
			"so is the bound k^w·bⁿ",
			"&0 < real_rpow(&k, w) * b ^ n",
			ByArith(factorPositive, powersPositive, real_order_ring.MulPos.At(factor, bPower)))
		logBound := arg.Have(
			"take logarithms of aⁿ ≤ k^w·bⁿ",
			"&n * log(a) ≤ w * log(&k) + &n * log(b)",
			ByArith(
				chosen,
				aPositive,
				bPositive,
				powersPositive,
				factorPositive,
				boundPositive,
				real_exp_log.LogLessIff.At(arg.TermAs[Real]("real_rpow(&k, w) * b ^ n"), arg.TermAs[Real]("a ^ n")),
				real_exp_log.LogPow.At(a, n),
				real_exp_log.LogPow.At(b, n),
				real_rpow.LogRpow.At(count, w),
				real_exp_log.LogMul.At(factor, bPower)))
		arg.Show(
			"the factor then costs the whole gap, more than the half it is allowed",
			ByArith(logBound, chosen, logGap, wPositive))
	}),
})}

// BinomialRowSqueeze — for nonnegative a, b, d and positive w: if, in every positive degree n,
// each term of the binomial row of (a + b)ⁿ raised to the power w is at most (dⁿ)^w, and (dⁿ)^w is
// at most the sum of those powers, then d = a + b. The n + 1 terms give (a + b)ⁿ ≤ (n + 1)·dⁿ and
// d^(wn) ≤ (n + 1)·(a + b)^(wn), and a factor polynomial in n does not survive the n-th root.
var BinomialRowSqueeze = binomialRowSqueezeThm{family.Add(registry.ProofEntry{
	Name: "BinomialRowSqueeze",
	Key:  "prop_69097ff9eda6e01",
	Build: family.Sections(Statement{
		Binders: "∀a b d w:real.",
		Hypotheses: []string{
			"&0 ≤ a",
			"&0 ≤ b",
			"&0 ≤ d",
			"&0 < w",
			"∀n:num. " +
				"    0 < n ⇒ " +
				"    (∀k:num. k ∈ 0 .. n ⇒ real_rpow(«binomial term»(a, b, n, k), w) ≤ real_rpow(d ^ n, w)) ∧ " +
				"    real_rpow(d ^ n, w) ≤ Σ_{k∈0 .. n} real_rpow(«binomial term»(a, b, n, k), w)",
		},
		Conclusion: "d = a + b",
		Abbrev: Abbrev{
			{Name: "binomial term", Text: "λa b:real. λn k:num. " +
				"    &binomial(n,k) * real_pow(a,k) * real_pow(b,n-k)"},
		},
	},
		func(ctx *Script, headline string) *GoalStackNode {
			// In one degree the row's terms bound (a + b)ⁿ by n + 1 copies of dⁿ, and its sum
			// bounds d^(wn) by n + 1 copies of (a + b)^(wn).
			rowPowerBounds := ctx.Lemma(Statement{
				Binders: "∀a b d w:real. ∀n:num.",
				Hypotheses: []string{
					"&0 ≤ a",
					"&0 ≤ b",
					"&0 ≤ d",
					"&0 < w",
					"∀k:num. k ∈ 0 .. n ⇒ real_rpow(«binomial term»(a, b, n, k), w) ≤ real_rpow(d ^ n, w)",
					"real_rpow(d ^ n, w) ≤ Σ_{k∈0 .. n} real_rpow(«binomial term»(a, b, n, k), w)",
				},
				Conclusion: "(a + b) ^ n ≤ &(n + 1) * d ^ n ∧ " +
					"real_rpow(d, w) ^ n ≤ &(n + 1) * real_rpow(a + b, w) ^ n",
			},
				func(
					arg *Argument,
					a, b, d, w *Expr[Real],
					n *Expr[Nat],
					aNonnegative, bNonnegative, dNonnegative, wPositive, termsBelow, sumAbove Fact,
				) {
					zero := arg.TermAs[Nat]("0")
					row := arg.TermAs[Set[Nat]]("0 .. n")
					rowFinite := arg.Have(
						"the row is finite",
						"finite(0 .. n)",
						By(num_segment.Finite.At(zero, n)))
					rowSize := arg.Have(
						"the row has n + 1 places",
						"card(0 .. n) = n + 1",
						ByArith(num_segment.Card.At(zero, n)))
					expansion := arg.Have(
						"the binomial theorem sums the row to (a + b)ⁿ",
						"(a + b) ^ n = Σ_{k∈0 .. n} «binomial term»(a, b, n, k)",
						By(real_pow.BinomialExpansion.At(n, a, b)))
					arg.Show(
						"the terms bound the sum, and the sum bounds the power",
						SplitConj(
							Case(
								"each term is at most dⁿ, so the n + 1 terms sum to at most (n + 1)·dⁿ",
								Derive(func(arg *Argument) {
									dPower := arg.TermAs[Real]("d ^ n")
									dPowerNonnegative := arg.Have(
										"dⁿ is nonnegative",
										"&0 ≤ d ^ n",
										By(dNonnegative, real_pow.PowNonneg.At(d, n)))
									termsAtMostPower := arg.Have(
										"the w-th power is increasing, so each term is at most dⁿ",
										"∀k:num. k ∈ 0 .. n ⇒ «binomial term»(a, b, n, k) ≤ d ^ n",
										Derive(func(arg *Argument) {
											k := arg.FixAs[Nat]()
											inRow := arg.Assume()
											arg.Show(
												"a term above dⁿ would have the larger w-th power",
												ByArith(
													termsBelow.At(k),
													inRow,
													wPositive,
													dPowerNonnegative,
													real_rpow.RpowLessBase.At(
														dPower,
														arg.TermAs[Real]("«binomial term»(a, b, n, k)"),
														w)))
										}))
									arg.Show(
										"the row sums to (a + b)ⁿ",
										ByArith(
											rowFinite,
											rowSize,
											expansion,
											termsAtMostPower,
											real_sum.Bound.At(
												row,
												arg.TermAs[Fun[Nat, Real]]("λk:num. «binomial term»(a, b, n, k)"),
												dPower)))
								})),
							Case(
								"each term is at most (a + b)ⁿ, so d^(wn) is at most (n + 1)·(a + b)^(wn)",
								Derive(func(arg *Argument) {
									sumPower := arg.TermAs[Real]("(a + b) ^ n")
									termsNonnegative := arg.Have(
										"every term of the row is nonnegative",
										"∀k:num. k ∈ 0 .. n ⇒ &0 ≤ «binomial term»(a, b, n, k)",
										Derive(func(arg *Argument) {
											k := arg.FixAs[Nat]()
											arg.Assume()
											arg.Show(
												"a count times two nonnegative powers",
												ByArith(
													aNonnegative,
													bNonnegative,
													real_pow.PowNonneg.At(a, k),
													real_pow.PowNonneg.At(b, arg.TermAs[Nat]("n - k"))))
										}))
									powersAtMostSum := arg.Have(
										"a nonnegative term is at most the sum of the row, so its w-th power is at most that of (a + b)ⁿ",
										"∀k:num. k ∈ 0 .. n ⇒ real_rpow(«binomial term»(a, b, n, k), w) ≤ real_rpow((a + b) ^ n, w)",
										Derive(func(arg *Argument) {
											k := arg.FixAs[Nat]()
											inRow := arg.Assume()
											term := arg.TermAs[Real]("«binomial term»(a, b, n, k)")
											termAtMostSum := arg.Have(
												"the term is at most the sum of the row",
												"«binomial term»(a, b, n, k) ≤ (a + b) ^ n",
												ByArith(
													rowFinite,
													termsNonnegative,
													expansion,
													inRow,
													real_sum.TermBound.At(
														row,
														arg.TermAs[Fun[Nat, Real]]("λk:num. «binomial term»(a, b, n, k)"),
														sumPower,
														k)))
											arg.Show(
												"the w-th power is increasing on nonnegative reals",
												By(
													termsNonnegative.At(k),
													inRow,
													wPositive,
													termAtMostSum,
													real_rpow.RpowLessEqBase.At(term, sumPower, w)))
										}))
									powersSum := arg.Have(
										"the n + 1 powers sum to at most (n + 1)·((a + b)ⁿ)^w",
										"Σ_{k∈0 .. n} real_rpow(«binomial term»(a, b, n, k), w) ≤ &(n + 1) * real_rpow((a + b) ^ n, w)",
										ByArith(
											rowFinite,
											rowSize,
											powersAtMostSum,
											real_sum.Bound.At(
												row,
												arg.TermAs[Fun[Nat, Real]]("λk:num. real_rpow(«binomial term»(a, b, n, k), w)"),
												arg.TermAs[Real]("real_rpow((a + b) ^ n, w)"))))
									sum := arg.TermAs[Real]("a + b")
									arg.Show(
										"the w-th power commutes with the n-th",
										ByArith(
											aNonnegative,
											bNonnegative,
											dNonnegative,
											sumAbove,
											powersSum,
											At(RpowPowBase, d, w, n),
											At(RpowPowBase, sum, w, n)))
								})),
						))
				})
			return ctx.Theorem(headline, func(
				arg *Argument,
				a, b, d, w *Expr[Real],
				aNonnegative, bNonnegative, dNonnegative, wPositive, rowBounds Fact,
			) {
				sum := arg.TermAs[Real]("a + b")
				one := arg.TermAs[Nat]("1")
				powerBounds := arg.Have(
					"in every positive degree both comparisons hold",
					Statement{
						Binders:    "∀n:num.",
						Hypotheses: []string{"0 < n"},
						Conclusion: "(a + b) ^ n ≤ &(n + 1) * d ^ n ∧ " +
							"real_rpow(d, w) ^ n ≤ &(n + 1) * real_rpow(a + b, w) ^ n",
					},
					Derive(func(arg *Argument) {
						n := arg.FixAs[Nat]()
						positive := arg.Assume()
						arg.Show(
							"the row bounds of degree n",
							By(
								rowBounds.At(n),
								positive,
								aNonnegative,
								bNonnegative,
								dNonnegative,
								wPositive,
								At(rowPowerBounds, a, b, d, w, n)))
					}))
				sumRate := arg.Have(
					"(a + b)ⁿ is at most n + 1 copies of dⁿ",
					"∀n:num. 0 < n ⇒ ∃k:num. 0 < k ∧ k ≤ suc(n) ^ 1 ∧ (a + b) ^ n ≤ &k * d ^ n",
					Derive(func(arg *Argument) {
						n := arg.FixAs[Nat]()
						positive := arg.Assume()
						arg.Take(arg.TermAs[Nat]("suc(n)"))
						arg.Show(
							"take k = n + 1",
							ByArith(powerBounds.At(n), positive))
					}))
				sumAtMost := arg.Have(
					"a polynomial factor does not survive the n-th root",
					"a + b ≤ d",
					ByArith(sumRate, dNonnegative, real_exp_log.PolynomialFactorsKeepOrder.At(one, sum, d)))
				powerRate := arg.Have(
					"(d^w)ⁿ is at most n + 1 copies of ((a + b)^w)ⁿ",
					Statement{
						Binders:    "∀n:num.",
						Hypotheses: []string{"0 < n"},
						Conclusion: "∃k:num. 0 < k ∧ k ≤ suc(n) ^ 1 ∧ real_rpow(d, w) ^ n ≤ &k * real_rpow(a + b, w) ^ n",
					},
					Derive(func(arg *Argument) {
						n := arg.FixAs[Nat]()
						positive := arg.Assume()
						arg.Take(arg.TermAs[Nat]("suc(n)"))
						arg.Show(
							"take k = n + 1",
							ByArith(powerBounds.At(n), positive))
					}))
				powerAtMost := arg.Have(
					"nor does it at the w-th powers",
					"real_rpow(d, w) ≤ real_rpow(a + b, w)",
					ByArith(
						powerRate,
						real_rpow.RpowNonneg.At(sum, w),
						real_exp_log.PolynomialFactorsKeepOrder.At(
							one,
							arg.TermAs[Real]("real_rpow(d, w)"),
							arg.TermAs[Real]("real_rpow(a + b, w)"))))
				arg.Show(
					"a + b below d would put its w-th power strictly below d's",
					ByArith(
						aNonnegative,
						bNonnegative,
						wPositive,
						sumAtMost,
						powerAtMost,
						real_rpow.RpowLessBase.At(sum, d, w)))
			})
		}),
})}
