// nat_logs.go — logarithms of natural numbers read as reals: a product of
// positive naturals, a power times a positive factor, the eventual bound
// on the logarithm of a power whose exponent grows by blocks, and the
// order of two bases whose powers compare up to a subexponential count.

package real_exp_log

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_div_mod"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/real/real_archimedean"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_polynomial"
	"github.com/euc-ai/xugo/library/proofs/real/real_pow"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/proofs/real/tower/real_construction"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/registry"
)

// LogOfNatMul — the logarithm of a product of positive naturals is the sum
// of their logarithms.
var LogOfNatMul = logOfNatMulThm{family.Add(registry.ProofEntry{
	Name: "LogOfNatMul",
	Key:  "prop_230c7d28788204af",
	Build: family.Theorem(Statement{
		Binders:    "∀k l:num.",
		Hypotheses: []string{"0 < k", "0 < l"},
		Conclusion: "log(&(k * l)) = log(&k) + log(&l)",
	}, func(arg *Argument, k, l *Expr[Nat], kPositive, lPositive Fact) {
		distribute := arg.Have(
			"the logarithm adds over positive real factors",
			"log(&k * &l) = log(&k) + log(&l)",
			ByArith(kPositive, lPositive, At(LogMul, arg.TermAs[Real]("&k"), arg.TermAs[Real]("&l"))))
		arg.Show(
			"the real number of a product of naturals is the product",
			By(Normalized, distribute, At(real_construction.OfNumMul, k, l)))
	}),
})}

// LogOfNatPowMul — the logarithm of k^q·B, for positive naturals k and B, is
// q·log k + log B.
var LogOfNatPowMul = logOfNatPowMulThm{family.Add(registry.ProofEntry{
	Name: "LogOfNatPowMul",
	Key:  "prop_ece39ca874ebb823",
	Build: family.Theorem(Statement{
		Binders:    "∀k B q:num.",
		Hypotheses: []string{"0 < k", "0 < B"},
		Conclusion: "log(&(k ^ q * B)) = &q * log(&k) + log(&B)",
	}, func(arg *Argument, k, B, q *Expr[Nat], kPositive, BPositive Fact) {
		powerPositive := arg.Have(
			"k^q is positive",
			"0 < k ^ q",
			ByArith(kPositive, At(nat_order.PowPositive, k, q)))
		product := arg.Have(
			"the real number of a product of naturals is the product",
			"real_of_num(k ^ q * B) = real_of_num(k ^ q) * real_of_num(B)",
			By(At(real_construction.OfNumMul, arg.TermAs[Nat]("k ^ q"), B)))
		logPower := arg.Have(
			"the logarithm of a power",
			"log(&(k ^ q)) = &q * log(&k)",
			ByArith(kPositive, At(real_pow.OfNumPow, k, q), At(LogPow, arg.TermAs[Real]("&k"), q)))
		logProduct := arg.Have(
			"the logarithm of a product",
			"log(&(k ^ q) * &B) = log(&(k ^ q)) + log(&B)",
			ByArith(BPositive, powerPositive, At(LogMul, arg.TermAs[Real]("&(k ^ q)"), arg.TermAs[Real]("&B"))))
		arg.Show(
			"combine the two logarithm laws",
			By(Normalized, product, logPower, logProduct))
	}),
})}

// LogBlockPowerEventuallyBounded — when log k is at most (e/2)·p, the
// logarithm of k^div(n, p)·B is eventually at most e·n: the complete blocks
// of length p use at most half the budget, and the residue factor B fits in
// the other half once n is large.
var LogBlockPowerEventuallyBounded = logBlockPowerEventuallyBoundedThm{family.Add(registry.ProofEntry{
	Name: "LogBlockPowerEventuallyBounded",
	Key:  "prop_eecba4c8e8e39e61",
	Build: family.Theorem(Statement{
		Binders:    "∀p k B:num. ∀e:real.",
		Hypotheses: []string{"0 < k", "0 < B", "&0 < e", "log(&k) ≤ e / &2 * &p"},
		Conclusion: "∃N:num. ∀n:num. N ≤ n ⇒ log(&(k ^ div(n, p) * B)) ≤ e * &n",
	}, func(arg *Argument, p, k, B *Expr[Nat], e *Expr[Real],
		kPositive, residuePositive, tolerancePositive, perBlock Fact) {
		half := arg.TermAs[Real]("e / &2")
		halfPositive := arg.Have(
			"half the rate is positive",
			"&0 < e / &2",
			ByArith(tolerancePositive))
		N, residueBudget := arg.ObtainAs[Nat](
			"an index whose half budget absorbs the residue factor",
			"∃N:num. log(&B) < &N * (e / &2)",
			By(halfPositive, At(real_archimedean.Archimedean, half, arg.TermAs[Real]("log(&B)"))))
		arg.Take(N)
		n := arg.FixAs[Nat]("n")
		late := arg.Assume()
		q := arg.TermAs[Nat]("div(n, p)")
		qReal := arg.TermAs[Real]("&div(n, p)")
		nReal := arg.TermAs[Real]("&n")
		wholeBlocks := arg.Have(
			"the complete blocks use at most n factors",
			"real_of_num(p * div(n, p)) ≤ real_of_num(n)",
			ByArith(At(nat_div_mod.DivMulLessEq, n, p)))
		wholeBlocksReal := arg.Have(
			"the same bound as a real product",
			"real_of_num(p) * real_of_num(div(n, p)) ≤ real_of_num(n)",
			ByArith(wholeBlocks, At(real_construction.OfNumMul, p, q)))
		repeated := arg.Have(
			"the logarithmic cost of the complete blocks",
			"&div(n, p) * log(&k) ≤ &div(n, p) * (e / &2 * &p)",
			ByArith(
				perBlock,
				At(
					real_order_ring.LessEqMulLeft,
					qReal,
					arg.TermAs[Real]("log(&k)"),
					arg.TermAs[Real]("e / &2 * &p"))))
		blockBudget := arg.Have(
			"the complete blocks use at most half the budget",
			"e / &2 * (&p * &div(n, p)) ≤ e / &2 * &n",
			ByArith(
				wholeBlocksReal,
				halfPositive,
				At(real_order_ring.LessEqMulLeft, half, arg.TermAs[Real]("&p * &div(n, p)"), nReal)))
		tailBudget := arg.Have(
			"the half budget at N is at most the one at n",
			"e / &2 * &N ≤ e / &2 * &n",
			ByArith(late, halfPositive, At(real_order_ring.LessEqMulLeft, half, arg.TermAs[Real]("&N"), nReal)))
		logarithm := arg.Have(
			"separate the complete blocks from the residue factor",
			"log(&(k ^ div(n, p) * B)) = &div(n, p) * log(&k) + log(&B)",
			By(kPositive, residuePositive, At(LogOfNatPowMul, k, B, q)))
		arg.Show(
			"add the two half budgets",
			ByArith(repeated, blockBudget, tailBudget, logarithm, residueBudget))
	}),
})}

// SubexponentialFactorsKeepOrder — for t ≥ 0, if at every rate e > 0 the n-th powers satisfy
// sⁿ ≤ k·tⁿ, for all large n, with a positive count k whose logarithm is at most e·n, then s ≤ t: a
// strict gap t < s grows the logarithms apart linearly, and half of that gap outgrows the logarithm of
// the count.
var SubexponentialFactorsKeepOrder = subexponentialFactorsKeepOrderThm{family.Add(registry.ProofEntry{
	Name: "SubexponentialFactorsKeepOrder",
	Key:  "prop_fe5f70f5ecad2f91",
	Build: family.Theorem(Statement{
		Binders: "∀s t:real.",
		Hypotheses: []string{
			"&0 ≤ t",
			"∀e:real. &0 < e ⇒ ∃N:num. ∀n:num. N ≤ n ⇒ ∃k:num. 0 < k ∧ log(&k) ≤ e * &n ∧ s ^ n ≤ &k * t ^ n",
		},
		Conclusion: "s ≤ t",
		Abbrev:     Abbrev{{Name: "logGap", Text: "λs t:real. (log(s) - log(t)) / &2"}},
	}, func(a *Argument, s, t *Expr[Real], nonnegative, rates Fact) {
		a.Cases(a.TermAs[Bool]("t < s"))
		a.When(
			"a strict gap contradicts the power bounds",
			func(gap *Argument, reversed Fact) {
				gap.Cases(gap.TermAs[Bool]("t = &0"))
				gap.When(
					"every positive power of the zero base vanishes",
					func(zero *Argument, tZero Fact) {
						N, eventual := zero.ObtainAs[Nat](
							"choose the threshold at rate one",
							"∃N:num. ∀n:num. N ≤ n ⇒ ∃k:num. 0 < k ∧ log(&k) ≤ &1 * &n ∧ s ^ n ≤ &k * t ^ n",
							By(rates.At(zero.TermAs[Real]("&1")), real_order_ring.ZeroLessThanOne))
						n := zero.TermAs[Nat]("suc(N)")
						_, bounded := zero.ObtainAs[Nat](
							"apply the bound at the successor of the threshold",
							"∃k:num. 0 < k ∧ log(&k) ≤ &1 * &suc(N) ∧ s ^ suc(N) ≤ &k * t ^ suc(N)",
							By(
								eventual.At(n),
								nat_order.LessThanSucIffLessEq.At(N, N),
								nat_order.LessEqRefl.At(N),
								nat_order.LessEqOfLessThan.At(N, n)))
						zero.Show(
							"the positive source power cannot be bounded by zero",
							ByArith(
								Normalized,
								tZero,
								nonnegative,
								reversed,
								bounded,
								nat_order.ZeroLessThanSuc.At(N),
								real_pow.ZeroPow.At(n),
								real_pow.PowPos.At(s, n)))
					})
				gap.Otherwise(
					"positive bases can be compared through their logarithms",
					func(positive *Argument, tNonzero Fact) {
						logOrder := positive.Have(
							"the logarithms preserve the strict gap",
							"log(t) < log(s)",
							ByArith(Normalized, tNonzero, nonnegative, reversed, LogLessIff.At(t, s)))
						N, eventual := positive.ObtainAs[Nat](
							"choose the threshold at half the logarithmic gap",
							"∃N:num. ∀n:num. N ≤ n ⇒ ∃k:num. 0 < k ∧ log(&k) ≤ «logGap»(s, t) * &n ∧ s ^ n ≤ &k * t ^ n",
							ByArith(Normalized, rates.At(positive.TermAs[Real]("«logGap»(s, t)")), logOrder))
						n := positive.TermAs[Nat]("suc(N)")
						k, bounded := positive.ObtainAs[Nat](
							"apply the bound at a positive exponent",
							"∃k:num. 0 < k ∧ log(&k) ≤ «logGap»(s, t) * &suc(N) ∧ s ^ suc(N) ≤ &k * t ^ suc(N)",
							By(
								eventual.At(n),
								nat_order.LessThanSucIffLessEq.At(N, N),
								nat_order.LessEqRefl.At(N),
								nat_order.LessEqOfLessThan.At(N, n)))
						zero := positive.TermAs[Nat]("0")
						logCost := positive.Have(
							"multiplying by the exponent leaves a strict logarithmic gap",
							"&suc(N) * («logGap»(s, t) + log(t)) < &suc(N) * log(s)",
							ByArith(
								Normalized,
								logOrder,
								nat_order.ZeroLessThanSuc.At(N),
								real_order_ring.OfNumLessThan.At(zero, n),
								real_order_ring.LessThanMulLeft.At(positive.TermAs[Real]("&suc(N)"),
									positive.TermAs[Real]("«logGap»(s, t) + log(t)"), positive.TermAs[Real]("log(s)"))))
						kReal := positive.TermAs[Real]("&k")
						target := positive.TermAs[Real]("t ^ suc(N)")
						strict := positive.Have(
							"the count fits within the gap between the powers",
							"&k * t ^ suc(N) < s ^ suc(N)",
							ByArith(
								Normalized,
								tNonzero,
								nonnegative,
								reversed,
								logCost,
								bounded,
								real_order_ring.OfNumLessThan.At(zero, k),
								real_pow.PowPos.At(t, n),
								real_pow.PowPos.At(s, n),
								real_order_ring.MulPos.At(kReal, target),
								LogMul.At(kReal, target),
								LogPow.At(t, n),
								LogPow.At(s, n),
								LogLessIff.At(
									positive.TermAs[Real]("&k * t ^ suc(N)"), positive.TermAs[Real]("s ^ suc(N)"))))
						positive.Show(
							"the strict inequality contradicts the bound",
							ByArith(Normalized, strict, bounded))
					})
			})
		a.Otherwise(
			"without a strict gap the bases are already ordered",
			func(ordered *Argument, noGap Fact) {
				ordered.Show(
					"the source base is at most the target base",
					ByArith(Normalized, noGap))
			})
	}),
})}

// PolynomialFactorsKeepOrder — if sⁿ ≤ k·tⁿ for every n > 0 with a positive count k at most (n + 1)^d,
// then s ≤ t: the logarithm of a count bounded by a polynomial in n falls below any rate e·n, so the
// factor is subexponential.
var PolynomialFactorsKeepOrder = polynomialFactorsKeepOrderThm{family.Add(registry.ProofEntry{
	Name: "PolynomialFactorsKeepOrder",
	Key:  "prop_ff58497edb06f958",
	Build: family.Sections(Statement{
		Binders: "∀d:num. ∀s t:real.",
		Hypotheses: []string{
			"&0 ≤ t",
			"∀n:num. 0 < n ⇒ ∃k:num. 0 < k ∧ k ≤ suc(n) ^ d ∧ s ^ n ≤ &k * t ^ n",
		},
		Conclusion: "s ≤ t",
	}, func(ctx *Script, headline string) *GoalStackNode {
		// A count bounded by (n + 1)^d has logarithm at most e·n for all large n: the polynomial is
		// dominated by the exponential at half the rate, and the constant by the other half.
		copyRate := ctx.Lemma(Statement{
			Binders:    "∀d:num. ∀e:real.",
			Hypotheses: []string{"&0 < e"},
			Conclusion: "∃N:num. ∀n k:num. N ≤ n ∧ 0 < k ∧ k ≤ suc(n) ^ d ⇒ log(&k) ≤ e * &n",
		}, func(a *Argument, d *Expr[Nat], e *Expr[Real], positive Fact) {
			polynomial := a.Have(
				"(x + 1)^d is a polynomial in x",
				"polynomial_function(λx:real. (x + &1) ^ d)",
				Derive(func(b *Argument) {
					identity := b.Have(
						"the identity is a polynomial",
						"polynomial_function(λx:real. x)",
						By(real_polynomial.Identity, functions.IdentityApply))
					shifted := b.Have(
						"so is x + 1",
						"polynomial_function(λx:real. x + &1)",
						By(
							identity,
							real_polynomial.Const.At(b.TermAs[Real]("&1")),
							real_polynomial.Add.At(
								b.TermAs[Fun[Real, Real]]("λx:real. x"),
								b.TermAs[Fun[Real, Real]]("λx:real. &1"))))
					b.Show(
						"and so is its d-th power",
						By(shifted, real_polynomial.Pow.At(b.TermAs[Fun[Real, Real]]("λx:real. x + &1"), d)))
				}))
			halfRate := a.Have(
				"half the rate is positive",
				"&0 < e / &2",
				ByArith(positive))
			_, dominated := a.ObtainAs[Real](
				"the exponential at half the rate dominates the polynomial up to a constant C",
				"∃C:real. ∀u:real. &0 ≤ u ⇒ |(u + &1) ^ d| ≤ C * exp(e / &2 * u)",
				By(polynomial, halfRate, ExpDominatesPolynomial),
				Named("C"))
			N, beyond := a.ObtainAs[Nat](
				"by the Archimedean property N half-rates exceed C",
				"∃N:num. C < &N * (e / &2)",
				By(halfRate, real_archimedean.Archimedean),
				Named("N"))
			a.Take(N)
			a.Show(
				"beyond N the count's logarithm is within the rate",
				Derive(func(b *Argument) {
					b.FixAs[Nat]("n")
					b.FixAs[Nat]("k")
					ranges := b.Conjuncts(
						b.Assume(),
						"n is at least N",
						"k is positive",
						"k is at most (n + 1)^d")
					halfExponent := b.TermAs[Real]("e / &2 * &n")
					cast := b.Have(
						"read the count bound in the reals",
						"&k ≤ (&n + &1) ^ d",
						ByArith(ranges[2], real_pow.OfNumPow, real_ring.OfNumSuc))
					constant := b.Have(
						"one half of the rate absorbs the constant",
						"C ≤ exp(e / &2 * &n)",
						ByArith(ranges[0], beyond, positive, ExpLowerBound.At(halfExponent)))
					polynomialBound := b.Have(
						"the other half dominates the polynomial",
						"&k ≤ C * exp(e / &2 * &n)",
						ByArith(cast, dominated.At(b.TermAs[Real]("&n"))))
					exponential := b.Have(
						"so the two halves together bound the count",
						"&k ≤ exp(e * &n)",
						ByArith(
							constant,
							polynomialBound,
							ExpPositive.At(halfExponent),
							ExpAdd.At(halfExponent, halfExponent)))
					countPositive := b.Have(
						"the count is positive in the reals",
						"&0 < &k",
						ByArith(ranges[1], real_order_ring.OfNumLessThan))
					notBelow := b.Have(
						"the exponential is not below the count",
						"¬(exp(e * &n) < &k)",
						By(exponential, real_order_ring.NotLessThan))
					notAbove := b.Have(
						"so, the logarithm being increasing, the rate is not below the count's logarithm",
						"¬(e * &n < log(&k))",
						By(
							notBelow,
							countPositive,
							ExpLog.At(b.TermAs[Real]("&k")),
							ExpLessIff.At(b.TermAs[Real]("e * &n"), b.TermAs[Real]("log(&k)"))))
					b.Show(
						"the count's logarithm is within the rate",
						By(notAbove, real_order_ring.NotLessThan))
				}))
		})

		return ctx.Theorem(headline, func(
			a *Argument,
			d *Expr[Nat],
			s, t *Expr[Real],
			nonnegative, bounds Fact,
		) {
			rates := a.Have(
				"every positive rate eventually bounds the logarithm of the counts",
				"∀e:real. &0 < e ⇒ ∃N:num. ∀n:num. N ≤ n ⇒ ∃k:num. 0 < k ∧ log(&k) ≤ e * &n ∧ s ^ n ≤ &k * t ^ n",
				Derive(func(b *Argument) {
					e := b.FixAs[Real]("e")
					positive := b.Assume()
					_, eventually := b.ObtainAs[Nat](
						"choose the threshold for the rate",
						"∃N:num. ∀n k:num. N ≤ n ∧ 0 < k ∧ k ≤ suc(n) ^ d ⇒ log(&k) ≤ e * &n",
						By(positive, At(copyRate, d, e)),
						Named("N"))
					b.Take(b.TermAs[Nat]("suc(N)"))
					n := b.FixAs[Nat]("n")
					late := b.Assume()
					sizes := b.Have(
						"n is positive and at least N",
						"0 < n ∧ N ≤ n",
						ByArith(late))
					k, bounded := b.ObtainAs[Nat](
						"choose the count for the n-th powers",
						"∃k:num. 0 < k ∧ k ≤ suc(n) ^ d ∧ s ^ n ≤ &k * t ^ n",
						By(sizes, bounds.At(n)),
						Named("k"))
					b.Take(k)
					count := b.Conjuncts(
						bounded,
						"k is positive",
						"k is at most (n + 1)^d",
						"k copies of the n-th power of t bound that of s")
					b.Show(
						"the same count has its logarithm within the rate",
						By(count[0], count[2], sizes, count[1], eventually.At(n, k)))
				}))
			a.Show(
				"a subexponential factor cannot reverse the order",
				By(nonnegative, rates, SubexponentialFactorsKeepOrder))
		})
	}),
})}
