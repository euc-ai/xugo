// exp_bounds.go — the exponential above its tangent line at 0 everywhere,
// the derivative of e^(−t), and (1 − t/n)^n approximating e^(−t) from below.

package real_exp_log

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/real/real_derivative"
	"github.com/euc-ai/xugo/library/proofs/real/real_pow"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/registry"
)

// ExpTangent — the exponential lies above its tangent line at zero: for
// x ≥ 0 the exponential series gives the bound, and for x < 0 the mean
// value theorem on ⟦x, 0⟧ writes 1 − eˣ as e^z·(−x) with z < 0, where
// e^z < 1.
var ExpTangent = expTangentThm{family.Add(registry.ProofEntry{
	Name: "ExpTangent",
	Key:  "prop_626f077dac50ae91",
	Build: family.Theorem("∀x:real. &1 + x ≤ exp(x)",
		func(a *Argument, x *Expr[Real]) {
			exp := a.TermAs[Fun[Real, Real]]("real_exp")
			zero := a.TermAs[Real]("&0")
			a.Cases(a.TermAs[Bool]("&0 ≤ x"))
			a.When(
				"for x ≥ 0 the exponential series already bounds eˣ below by 1 + x",
				func(b *Argument, nonnegative Fact) {
					b.Show(
						"the series bound",
						By(nonnegative, ExpLowerBound))
				})
			a.Otherwise(
				"for x < 0 the mean value theorem runs on ⟦x, 0⟧",
				func(b *Argument, notNonnegative Fact) {
					negative := b.Have(
						"x lies to the left of zero",
						"x < &0",
						ByArith(notNonnegative))
					continuous := b.Have(
						"the exponential is continuous on ⟦x, 0⟧, being differentiable everywhere",
						"real_continuous_on(⟦x, &0⟧, exp)",
						By(
							ExpDerivative,
							real_derivative.DerivativeContinuousOn.At(exp, exp, b.TermAs[Set[Real]]("⟦x, &0⟧"))))
					z, meanValue := b.ObtainAs[Real](
						"the mean value theorem gives a point z between x and 0",
						"∃z:real. x < z ∧ z < &0 ∧ exp(&0) - exp(x) = exp(z) * (&0 - x)",
						By(negative, continuous, ExpDerivative, real_derivative.MeanValue.At(exp, exp, x, zero)))
					b.Show(
						"since e^z < e^0 = 1, the increment 1 − eˣ = e^z·(−x) is at most −x",
						ByArith(meanValue, ExpZero, ExpLessIff.At(z, zero)))
				})
		}),
})}

// ExpNegDerivative — e^(−t) has derivative −e^(−t): the chain rule for exp at
// −t.
var ExpNegDerivative = expNegDerivativeThm{family.Add(registry.ProofEntry{
	Name: "ExpNegDerivative",
	Key:  "prop_a8f7cfa1c8715592",
	Build: family.Theorem("∀t:real. real_derivative_at(λu:real. exp(-u), t, -exp(-t))",
		func(a *Argument, t *Expr[Real]) {
			exp := a.TermAs[Fun[Real, Real]]("real_exp")
			negate := a.TermAs[Fun[Real, Real]]("λx:real. -x")
			a.Show(
				"the chain rule: exp at −t, whose slope is −1",
				ByArith(
					real_derivative.DerivativeId.At(t),
					real_derivative.DerivativeNeg.At(a.TermAs[Fun[Real, Real]]("λx:real. x"), t, a.TermAs[Real]("&1")),
					ExpDerivative.At(a.TermAs[Real]("-t")),
					real_derivative.DerivativeChain.At(
						exp, negate, t, a.TermAs[Real]("exp(-t)"), a.TermAs[Real]("-&1")),
					functions.ComposeApply.At(exp, negate)))
		}),
})}

// ExpPowerApproximation — for 0 ≤ t ≤ n the polynomial (1 − t/n)^n lies below
// e^(−t), within t²e^(−t)/n of it. The tangent bound at ∓t/n, raised to the
// n-th power, gives (1 − t/n)^n ≤ e^(−t) and (1 + t/n)^n ≤ e^t; Bernoulli's
// inequality gives (1 + t/n)^n(1 − t/n)^n = (1 − t²/n²)^n ≥ 1 − t²/n, so
// e^t(1 − t/n)^n ≥ 1 − t²/n.
var ExpPowerApproximation = expPowerApproximationThm{family.Add(registry.ProofEntry{
	Name: "ExpPowerApproximation",
	Key:  "prop_850434e3d36c8d15",
	Build: family.Theorem(Statement{
		Binders:    "∀n:num. ∀t:real.",
		Hypotheses: []string{"0 < n", "&0 ≤ t", "t ≤ &n"},
		Conclusion: "&0 ≤ exp(-t) - (&1 - t / &n) ^ n ∧ exp(-t) - (&1 - t / &n) ^ n ≤ t ^ 2 * exp(-t) / &n",
	}, func(a *Argument, n *Expr[Nat], t *Expr[Real], positive, nonneg, below Fact) {
		step := a.TermAs[Real]("t / &n")
		down := a.TermAs[Real]("&1 - t / &n")
		up := a.TermAs[Real]("&1 + t / &n")
		exponents := a.Have(
			"n·(∓t/n) = ∓t",
			"&n * -(t / &n) = -t ∧ &n * (t / &n) = t",
			ByArith(positive))
		powers := a.Have(
			"the n-th powers of e^(∓t/n) are e^(∓t)",
			"exp(-(t / &n)) ^ n = exp(-t) ∧ exp(t / &n) ^ n = exp(t)",
			By(exponents, ExpNatMul.At(n, a.TermAs[Real]("-(t / &n)")), ExpNatMul.At(n, step)))
		tangents := a.Have(
			"the tangent bounds at ∓t/n, raised to the n-th power",
			"(&1 - t / &n) ^ n ≤ exp(-t) ∧ (&1 + t / &n) ^ n ≤ exp(t)",
			ByArith(
				positive,
				below,
				nonneg,
				powers,
				ExpTangent.At(a.TermAs[Real]("-(t / &n)")),
				ExpTangent.At(step),
				real_pow.PowMonoBase.At(down, a.TermAs[Real]("exp(-(t / &n))"), n),
				real_pow.PowMonoBase.At(up, a.TermAs[Real]("exp(t / &n)"), n)))
		square := a.Have(
			"(1 + t/n)(1 − t/n) = 1 − (t/n)², and (t/n)² ≤ 1",
			"-&1 ≤ -(t / &n) ^ 2 ∧ (&1 + t / &n) * (&1 - t / &n) = &1 + -(t / &n) ^ 2",
			ByArith(positive, below, nonneg))
		bernoulli := a.Have(
			"Bernoulli's inequality for (1 − (t/n)²)^n",
			"&1 - t ^ 2 / &n ≤ (&1 + t / &n) ^ n * (&1 - t / &n) ^ n",
			ByArith(
				positive,
				square,
				real_pow.Bernoulli.At(a.TermAs[Real]("-(t / &n) ^ 2"), n),
				real_pow.MulPowDistrib.At(up, down, n)))
		base := a.Have(
			"1 − t/n is nonnegative",
			"&0 ≤ &1 - t / &n",
			ByArith(positive, below))
		scaled := a.Have(
			"so e^t(1 − t/n)^n ≥ 1 − t²/n, the power being nonnegative",
			"&0 ≤ (&1 - t / &n) ^ n ∧ &1 - t ^ 2 / &n ≤ exp(t) * (&1 - t / &n) ^ n",
			ByArith(base, bernoulli, tangents, real_pow.PowNonneg.At(down, n)))
		a.Show(
			"divide by e^t = 1/e^(−t)",
			ByArith(positive, scaled, tangents, ExpNeg.At(t), ExpPositive.At(t)))
	}),
})}
