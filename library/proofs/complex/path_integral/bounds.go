// bounds.go — integrals dominated by explicit functions: by C·e^(−t/2),
// whose primitive is −2C·e^(−t/2), and by t^(σ−1), whose primitive is t^σ/σ.

package path_integral

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/real/real_derivative"
	"github.com/euc-ai/xugo/library/proofs/real/real_exp_log"
	"github.com/euc-ai/xugo/library/proofs/real/real_integral"
	"github.com/euc-ai/xugo/library/proofs/real/real_rpow"
	"github.com/euc-ai/xugo/library/proofs/real/real_topology"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/registry"
)

// IntegralBoundByHalfExp — an integral whose integrand is dominated by
// C·e^(−t/2) on ⟦a, b⟧ has modulus at most 2C(e^(−a/2) − e^(−b/2)), the
// integral of the dominating function, which has −2C·e^(−t/2) as primitive.
var IntegralBoundByHalfExp = integralBoundByHalfExpThm{family.Add(registry.ProofEntry{
	Name: "IntegralBoundByHalfExp",
	Key:  "prop_da42835551543291",
	Build: family.Sections(Statement{
		Binders: "∀g:(real → complex). ∀C a b:real. ∀I:complex.",
		Hypotheses: []string{
			"a ≤ b",
			"complex_has_integral(g, a, b, I)",
			"∀t:real. a ≤ t ∧ t ≤ b ⇒ |g(t)| ≤ C * exp(-t / &2)",
		},
		Conclusion: "|I| ≤ &2 * C * (exp(-a / &2) - exp(-b / &2))",
	}, func(ctx *Script, headline string) *GoalStackNode {
		halfRate := ctx.Lemma(
			"∀t:real. real_derivative_at(λu:real. exp(-u / &2), t, -(&1 / &2) * exp(-t / &2))",
			func(a *Argument, t *Expr[Real]) {
				exp := a.TermAs[Fun[Real, Real]]("real_exp")
				halve := a.TermAs[Fun[Real, Real]]("λx:real. -(&1 / &2) * x")
				a.Show(
					"the chain rule: exp at −t/2, whose slope is −1/2",
					ByArith(
						real_derivative.DerivativeId.At(t),
						real_derivative.DerivativeScale.At(
							a.TermAs[Fun[Real, Real]]("λx:real. x"), t, a.TermAs[Real]("&1"), a.TermAs[Real]("-(&1 / &2)")),
						real_exp_log.ExpDerivative.At(a.TermAs[Real]("-(&1 / &2) * t")),
						real_derivative.DerivativeChain.At(
							exp, halve, t, a.TermAs[Real]("exp(-(&1 / &2) * t)"), a.TermAs[Real]("-(&1 / &2) * &1")),
						functions.ComposeApply.At(exp, halve)))
			})
		return ctx.Theorem(headline, func(
			arg *Argument,
			g *Arrow[Real, Complex],
			C, a, b *Expr[Real],
			I *Expr[Complex],
			ordered, integral, dominated Fact,
		) {
			primitive := arg.TermAs[Fun[Real, Real]]("λu:real. -(&2 * C) * exp(-u / &2)")
			bound := arg.TermAs[Fun[Real, Real]]("λu:real. C * exp(-u / &2)")
			halfExp := arg.TermAs[Fun[Real, Real]]("λu:real. exp(-u / &2)")
			rates := arg.Have(
				"−2C·e^(−t/2) has derivative C·e^(−t/2), and C·e^(−t/2) has derivative −(C/2)·e^(−t/2)",
				"∀t:real. "+
					"    real_derivative_at(λu:real. -(&2 * C) * exp(-u / &2), t, C * exp(-t / &2)) ∧ "+
					"    real_derivative_at(λu:real. C * exp(-u / &2), t, -(C / &2) * exp(-t / &2))",
				Derive(func(b *Argument) {
					t := b.FixAs[Real]()
					rate := b.TermAs[Real]("-(&1 / &2) * exp(-t / &2)")
					b.Show(
						"scale the derivative of e^(−t/2)",
						ByArith(
							At(halfRate, t),
							real_derivative.DerivativeScale.At(halfExp, t, rate, b.TermAs[Real]("-(&2 * C)")),
							real_derivative.DerivativeScale.At(halfExp, t, rate, C)))
				}))
			interval := arg.TermAs[Set[Real]]("⟦a, b⟧")
			continuous := arg.Have(
				"both are continuous on ⟦a, b⟧, being differentiable",
				"real_continuous_on(⟦a, b⟧, λu:real. -(&2 * C) * exp(-u / &2)) ∧ "+
					"real_continuous_on(⟦a, b⟧, λu:real. C * exp(-u / &2))",
				By(
					rates,
					real_derivative.DerivativeContinuousOn.At(primitive, bound, interval),
					real_derivative.DerivativeContinuousOn.At(
						bound, arg.TermAs[Fun[Real, Real]]("λt:real. -(C / &2) * exp(-t / &2)"), interval)))
			value := arg.TermAs[Real]("-(&2 * C) * exp(-b / &2) - -(&2 * C) * exp(-a / &2)")
			exact := arg.Have(
				"Newton–Leibniz integrates C·e^(−t/2) over ⟦a, b⟧",
				"real_has_integral(λu:real. C * exp(-u / &2), "+
					"    a, "+
					"    b, "+
					"    -(&2 * C) * exp(-b / &2) - -(&2 * C) * exp(-a / &2))",
				By(rates, ordered, continuous, real_integral.NewtonLeibnizContinuous.At(primitive, bound, a, b)))
			arg.Show(
				"the dominated integral is at most the integral of the dominating function",
				ByArith(dominated, integral, exact, ComplexHasIntegralDominated.At(g, bound, a, b, value, I)))
		})
	}),
})}

// IntegralBoundByRpow — on an interval ⟦a, b⟧ to the right of zero, an
// integral whose integrand is dominated by t^(σ−1), σ > 0, has modulus at most
// (b^σ − a^σ)/σ, the integral of t^(σ−1), whose primitive is t^σ/σ.
var IntegralBoundByRpow = integralBoundByRpowThm{family.Add(registry.ProofEntry{
	Name: "IntegralBoundByRpow",
	Key:  "prop_c9e6b370cca4530d",
	Build: family.Theorem(Statement{
		Binders: "∀g:(real → complex). ∀σ a b:real. ∀I:complex.",
		Hypotheses: []string{
			"&0 < σ",
			"&0 < a",
			"a ≤ b",
			"complex_has_integral(g, a, b, I)",
			"∀t:real. a ≤ t ∧ t ≤ b ⇒ |g(t)| ≤ real_rpow(t, σ - &1)",
		},
		Conclusion: "|I| ≤ (real_rpow(b, σ) - real_rpow(a, σ)) / σ",
	}, func(
		arg *Argument,
		g *Arrow[Real, Complex],
		σ, a, b *Expr[Real],
		I *Expr[Complex],
		exponent, positive, ordered, integral, dominated Fact,
	) {
		primitive := arg.TermAs[Fun[Real, Real]]("λu:real. real_rpow(u, σ) / σ")
		power := arg.TermAs[Fun[Real, Real]]("λu:real. real_rpow(u, σ - &1)")
		rates := arg.Have(
			"to the right of a, t^σ/σ has derivative t^(σ−1), and t^(σ−1) has derivative (σ−1)t^(σ−2)",
			Statement{
				Binders:    "∀t:real.",
				Hypotheses: []string{"a ≤ t"},
				Conclusion: "real_derivative_at(λu:real. real_rpow(u, σ) / σ, t, real_rpow(t, σ - &1)) ∧ " +
					"real_derivative_at(λu:real. real_rpow(u, σ - &1), t, (σ - &1) * real_rpow(t, σ - &1 - &1))",
			},
			Derive(func(b *Argument) {
				t := b.FixAs[Real]()
				right := b.Assume()
				b.Show(
					"the power rule at t > 0, the first scaled by 1/σ",
					ByArith(
						right,
						positive,
						exponent,
						real_rpow.RpowDerivativeBase.At(t, σ),
						real_rpow.RpowDerivativeBase.At(t, b.TermAs[Real]("σ - &1")),
						real_derivative.DerivativeScale.At(
							b.TermAs[Fun[Real, Real]]("λy:real. real_rpow(y, σ)"),
							t,
							b.TermAs[Real]("σ * real_rpow(t, σ - &1)"),
							b.TermAs[Real]("real_inv(σ)"))))
			}))
		interval := arg.TermAs[Set[Real]]("⟦a, b⟧")
		continuous := arg.Have(
			"both are continuous on ⟦a, b⟧, being differentiable there",
			"real_continuous_on(⟦a, b⟧, λu:real. real_rpow(u, σ) / σ) ∧ "+
				"real_continuous_on(⟦a, b⟧, λu:real. real_rpow(u, σ - &1))",
			By(
				rates,
				real_topology.ClosedIntervalMembership,
				real_derivative.DerivativeContinuousOn.At(primitive, power, interval),
				real_derivative.DerivativeContinuousOn.At(
					power, arg.TermAs[Fun[Real, Real]]("λt:real. (σ - &1) * real_rpow(t, σ - &1 - &1)"), interval)))
		inside := arg.Have(
			"inside ⟦a, b⟧ the primitive has derivative t^(σ−1)",
			Statement{
				Binders:    "∀x:real.",
				Hypotheses: []string{"a < x ∧ x < b"},
				Conclusion: "real_derivative_at(λu:real. real_rpow(u, σ) / σ, x, real_rpow(x, σ - &1))",
			},
			Derive(func(b *Argument) {
				x := b.FixAs[Real]()
				between := b.Assume()
				b.Show(
					"x lies to the right of a",
					ByArith(rates.At(x), between))
			}))
		exact := arg.Have(
			"Newton–Leibniz integrates t^(σ−1) over ⟦a, b⟧",
			"real_has_integral(λu:real. real_rpow(u, σ - &1), a, b, real_rpow(b, σ) / σ - real_rpow(a, σ) / σ)",
			By(inside, ordered, continuous, real_integral.NewtonLeibnizContinuous.At(primitive, power, a, b)))
		arg.Show(
			"the dominated integral is at most the integral of t^(σ−1)",
			ByArith(
				dominated,
				integral,
				exact,
				ComplexHasIntegralDominated.At(
					g, power, a, b, arg.TermAs[Real]("real_rpow(b, σ) / σ - real_rpow(a, σ) / σ"), I)))
	}),
})}
