// equation.go — the Cauchy problem of the Black–Scholes equation: the
// call's price, read as a function of calendar time and the stock price,
// solves the equation before the maturity, and tends to the payoff as the
// time to maturity tends to 0, the terminal condition.

package black_scholes

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/probability/normal_distribution"
	"github.com/euc-ai/xugo/library/proofs/real/real_continuous"
	"github.com/euc-ai/xugo/library/proofs/real/real_derivative"
	"github.com/euc-ai/xugo/library/proofs/real/real_exp_log"
	"github.com/euc-ai/xugo/library/proofs/real/real_function_limits"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_sequences"
	"github.com/euc-ai/xugo/library/proofs/real/real_sqrt"
	"github.com/euc-ai/xugo/library/proofs/real/tower/real_construction"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/registry"
)

// BlackScholesPDE — the Black–Scholes equation: before the maturity T, the
// call's price V(t, S), the formula at the time T − t to maturity, has a
// derivative Θ in time at t, a derivative Δ(x) in the stock price at every
// positive price x, and Δ a derivative Γ at S, and these satisfy
// ∂ₜV + ½σ²S²∂²ₛV + rS∂ₛV − rV = 0. The witnesses are the derivatives, not
// a convenient choice: a derivative is unique
// (real_derivative.DerivativeUnique), Θ's and Γ's outright and Δ's at every
// positive price, all Γ sees since S > 0. They are the Greeks at the time
// τ = T − t to maturity: Theta, Delta Φ(d₁) and Gamma φ(d₁)/(Sσ√τ). The
// equation is then arithmetic: with V = S·Φ(d₁) − K·e^{−rτ}·Φ(d₂), the Delta
// term rSΦ(d₁) cancels rV's stock term, Theta's −rKe^{−rτ}Φ(d₂) cancels its
// strike term, and ½σ²S²·φ(d₁)/(Sσ√τ) = Sσφ(d₁)/(2√τ) cancels Theta's
// density term.
var BlackScholesPDE = blackScholesPDEThm{family.Add(registry.ProofEntry{
	Name: "BlackScholesPDE",
	Key:  "prop_677bb249c3978105",
	Build: family.Theorem(Statement{
		Binders: "∀S K r σ T t:real.",
		Hypotheses: []string{
			"&0 < S",
			"&0 < K",
			"&0 < σ",
			"t < T",
		},
		Conclusion: "∃Θ Γ:real. ∃Δ:(real → real). " +
			"    real_derivative_at(λu:real. black_scholes_call(S, K, r, σ, T - u), t, Θ) ∧ " +
			"    (∀x:real. " +
			"        &0 < x ⇒ real_derivative_at(λy:real. black_scholes_call(y, K, r, σ, T - t), x, Δ(x))) ∧ " +
			"    real_derivative_at(Δ, S, Γ) ∧ " +
			"    Θ + σ ^ 2 * S ^ 2 * Γ / &2 + r * S * Δ(S) - r * black_scholes_call(S, K, r, σ, T - t) = &0",
	}, func(
		a *Argument,
		S, K, r, σ, T, t *Expr[Real],
		sPositive, kPositive, σPositive, beforeMaturity Fact,
	) {
		τ, τDef := a.LetAs[Real]("τ", "T - t")
		maturity := a.Have(
			"the time τ = T − t to maturity is positive",
			"&0 < τ",
			ByArith(τDef, beforeMaturity))
		a.Take(a.TermAs[Real](
			"-(S * σ * normal_density(&0, &1, «d1»(S, τ)) / (&2 * real_sqrt(τ))) - " +
				"r * K * exp(-(r * τ)) * standard_normal_cdf(«d2»(S, τ))"))
		a.Take(a.TermAs[Real]("normal_density(&0, &1, «d1»(S, τ)) / (S * σ * real_sqrt(τ))"))
		a.Take(a.TermAs[Fun[Real, Real]]("λx:real. standard_normal_cdf(«d1»(x, τ))"))
		a.Show(
			"Θ, Δ and Γ are Theta, Delta and Gamma, and the equation is arithmetic in them",
			SplitConjAll(
				Case(
					"Θ is Theta, the derivative in calendar time at t",
					By(τDef, sPositive, kPositive, σPositive, beforeMaturity, BlackScholesTheta.At(S, K, r, σ, T, t))),
				Case(
					"Δ(x) = Φ(d₁(x)) is Delta, the derivative in the stock price, at every positive price x",
					By(kPositive, σPositive, maturity, BlackScholesDelta)),
				Case(
					"Γ is Gamma, the derivative of Δ at S",
					By(sPositive, kPositive, σPositive, maturity, BlackScholesGamma.At(S, K, r, σ, τ))),
				Case(
					"with V = S·Φ(d₁) − K·e^{−rτ}·Φ(d₂) the terms cancel in pairs, as ½σ²S²/(Sσ√τ) = Sσ/(2√τ)",
					Unfold(BlackScholesCallDef),
					ByArith(sPositive, σPositive))))
	}),
})}

// BlackScholesTerminal — the terminal condition: as the time to maturity
// tends to 0 from above, the call's price tends to its payoff, the larger of
// S − K and 0.
//
// By the sequential criterion it is enough to follow a sequence of times
// u(n) > 0 tending to 0. Along it √u(n) tends to 0, the root being
// continuous at 0, so d₁ and d₂ are quotients whose numerators
// log(S/K) + (r ± σ²/2)u(n) tend to log(S/K) and whose common denominator
// σ√u(n) tends to 0 through positive values, while the discount factor
// e^{−ru(n)} tends to 1. In the money, S > K and log(S/K) > 0: d₁ and d₂
// tend to +∞, Φ(d₁) and Φ(d₂) to 1, and the price to S − K. Out of the
// money, S < K: they tend to −∞, Φ(d₁) and Φ(d₂) to 0, and the price to 0.
// At the money, S = K and log(S/K) = 0: d₁ and d₂ are fixed multiples of
// their denominator, tend to 0, and Φ(d₁), Φ(d₂) tend to Φ(0) by
// continuity, so the price tends to S·Φ(0) − K·Φ(0) = 0.
var BlackScholesTerminal = blackScholesTerminalThm{family.Add(registry.ProofEntry{
	Name: "BlackScholesTerminal",
	Key:  "prop_f2c0879a262080bd",
	Build: family.Sections(Statement{
		Binders: "∀S K r σ:real.",
		Hypotheses: []string{
			"&0 < S",
			"&0 < K",
			"&0 < σ",
		},
		Conclusion: "(λτ:real. black_scholes_call(S, K, r, σ, τ)) ⟶ " +
			"max(S - K, &0) (at &0 within {τ:real | &0 < τ})",
	}, func(ctx *Script, headline string) *GoalStackNode {
		// The price's two legs along a sequence: the stock leg S·p(n) tends to
		// S·P, the discounted strike K·e(n) to K and the strike leg to K·Q.
		price := ctx.Lemma(Statement{
			Binders: "∀S K:real. ∀p q e:(num → real). ∀P Q:real.",
			Hypotheses: []string{
				"p ⟶ P",
				"q ⟶ Q",
				"e ⟶ &1",
			},
			Conclusion: "(λn:num. S * p(n) - K * e(n) * q(n)) ⟶ S * P - K * Q",
		}, func(
			a *Argument,
			S, K *Expr[Real],
			p, q, e *Arrow[Nat, Real],
			P, Q *Expr[Real],
			toP, toQ, toOne Fact,
		) {
			discountedStrike := a.TermAs[Fun[Nat, Real]]("λn:num. K * e(n)")
			a.Show(
				"S·p(n) tends to S·P, K·e(n) to K·1 = K, K·e(n)·q(n) to K·Q, and their difference to S·P − K·Q",
				ByArith(
					real_sequences.LimitSub.At(
						a.TermAs[Fun[Nat, Real]]("λn:num. S * p(n)"),
						a.TermAs[Fun[Nat, Real]]("λn:num. K * e(n) * q(n)"),
						a.TermAs[Real]("S * P"),
						a.TermAs[Real]("K * Q")),
					real_sequences.LimitScale.At(p, P, S),
					real_sequences.LimitMul.At(discountedStrike, q, K, Q),
					real_sequences.LimitScale.At(e, a.TermAs[Real]("&1"), K),
					toP,
					toQ,
					toOne))
		})

		// A numerator L + ku(n) of d₁ or d₂ tends to L with u(n).
		numerator := ctx.Lemma(Statement{
			Binders: "∀L k:real. ∀u:(num → real).",
			Hypotheses: []string{
				"u ⟶ &0",
			},
			Conclusion: "(λn:num. L + k * u(n)) ⟶ L",
		}, func(a *Argument, L, k *Expr[Real], u *Arrow[Nat, Real], toZero Fact) {
			zero := a.TermAs[Real]("&0")
			a.Show(
				"the constant L tends to L and ku(n) to k·0 = 0",
				ByArith(
					toZero,
					real_sequences.LimitAdd.At(
						a.TermAs[Fun[Nat, Real]]("λn:num. L"),
						a.TermAs[Fun[Nat, Real]]("λn:num. k * u(n)"),
						L,
						a.TermAs[Real]("k * &0")),
					real_sequences.LimitConst.At(L),
					real_sequences.LimitScale.At(u, zero, k)))
		})

		// The three limits of Φ below take the same facts about the common
		// denominator σ√u(n) of d₁ and d₂, that it is positive and tends to 0,
		// and beside them what the numerator needs: u ⟶ 0, so that L + ku(n)
		// tends to L, or u(n) > 0, so that ku(n) is k(√u(n))².

		// With L > 0 the quotient (L + ku(n))/(σ√u(n)) tends to +∞, and Φ,
		// which tends to 1 at +∞, carries it to a sequence tending to 1.
		cdfTendsToOne := ctx.Lemma(Statement{
			Binders: "∀L k σ:real. ∀u:(num → real).",
			Hypotheses: []string{
				"&0 < L",
				"u ⟶ &0",
				"∀n:num. &0 < σ * real_sqrt(u(n))",
				"(λn:num. σ * real_sqrt(u(n))) ⟶ &0",
			},
			Conclusion: "(λn:num. standard_normal_cdf((L + k * u(n)) / (σ * real_sqrt(u(n))))) ⟶ &1",
		}, func(
			a *Argument,
			L, k, σ *Expr[Real],
			u *Arrow[Nat, Real],
			positiveLimit, toZero, positive, vanishing Fact,
		) {
			numeratorTerm := a.TermAs[Fun[Nat, Real]]("λn:num. L + k * u(n)")
			denominator := a.TermAs[Fun[Nat, Real]]("λn:num. σ * real_sqrt(u(n))")
			unbounded := a.Have(
				"the numerator tends to L > 0 and the denominator to 0 "+
					"through positive values, so the quotient passes every bound",
				"∀B:real. ∃N:num. ∀n:num. N ≤ n ⇒ B ≤ (L + k * u(n)) / (σ * real_sqrt(u(n)))",
				By(
					At(numerator, L, k, u),
					toZero,
					At(real_sequences.QuotientTendsToPosInfinity, numeratorTerm, denominator, L),
					positiveLimit,
					positive,
					vanishing))
			a.Show(
				"Φ tends to 1 at +∞, so it carries the quotient to a sequence tending to 1",
				By(
					normal_distribution.StandardNormalCdfLimits,
					unbounded,
					real_function_limits.LimitAtPosInfinityImpSequential.At(
						a.TermAs[Fun[Real, Real]]("standard_normal_cdf"),
						a.TermAs[Real]("&1"),
						a.TermAs[Fun[Nat, Real]]("λn:num. (L + k * u(n)) / (σ * real_sqrt(u(n)))")),
					functions.ComposeApply))
		})

		// With L < 0 the quotient tends to −∞, and Φ, which tends to 0 at −∞,
		// carries it to a sequence tending to 0.
		cdfTendsToZero := ctx.Lemma(Statement{
			Binders: "∀L k σ:real. ∀u:(num → real).",
			Hypotheses: []string{
				"L < &0",
				"u ⟶ &0",
				"∀n:num. &0 < σ * real_sqrt(u(n))",
				"(λn:num. σ * real_sqrt(u(n))) ⟶ &0",
			},
			Conclusion: "(λn:num. standard_normal_cdf((L + k * u(n)) / (σ * real_sqrt(u(n))))) ⟶ &0",
		}, func(
			a *Argument,
			L, k, σ *Expr[Real],
			u *Arrow[Nat, Real],
			negativeLimit, toZero, positive, vanishing Fact,
		) {
			numeratorTerm := a.TermAs[Fun[Nat, Real]]("λn:num. L + k * u(n)")
			denominator := a.TermAs[Fun[Nat, Real]]("λn:num. σ * real_sqrt(u(n))")
			unbounded := a.Have(
				"the numerator tends to L < 0 and the denominator to 0 through "+
					"positive values, so the quotient falls below every bound",
				"∀B:real. ∃N:num. ∀n:num. N ≤ n ⇒ (L + k * u(n)) / (σ * real_sqrt(u(n))) ≤ B",
				By(
					At(numerator, L, k, u),
					toZero,
					At(real_sequences.QuotientTendsToNegInfinity, numeratorTerm, denominator, L),
					negativeLimit,
					positive,
					vanishing))
			a.Show(
				"Φ tends to 0 at −∞, so it carries the quotient to a sequence tending to 0",
				By(
					normal_distribution.StandardNormalCdfLimits,
					unbounded,
					real_function_limits.LimitAtNegInfinityImpSequential.At(
						a.TermAs[Fun[Real, Real]]("standard_normal_cdf"),
						a.TermAs[Real]("&0"),
						a.TermAs[Fun[Nat, Real]]("λn:num. (L + k * u(n)) / (σ * real_sqrt(u(n)))")),
					functions.ComposeApply))
		})

		// With no constant term the quotient ku(n)/(σ√u(n)) is (k/σ²)·σ√u(n),
		// a fixed multiple of its denominator, so it tends to 0, and Φ,
		// continuous at 0, carries it to a sequence tending to Φ(0).
		cdfTendsToCentre := ctx.Lemma(Statement{
			Binders: "∀k σ:real. ∀u:(num → real).",
			Hypotheses: []string{
				"∀n:num. &0 < u(n)",
				"∀n:num. &0 < σ * real_sqrt(u(n))",
				"(λn:num. σ * real_sqrt(u(n))) ⟶ &0",
			},
			Conclusion: "(λn:num. standard_normal_cdf(k * u(n) / (σ * real_sqrt(u(n))))) ⟶ " +
				"standard_normal_cdf(&0)",
		}, func(
			a *Argument,
			k, σ *Expr[Real],
			u *Arrow[Nat, Real],
			times, positive, vanishing Fact,
		) {
			zero := a.TermAs[Real]("&0")
			quotient := a.TermAs[Fun[Nat, Real]]("λn:num. k * u(n) / (σ * real_sqrt(u(n)))")
			multiple := a.Have(
				"as (√u(n))² = u(n), the quotient ku(n)/(σ√u(n)) is (k/σ²)·σ√u(n)",
				"∀n:num. k * u(n) / (σ * real_sqrt(u(n))) = k / σ ^ 2 * (σ * real_sqrt(u(n)))",
				a.ForEach(func(n *Expr[Nat]) Action {
					time := u.Apply(n)
					return ByArith(
						times.At(n),
						positive.At(n),
						real_order_ring.LessEqOfLessThan.At(zero, time),
						Scaled(k, real_sqrt.SqrtPowTwo.At(time)))
				}))
			toCentre := a.Have(
				"so the quotient tends to (k/σ²)·0 = 0 with σ√u(n)",
				"(λn:num. k * u(n) / (σ * real_sqrt(u(n)))) ⟶ &0",
				Simp(Fwd(multiple)),
				ByArith(
					vanishing,
					real_sequences.LimitScale.At(
						a.TermAs[Fun[Nat, Real]]("λn:num. σ * real_sqrt(u(n))"),
						zero,
						a.TermAs[Real]("k / σ ^ 2"))))
			cdf := a.TermAs[Fun[Real, Real]]("standard_normal_cdf")
			a.Show(
				"Φ has a derivative at 0, so it is continuous there "+
					"and carries the quotient to a sequence tending to Φ(0)",
				By(
					real_continuous.ContinuousAtSequential.At(cdf, quotient, zero),
					real_derivative.DerivativeContinuous.At(cdf, zero, a.TermAs[Real]("normal_density(&0, &1, &0)")),
					normal_distribution.StandardNormalCdfDerivative.At(zero),
					toCentre,
					functions.ComposeApply))
		})

		return ctx.Theorem(headline, func(
			a *Argument,
			S, K, r, σ *Expr[Real],
			sPositive, kPositive, σPositive Fact,
		) {
			a.Do(Suffices(
				MakeProp(a.Term(
					"∀u:(num → real). "+
						"    (∀n:num. u(n) ∈ {τ:real | &0 < τ} ∧ u(n) ≠ &0) ∧ u ⟶ &0 ⇒ "+
						"    (λτ:real. black_scholes_call(S, K, r, σ, τ)) ∘ u ⟶ max(S - K, &0)")),
				"by the sequential criterion it is enough to follow the "+
					"price along every sequence of positive times tending to 0",
				Given(func(b *Argument, sequential Fact) {
					b.Show(
						"the price tends to max(S − K, 0) along every such sequence, so it does as τ → 0⁺",
						By(sequential, real_function_limits.SequentialImpLimitWithin))
				})))
			u := a.FixAs[Fun[Nat, Real]]("u")
			approach := a.Conjuncts(
				a.Assume(),
				"every u(n) is a time to maturity, positive and not 0",
				"u(n) tends to 0")
			zero, one := a.TermAs[Real]("&0"), a.TermAs[Real]("&1")
			positive := a.Have(
				"every u(n) is positive",
				"∀n:num. &0 < u(n)",
				By(approach[0]))
			root := a.Have(
				"√ is continuous at 0, so √u(n) tends to √0 = 0",
				"(λn:num. real_sqrt(u(n))) ⟶ &0",
				By(
					approach[1],
					real_continuous.ContinuousAtSequential.At(a.TermAs[Fun[Real, Real]]("real_sqrt"), u, zero),
					real_continuous.SqrtContinuousAtZero,
					real_sqrt.SqrtZero,
					functions.ComposeApply))
			denominator := a.Have(
				"the common denominator σ√u(n) of d₁ and d₂ is positive",
				"∀n:num. &0 < σ * real_sqrt(u(n))",
				By(σPositive, positive, real_sqrt.SqrtPos, real_order_ring.MulPos))
			vanishing := a.Have(
				"and tends to σ·0 = 0",
				"(λn:num. σ * real_sqrt(u(n))) ⟶ &0",
				ByArith(
					root,
					real_sequences.LimitScale.At(a.TermAs[Fun[Nat, Real]]("λn:num. real_sqrt(u(n))"), zero, σ)))
			exponent := a.TermAs[Fun[Nat, Real]]("λn:num. -(r * u(n))")
			exponentVanishing := a.Have(
				"the exponent −ru(n) tends to −r·0 = 0",
				"(λn:num. -(r * u(n))) ⟶ &0",
				ByArith(approach[1], real_sequences.LimitScale.At(u, zero, a.TermAs[Real]("-r"))))
			discount := a.TermAs[Fun[Nat, Real]]("λn:num. exp(-(r * u(n)))")
			realExp := a.TermAs[Fun[Real, Real]]("real_exp")
			discounted := a.Have(
				"exp is continuous at 0, having a derivative there, "+
					"so the discount factor e^{−ru(n)} tends to e⁰ = 1",
				"(λn:num. exp(-(r * u(n)))) ⟶ &1",
				By(
					exponentVanishing,
					real_continuous.ContinuousAtSequential.At(realExp, exponent, zero),
					real_derivative.DerivativeContinuous.At(realExp, zero, a.TermAs[Real]("exp(&0)")),
					real_exp_log.ExpDerivative.At(zero),
					real_exp_log.ExpZero,
					functions.ComposeApply))

			// The price at u(n), written out: S·Φ(d₁) − K·e^{−ru(n)}·Φ(d₂).
			a.Do(Unfold(functions.ComposeApply), Unfold(BlackScholesCallDef))
			moneyness := a.TermAs[Real]("log(S / K)")
			drift1, drift2 := a.TermAs[Real]("r + σ ^ 2 / &2"), a.TermAs[Real]("r - σ ^ 2 / &2")
			cdf1 := a.TermAs[Fun[Nat, Real]]("λn:num. standard_normal_cdf(«d1»(S, u(n)))")
			cdf2 := a.TermAs[Fun[Nat, Real]]("λn:num. standard_normal_cdf(«d2»(S, u(n)))")
			a.Cases(a.TermAs[Bool]("K < S"))
			a.When(
				"in the money, S > K: Φ(d₁) and Φ(d₂) tend to 1 and the price to S − K",
				func(b *Argument, inTheMoney Fact) {
					positiveMoneyness := b.Have(
						"log(S/K) = log S − log K is positive, log being increasing",
						"&0 < log(S / K)",
						ByArith(
							inTheMoney,
							sPositive,
							kPositive,
							real_exp_log.LogDiv.At(S, K),
							real_exp_log.LogLessIff.At(K, S)))
					up1 := b.Have(
						"d₁ tends to +∞, so Φ(d₁) tends to 1",
						"(λn:num. standard_normal_cdf(«d1»(S, u(n)))) ⟶ &1",
						By(
							At(cdfTendsToOne, moneyness, drift1, σ, u),
							positiveMoneyness,
							approach[1],
							denominator,
							vanishing))
					up2 := b.Have(
						"d₂ tends to +∞, so Φ(d₂) tends to 1",
						"(λn:num. standard_normal_cdf(«d2»(S, u(n)))) ⟶ &1",
						By(
							At(cdfTendsToOne, moneyness, drift2, σ, u),
							positiveMoneyness,
							approach[1],
							denominator,
							vanishing))
					b.Show(
						"the price tends to S·1 − K·1 = S − K, the payoff when S > K",
						ByArith(At(price, S, K, cdf1, cdf2, discount, one, one), up1, up2, discounted, inTheMoney))
				})
			a.Otherwise(
				"otherwise S ≤ K, and the payoff is 0",
				func(b *Argument, notInTheMoney Fact) {
					b.Cases(b.TermAs[Bool]("S < K"))
					b.When(
						"out of the money, S < K: Φ(d₁) and Φ(d₂) tend to 0 and so does the price",
						func(c *Argument, outOfTheMoney Fact) {
							negativeMoneyness := c.Have(
								"log(S/K) = log S − log K is negative, log being increasing",
								"log(S / K) < &0",
								ByArith(
									outOfTheMoney,
									sPositive,
									kPositive,
									real_exp_log.LogDiv.At(S, K),
									real_exp_log.LogLessIff.At(S, K)))
							down1 := c.Have(
								"d₁ tends to −∞, so Φ(d₁) tends to 0",
								"(λn:num. standard_normal_cdf(«d1»(S, u(n)))) ⟶ &0",
								By(
									At(cdfTendsToZero, moneyness, drift1, σ, u),
									negativeMoneyness,
									approach[1],
									denominator,
									vanishing))
							down2 := c.Have(
								"d₂ tends to −∞, so Φ(d₂) tends to 0",
								"(λn:num. standard_normal_cdf(«d2»(S, u(n)))) ⟶ &0",
								By(
									At(cdfTendsToZero, moneyness, drift2, σ, u),
									negativeMoneyness,
									approach[1],
									denominator,
									vanishing))
							c.Show(
								"the price tends to S·0 − K·0 = 0, the payoff when S < K",
								ByArith(At(price, S, K, cdf1, cdf2, discount, zero, zero), down1, down2, discounted, outOfTheMoney))
						})
					b.Otherwise(
						"at the money, S = K: Φ(d₁) and Φ(d₂) tend to Φ(0) and the price to 0",
						func(c *Argument, notOutOfTheMoney Fact) {
							centred := c.Have(
								"S = K, so log(S/K) = log 1 = 0",
								"log(S / K) = &0",
								ByArith(notInTheMoney, notOutOfTheMoney, kPositive, real_exp_log.LogOne))
							centre := c.TermAs[Real]("standard_normal_cdf(&0)")
							middle1 := c.Have(
								"with log(S/K) = 0, d₁ is (r + σ²/2)u(n)/(σ√u(n)), so Φ(d₁) tends to Φ(0)",
								"(λn:num. standard_normal_cdf(«d1»(S, u(n)))) ⟶ standard_normal_cdf(&0)",
								Simp(Fwd(centred), Fwd(real_construction.AddLeftId)),
								By(At(cdfTendsToCentre, drift1, σ, u), positive, denominator, vanishing))
							middle2 := c.Have(
								"with log(S/K) = 0, d₂ is (r − σ²/2)u(n)/(σ√u(n)), so Φ(d₂) tends to Φ(0)",
								"(λn:num. standard_normal_cdf(«d2»(S, u(n)))) ⟶ standard_normal_cdf(&0)",
								Simp(Fwd(centred), Fwd(real_construction.AddLeftId)),
								By(At(cdfTendsToCentre, drift2, σ, u), positive, denominator, vanishing))
							c.Show(
								"the price tends to S·Φ(0) − K·Φ(0) = 0, the payoff when S = K",
								ByArith(
									At(price, S, K, cdf1, cdf2, discount, centre, centre),
									middle1,
									middle2,
									discounted,
									notInTheMoney,
									notOutOfTheMoney))
						})
				})
		})
	}),
})}
