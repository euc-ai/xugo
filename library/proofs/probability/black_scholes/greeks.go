// greeks.go — the Greeks of the call, Delta, Gamma and Theta, and the
// identities they rest on: d₂ = d₁ − σ√τ, S·φ(d₁) = K·e^{−rτ}·φ(d₂) with φ
// the standard normal density, and the derivative 1/(Sσ√τ) of d₁ in the
// stock price.

package black_scholes

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/probability/normal_distribution"
	"github.com/euc-ai/xugo/library/proofs/real/real_derivative"
	"github.com/euc-ai/xugo/library/proofs/real/real_exp_log"
	"github.com/euc-ai/xugo/library/proofs/real/real_field"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_rpow"
	"github.com/euc-ai/xugo/library/proofs/real/real_sqrt"
	"github.com/euc-ai/xugo/library/proofs/real/real_trigonometry"
	"github.com/euc-ai/xugo/library/proofs/real/tower/real_construction"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/registry"
)

// BlackScholesD2Shift — d₂ is d₁ moved down by σ√τ, at every volatility
// and every time τ ≥ 0. When σ√τ = 0 both d's divide by 0, which gives 0,
// and so does d₁ − σ√τ. Otherwise the two numerators differ by σ²τ, and
// σ²τ/(σ√τ) = σ√τ because √τ squares to τ.
var BlackScholesD2Shift = blackScholesD2ShiftThm{family.Add(registry.ProofEntry{
	Name: "BlackScholesD2Shift",
	Key:  "prop_d47052e0bd6a225",
	Build: family.Theorem(Statement{
		Binders: "∀S K r σ τ:real.",
		Hypotheses: []string{
			"&0 ≤ τ",
		},
		Conclusion: "«d2»(S, τ) = «d1»(S, τ) - σ * real_sqrt(τ)",
	}, func(a *Argument, S, K, r, σ, τ *Expr[Real], τNonneg Fact) {
		a.Cases(a.TermAs[Bool]("σ * real_sqrt(τ) = &0"))
		a.When(
			"when σ√τ = 0, d₁ and d₂ divide by 0 and are 0, as is d₁ − σ√τ",
			func(b *Argument, degenerate Fact) {
				divisor := b.TermAs[Real]("σ * real_sqrt(τ)")
				b.Show(
					"a quotient by 0 is its numerator times 0⁻¹ = 0",
					ByArith(
						degenerate,
						real_field.RealDivDef.At(b.TermAs[Real]("log(S / K) + (r - σ ^ 2 / &2) * τ"), divisor),
						real_field.RealDivDef.At(b.TermAs[Real]("log(S / K) + (r + σ ^ 2 / &2) * τ"), divisor),
						real_construction.InvZero))
			})
		a.Otherwise(
			"otherwise the numerators differ by σ²τ, and σ²τ/(σ√τ) = σ√τ",
			func(b *Argument, nondegenerate Fact) {
				b.Show(
					"multiply √τ² = τ by σ/√τ",
					ByArith(
						nondegenerate,
						τNonneg,
						Scaled(b.TermAs[Real]("σ / real_sqrt(τ)"), real_sqrt.SqrtPowTwo.At(τ))))
			})
	}),
})}

// BlackScholesDensityIdentity — the stock price times the standard normal
// density at d₁ is the discounted strike times the density at d₂, at every
// nonzero volatility. Since
// d₂ = d₁ − σ√τ, the exponents −d₁²/2 and −d₂²/2 differ by
// (d₁ + d₂)·σ√τ/2 = log(S/K) + rτ, so φ(d₂) = φ(d₁)·(S/K)·e^{rτ}; multiplying
// by K·e^{−rτ} gives S·φ(d₁).
var BlackScholesDensityIdentity = blackScholesDensityIdentityThm{family.Add(registry.ProofEntry{
	Name: "BlackScholesDensityIdentity",
	Key:  "prop_c94a7a85e4707137",
	Build: family.Theorem(Statement{
		Binders: "∀S K r σ τ:real.",
		Hypotheses: []string{
			"&0 < S",
			"&0 < K",
			"σ ≠ &0",
			"&0 < τ",
		},
		Conclusion: "S * normal_density(&0, &1, «d1»(S, τ)) = " +
			"K * exp(-(r * τ)) * normal_density(&0, &1, «d2»(S, τ))",
	}, func(a *Argument, S, K, r, σ, τ *Expr[Real], sPositive, kPositive, σNonzero, τPositive Fact) {
		d1Def := a.Let("d₁", a.TermAs[Real]("«d1»(S, τ)"))
		d2Def := a.Let("d₂", a.TermAs[Real]("«d2»(S, τ)"))
		rτ := a.TermAs[Real]("r * τ")
		exponent := a.Have(
			"the exponents differ by (d₁² − d₂²)/2 = (d₁ + d₂)·σ√τ/2 = log(S/K) + rτ",
			"-(d₂ ^ 2 / &2) = -(d₁ ^ 2 / &2) + (log(S / K) + r * τ)",
			ByArith(
				d1Def,
				d2Def,
				σNonzero,
				τPositive,
				real_sqrt.SqrtPos.At(τ),
				real_order_ring.LessEqOfLessThan.At(a.TermAs[Real]("&0"), τ),
				Scaled(a.TermAs[Real]("d₁ + d₂"), BlackScholesD2Shift.At(S, K, r, σ, τ))))
		growth := a.Have(
			"exp turns the sum into a product, and exp(log(S/K)) = S/K",
			"exp(log(S / K) + r * τ) = S / K * exp(r * τ)",
			ByArith(
				sPositive,
				kPositive,
				real_exp_log.ExpAdd.At(a.TermAs[Real]("log(S / K)"), rτ),
				real_exp_log.ExpLog.At(a.TermAs[Real]("S / K"))))
		densities := a.Have(
			"both densities divide by √(2π), and exp(−d₂²/2) = exp(−d₁²/2)·exp(log(S/K) + rτ)",
			"normal_density(&0, &1, d₂) = normal_density(&0, &1, d₁) * (S / K) * exp(r * τ)",
			Simp(
				Fwd(normal_distribution.NormalDensityDef),
				Fwd(real_ring.SubRightZero),
				Fwd(real_ring.MulRightId)),
			ByArith(
				exponent,
				growth,
				real_exp_log.ExpAdd.At(a.TermAs[Real]("-(d₁ ^ 2 / &2)"), a.TermAs[Real]("log(S / K) + r * τ")),
				real_trigonometry.PiBounds,
				real_sqrt.SqrtPos.At(a.TermAs[Real]("&2 * π"))))
		a.Show(
			"multiply φ(d₂) = φ(d₁)·(S/K)·e^{rτ} by K·e^{−rτ} = K/e^{rτ}",
			Simp(Fwd(real_exp_log.ExpNeg)),
			ByArith(
				kPositive,
				Scaled(a.TermAs[Real]("K / exp(r * τ)"), densities),
				real_exp_log.ExpPositive.At(rτ)))
	}),
})}

// BlackScholesD1DerivativeStock — d₁, as a function of the stock price, has
// derivative 1/(Sσ√τ) at S. Write c for (r + σ²/2)τ, a constant in the stock
// price, so that d₁ is (log(x/K) + c)/(σ√τ). By the chain rule through x/K,
// log(x/K) has derivative (K/S)·(1/K) = 1/S; adding c leaves it, and dividing
// by the nonzero constant σ√τ divides it by σ√τ.
var BlackScholesD1DerivativeStock = blackScholesD1DerivativeStockThm{family.Add(registry.ProofEntry{
	Name: "BlackScholesD1DerivativeStock",
	Key:  "prop_9c9d53688099dd4b",
	Build: family.Theorem(Statement{
		Binders: "∀S K r σ τ:real.",
		Hypotheses: []string{
			"&0 < S",
			"&0 < K",
			"&0 < σ",
			"&0 < τ",
		},
		Conclusion: "real_derivative_at(λx:real. «d1»(x, τ), S, real_inv(S * σ * real_sqrt(τ)))",
	}, func(a *Argument, S, K, r, σ, τ *Expr[Real], sPositive, kPositive, σPositive, τPositive Fact) {
		c, _ := a.LetAs[Real]("c", "(r + σ ^ 2 / &2) * τ")
		zero, one := a.TermAs[Real]("&0"), a.TermAs[Real]("&1")
		logarithm := a.TermAs[Fun[Real, Real]]("real_log")
		ratio := a.TermAs[Fun[Real, Real]]("λx:real. x / K")
		reciprocal := a.TermAs[Real]("real_inv(S)")
		ratioSlope := a.Have(
			"x/K has derivative 1/K, by the quotient rule with the constant denominator K",
			"real_derivative_at(λx:real. x / K, S, real_inv(K))",
			ByArith(
				kPositive,
				real_derivative.DerivativeId.At(S),
				real_derivative.DerivativeConst.At(K, S),
				real_derivative.DerivativeDiv.At(
					a.TermAs[Fun[Real, Real]]("λx:real. x"),
					a.TermAs[Fun[Real, Real]]("λx:real. K"),
					S,
					one,
					zero)))
		logSlope := a.Have(
			"so log(x/K) has derivative (K/S)·(1/K) = 1/S, by the chain rule with log′(y) = 1/y at y = S/K",
			"real_derivative_at(λx:real. log(x / K), S, real_inv(S))",
			ByArith(
				sPositive,
				kPositive,
				ratioSlope,
				real_exp_log.LogDerivative.At(a.TermAs[Real]("S / K")),
				real_derivative.DerivativeChain.At(
					logarithm,
					ratio,
					S,
					a.TermAs[Real]("real_inv(S / K)"),
					a.TermAs[Real]("real_inv(K)")),
				functions.ComposeApply.At(logarithm, ratio)))
		numeratorSlope := a.Have(
			"the constant c adds nothing, so the numerator log(x/K) + c has derivative 1/S too",
			"real_derivative_at(λx:real. log(x / K) + c, S, real_inv(S))",
			ByArith(
				logSlope,
				real_derivative.DerivativeConst.At(c, S),
				real_derivative.DerivativeAdd.At(
					a.TermAs[Fun[Real, Real]]("λx:real. log(x / K)"),
					a.TermAs[Fun[Real, Real]]("λx:real. c"),
					S,
					reciprocal,
					zero)))
		nonzero := a.Have(
			"the divisor σ√τ is not zero, σ and √τ being positive",
			"σ * real_sqrt(τ) ≠ &0",
			ByArith(σPositive, τPositive, real_sqrt.SqrtPos.At(τ)))
		a.Show(
			"dividing by the constant σ√τ divides the derivative 1/S by it, by the quotient rule",
			ByArith(
				nonzero,
				numeratorSlope,
				real_derivative.DerivativeConst.At(a.TermAs[Real]("σ * real_sqrt(τ)"), S),
				real_derivative.DerivativeDiv.At(
					a.TermAs[Fun[Real, Real]]("λx:real. log(x / K) + c"),
					a.TermAs[Fun[Real, Real]]("λx:real. σ * real_sqrt(τ)"),
					S,
					reciprocal,
					zero)))
	}),
})}

// BlackScholesGamma — Φ(d₁), as a function of the stock price, has
// derivative φ(d₁)/(Sσ√τ) at S: the Gamma of the call, Φ(d₁) being the
// derivative of the price in the stock price (BlackScholesDelta). Φ has
// derivative φ, and d₁ has derivative 1/(Sσ√τ) in the stock price, so the
// chain rule gives φ(d₁)·1/(Sσ√τ).
var BlackScholesGamma = blackScholesGammaThm{family.Add(registry.ProofEntry{
	Name: "BlackScholesGamma",
	Key:  "prop_18408a6763ad6f77",
	Build: family.Theorem(Statement{
		Binders: "∀S K r σ τ:real.",
		Hypotheses: []string{
			"&0 < S",
			"&0 < K",
			"&0 < σ",
			"&0 < τ",
		},
		Conclusion: "real_derivative_at(λx:real. standard_normal_cdf(«d1»(x, τ)), " +
			"    S, " +
			"    normal_density(&0, &1, «d1»(S, τ)) / (S * σ * real_sqrt(τ)))",
	}, func(a *Argument, S, K, r, σ, τ *Expr[Real], sPositive, kPositive, σPositive, τPositive Fact) {
		cdf := a.TermAs[Fun[Real, Real]]("standard_normal_cdf")
		d1 := a.TermAs[Fun[Real, Real]]("λx:real. «d1»(x, τ)")
		a.Show(
			"the chain rule: Φ has derivative φ at d₁, and d₁ has derivative 1/(Sσ√τ) at S",
			ByArith(
				sPositive,
				kPositive,
				σPositive,
				τPositive,
				BlackScholesD1DerivativeStock.At(S, K, r, σ, τ),
				normal_distribution.StandardNormalCdfDerivative.At(a.TermAs[Real]("«d1»(S, τ)")),
				real_derivative.DerivativeChain.At(
					cdf,
					d1,
					S,
					a.TermAs[Real]("normal_density(&0, &1, «d1»(S, τ))"),
					a.TermAs[Real]("real_inv(S * σ * real_sqrt(τ))")),
				functions.ComposeApply.At(cdf, d1)))
	}),
})}

// BlackScholesDelta — the call's price, as a function of the stock price,
// has derivative Φ(d₁) at S: the Delta of the call. The price is
// x·Φ(d₁(x)) − K·e^{−rτ}·Φ(d₂(x)). By the product rule and the chain rule
// for Φ∘d₁ (BlackScholesGamma), the first term has derivative
// Φ(d₁) + S·φ(d₁)/(Sσ√τ). As a function of the stock price d₂ is d₁ less
// the constant σ√τ, so it has d₁'s derivative 1/(Sσ√τ), and by the chain
// rule the second term has derivative K·e^{−rτ}·φ(d₂)/(Sσ√τ). The two
// density terms cancel, since S·φ(d₁) = K·e^{−rτ}·φ(d₂).
var BlackScholesDelta = blackScholesDeltaThm{family.Add(registry.ProofEntry{
	Name: "BlackScholesDelta",
	Key:  "prop_9b158f01e6302fef",
	Build: family.Theorem(Statement{
		Binders: "∀S K r σ τ:real.",
		Hypotheses: []string{
			"&0 < S",
			"&0 < K",
			"&0 < σ",
			"&0 < τ",
		},
		Conclusion: "real_derivative_at(λx:real. black_scholes_call(x, K, r, σ, τ), " +
			"    S, " +
			"    standard_normal_cdf(«d1»(S, τ)))",
	}, func(a *Argument, S, K, r, σ, τ *Expr[Real], sPositive, kPositive, σPositive, τPositive Fact) {
		cdf := a.TermAs[Fun[Real, Real]]("standard_normal_cdf")
		d1 := a.TermAs[Fun[Real, Real]]("λx:real. «d1»(x, τ)")
		d2 := a.TermAs[Fun[Real, Real]]("λx:real. «d2»(x, τ)")
		zero, one := a.TermAs[Real]("&0"), a.TermAs[Real]("&1")
		slope := a.TermAs[Real]("real_inv(S * σ * real_sqrt(τ))")
		shift := a.Have(
			"as functions of the stock price, d₂ is d₁ less the constant σ√τ",
			"(λx:real. «d2»(x, τ)) = (λx:real. «d1»(x, τ) - σ * real_sqrt(τ))",
			Derive(func(b *Argument) {
				b.Do(Funext())
				x := b.FixAs[Real]()
				b.Show(
					"d₂ = d₁ − σ√τ at every stock price x",
					By(BlackScholesD2Shift.At(x, K, r, σ, τ), real_order_ring.LessEqOfLessThan.At(zero, τ), τPositive))
			}))
		d2Slope := a.Have(
			"so d₂ has d₁'s derivative 1/(Sσ√τ), the constant σ√τ having derivative 0",
			"real_derivative_at(λx:real. «d2»(x, τ), S, real_inv(S * σ * real_sqrt(τ)))",
			ByArith(
				shift,
				sPositive,
				kPositive,
				σPositive,
				τPositive,
				BlackScholesD1DerivativeStock.At(S, K, r, σ, τ),
				real_derivative.DerivativeConst.At(a.TermAs[Real]("σ * real_sqrt(τ)"), S),
				real_derivative.DerivativeSub.At(
					d1,
					a.TermAs[Fun[Real, Real]]("λx:real. σ * real_sqrt(τ)"),
					S,
					slope,
					zero)))
		strikeTerm := a.Have(
			"and Φ(d₂) has derivative φ(d₂)/(Sσ√τ), by the chain rule with Φ′ = φ",
			"real_derivative_at(λx:real. standard_normal_cdf(«d2»(x, τ)), "+
				"    S, "+
				"    normal_density(&0, &1, «d2»(S, τ)) / (S * σ * real_sqrt(τ)))",
			ByArith(
				d2Slope,
				normal_distribution.StandardNormalCdfDerivative.At(a.TermAs[Real]("«d2»(S, τ)")),
				real_derivative.DerivativeChain.At(
					cdf,
					d2,
					S,
					a.TermAs[Real]("normal_density(&0, &1, «d2»(S, τ))"),
					slope),
				functions.ComposeApply.At(cdf, d2)))
		stockTerm := a.Have(
			"by the product rule and the chain rule for Φ∘d₁, x·Φ(d₁) has derivative Φ(d₁) + S·φ(d₁)/(Sσ√τ)",
			"real_derivative_at(λx:real. x * standard_normal_cdf(«d1»(x, τ)), "+
				"    S, "+
				"    standard_normal_cdf(«d1»(S, τ)) + normal_density(&0, &1, «d1»(S, τ)) / (σ * real_sqrt(τ)))",
			ByArith(
				sPositive,
				kPositive,
				σPositive,
				τPositive,
				BlackScholesGamma.At(S, K, r, σ, τ),
				real_derivative.DerivativeId.At(S),
				real_derivative.DerivativeMul.At(
					a.TermAs[Fun[Real, Real]]("λx:real. x"),
					a.TermAs[Fun[Real, Real]]("λx:real. standard_normal_cdf(«d1»(x, τ))"),
					S,
					one,
					a.TermAs[Real]("normal_density(&0, &1, «d1»(S, τ)) / (S * σ * real_sqrt(τ))"))))
		discount := a.TermAs[Real]("K * exp(-(r * τ))")
		strikeSlope := a.TermAs[Real]("normal_density(&0, &1, «d2»(S, τ)) / (S * σ * real_sqrt(τ))")
		a.Show(
			"the price is x·Φ(d₁) − K·e^{−rτ}·Φ(d₂), and the density terms cancel as S·φ(d₁) = K·e^{−rτ}·φ(d₂)",
			Unfold(BlackScholesCallDef),
			ByArith(
				sPositive,
				kPositive,
				σPositive,
				τPositive,
				stockTerm,
				strikeTerm,
				real_order_ring.NonzeroOfPositive.At(σ),
				Scaled(slope, BlackScholesDensityIdentity.At(S, K, r, σ, τ)),
				real_derivative.DerivativeScale.At(
					a.TermAs[Fun[Real, Real]]("λx:real. standard_normal_cdf(«d2»(x, τ))"),
					S,
					strikeSlope,
					discount),
				real_derivative.DerivativeSub.At(
					a.TermAs[Fun[Real, Real]]("λx:real. x * standard_normal_cdf(«d1»(x, τ))"),
					a.TermAs[Fun[Real, Real]]("λx:real. K * exp(-(r * τ)) * standard_normal_cdf(«d2»(x, τ))"),
					S,
					a.TermAs[Real](
						"standard_normal_cdf(«d1»(S, τ)) + normal_density(&0, &1, «d1»(S, τ)) / (σ * real_sqrt(τ))"),
					a.TermAs[Real](
						"K * exp(-(r * τ)) * (normal_density(&0, &1, «d2»(S, τ)) / (S * σ * real_sqrt(τ)))"))))
	}),
})}

// BlackScholesThetaMaturity — the derivative of the call's price in the
// time to maturity τ. The price S·Φ(d₁) − K·e^{−rτ}·Φ(d₂) is differentiated
// term by term with Φ′ = φ: d₁ has a derivative d₁′ by the quotient rule,
// never computed, and since d₂ = d₁ − σ√s near τ, d₂ has
// d₂′ = d₁′ − σ/(2√τ). The identity S·φ(d₁) = K·e^{−rτ}·φ(d₂), scaled by
// d₂′, then cancels the two d₁′ terms and turns the strike term's
// K·e^{−rτ}·φ(d₂)·σ/(2√τ) into S·σ·φ(d₁)/(2√τ).
var BlackScholesThetaMaturity = blackScholesThetaMaturityThm{family.Add(registry.ProofEntry{
	Name: "BlackScholesThetaMaturity",
	Key:  "prop_5f7b0be22a686fc1",
	Build: family.Theorem(Statement{
		Binders: "∀S K r σ τ:real.",
		Hypotheses: []string{
			"&0 < S",
			"&0 < K",
			"&0 < σ",
			"&0 < τ",
		},
		Conclusion: "real_derivative_at(λs:real. black_scholes_call(S, K, r, σ, s), " +
			"    τ, " +
			"    S * σ * normal_density(&0, &1, «d1»(S, τ)) / (&2 * real_sqrt(τ)) + " +
			"    r * K * exp(-(r * τ)) * standard_normal_cdf(«d2»(S, τ)))",
	}, func(a *Argument, S, K, r, σ, τ *Expr[Real], sPositive, kPositive, σPositive, τPositive Fact) {
		d1At := a.TermAs[Real]("«d1»(S, τ)")
		d2At := a.TermAs[Real]("«d2»(S, τ)")
		d1Def := a.Let("d₁", d1At)
		d2Def := a.Let("d₂", d2At)
		one := a.TermAs[Real]("&1")
		identity := a.TermAs[Fun[Real, Real]]("λs:real. s")
		numerator := a.TermAs[Fun[Real, Real]]("λs:real. log(S / K) + (r + σ ^ 2 / &2) * s")
		denominator := a.TermAs[Fun[Real, Real]]("λs:real. σ * real_sqrt(s)")
		drift := a.TermAs[Real]("r + σ ^ 2 / &2")
		rootSlopeValue := a.TermAs[Real]("σ / (&2 * real_sqrt(τ))")
		numeratorSlope := a.Have(
			"the numerator of d₁ is affine in s, with slope r + σ²/2",
			"real_derivative_at(λs:real. log(S / K) + (r + σ ^ 2 / &2) * s, τ, r + σ ^ 2 / &2)",
			ByArith(
				real_derivative.DerivativeConst.At(a.TermAs[Real]("log(S / K)"), τ),
				real_derivative.DerivativeId.At(τ),
				real_derivative.DerivativeScale.At(identity, τ, one, drift),
				real_derivative.DerivativeAdd.At(
					a.TermAs[Fun[Real, Real]]("λs:real. log(S / K)"),
					a.TermAs[Fun[Real, Real]]("λs:real. (r + σ ^ 2 / &2) * s"),
					τ,
					a.TermAs[Real]("&0"),
					a.TermAs[Real]("(r + σ ^ 2 / &2) * &1"))))
		rootSlope := a.Have(
			"√ has slope 1/(2√τ) at the positive τ, so the denominator σ√s of d₁ has slope σ/(2√τ)",
			"real_derivative_at(λs:real. σ * real_sqrt(s), τ, σ / (&2 * real_sqrt(τ)))",
			ByArith(
				τPositive,
				real_rpow.SqrtDerivative.At(τ),
				real_derivative.DerivativeScale.At(
					a.TermAs[Fun[Real, Real]]("real_sqrt"), τ, a.TermAs[Real]("&1 / (&2 * real_sqrt(τ))"), σ)))
		rootNonzero := a.Have(
			"the denominator σ√τ is not zero",
			"σ * real_sqrt(τ) ≠ &0",
			ByArith(σPositive, τPositive, real_sqrt.SqrtPos.At(τ)))
		// d₁' is the quotient rule's value, named because it cancels.
		d1Prime, d1PrimeDef := a.LetAs[Real](
			"d₁'",
			"((r + σ ^ 2 / &2) * (σ * real_sqrt(τ)) - "+
				"    (log(S / K) + (r + σ ^ 2 / &2) * τ) * (σ / (&2 * real_sqrt(τ)))) / "+
				"(σ * real_sqrt(τ)) ^ 2")
		d2Prime, d2PrimeDef := a.LetAs[Real]("d₂'", "d₁' - σ / (&2 * real_sqrt(τ))")
		d1Fun := a.TermAs[Fun[Real, Real]]("λs:real. «d1»(S, s)")
		d2Fun := a.TermAs[Fun[Real, Real]]("λs:real. «d2»(S, s)")
		d1Slope := a.Have(
			"so by the quotient rule d₁ has derivative d₁' at τ",
			"real_derivative_at(λs:real. «d1»(S, s), τ, d₁')",
			By(
				Normalized,
				rootNonzero,
				numeratorSlope,
				rootSlope,
				d1PrimeDef,
				real_derivative.DerivativeDiv.At(numerator, denominator, τ, drift, rootSlopeValue)))
		shift := a.Have(
			"every point of the ball of radius τ about τ is positive, and there d₂ = d₁ − σ√s",
			"∀x:real. |x - τ| < τ ⇒ «d2»(S, x) = «d1»(S, x) - σ * real_sqrt(x)",
			Derive(func(b *Argument) {
				x := b.FixAs[Real]()
				near := b.Assume()
				b.Show(
					"x is positive, so d₂ = d₁ − σ√x at x",
					ByArith(near, BlackScholesD2Shift.At(S, K, r, σ, x)))
			}))
		d2Slope := a.Have(
			"a derivative sees only a ball, so d₂ has derivative d₂' = d₁' − σ/(2√τ) at τ",
			"real_derivative_at(λs:real. «d2»(S, s), τ, d₂')",
			d2PrimeDef.Rw(),
			By(
				τPositive,
				shift,
				d1Slope,
				rootSlope,
				real_derivative.DerivativeSub.At(d1Fun, denominator, τ, d1Prime, rootSlopeValue),
				At(
					real_derivative.DerivativeLocal,
					d2Fun,
					a.TermAs[Fun[Real, Real]]("λs:real. «d1»(S, s) - σ * real_sqrt(s)"),
					τ,
					τ)))
		exponential := a.TermAs[Fun[Real, Real]]("real_exp")
		exponent := a.TermAs[Fun[Real, Real]]("λs:real. -(r * s)")
		discountSlope := a.Have(
			"by the chain rule the discount factor e^{−rs} has slope −r·e^{−rτ}",
			"real_derivative_at(λs:real. exp(-(r * s)), τ, -(r * exp(-(r * τ))))",
			ByArith(
				real_derivative.DerivativeId.At(τ),
				real_derivative.DerivativeScale.At(identity, τ, one, r),
				real_derivative.DerivativeNeg.At(
					a.TermAs[Fun[Real, Real]]("λs:real. r * s"), τ, a.TermAs[Real]("r * &1")),
				real_exp_log.ExpDerivative.At(a.TermAs[Real]("-(r * τ)")),
				real_derivative.DerivativeChain.At(
					exponential, exponent, τ, a.TermAs[Real]("exp(-(r * τ))"), a.TermAs[Real]("-(r * &1)")),
				functions.ComposeApply.At(exponential, exponent)))
		cdf := a.TermAs[Fun[Real, Real]]("standard_normal_cdf")
		stockSlope := a.TermAs[Real]("S * (normal_density(&0, &1, d₁) * d₁')")
		strikeSlope := a.TermAs[Real](
			"K * -(r * exp(-(r * τ))) * standard_normal_cdf(d₂) + " +
				"K * exp(-(r * τ)) * (normal_density(&0, &1, d₂) * d₂')")
		stockTerm := a.Have(
			"by the chain rule with Φ′ = φ, the stock term S·Φ(d₁) has derivative S·φ(d₁)·d₁'",
			"real_derivative_at(λs:real. S * standard_normal_cdf(«d1»(S, s)), "+
				"    τ, "+
				"    S * (normal_density(&0, &1, d₁) * d₁'))",
			By(
				d1Def,
				d1Slope,
				normal_distribution.StandardNormalCdfDerivative.At(d1At),
				real_derivative.DerivativeChain.At(
					cdf, d1Fun, τ, a.TermAs[Real]("normal_density(&0, &1, «d1»(S, τ))"), d1Prime),
				functions.ComposeApply.At(cdf, d1Fun),
				real_derivative.DerivativeScale.At(
					a.TermAs[Fun[Real, Real]]("λs:real. standard_normal_cdf(«d1»(S, s))"),
					τ,
					a.TermAs[Real]("normal_density(&0, &1, «d1»(S, τ)) * d₁'"),
					S)))
		strikeTerm := a.Have(
			"by the product and chain rules, the strike term K·e^{−rs}·Φ(d₂) "+
				"has derivative K·(−r·e^{−rτ})·Φ(d₂) + K·e^{−rτ}·φ(d₂)·d₂'",
			"real_derivative_at(λs:real. K * exp(-(r * s)) * standard_normal_cdf(«d2»(S, s)), "+
				"    τ, "+
				"    K * -(r * exp(-(r * τ))) * standard_normal_cdf(d₂) + "+
				"    K * exp(-(r * τ)) * (normal_density(&0, &1, d₂) * d₂'))",
			By(
				d2Def,
				discountSlope,
				d2Slope,
				normal_distribution.StandardNormalCdfDerivative.At(d2At),
				real_derivative.DerivativeChain.At(
					cdf, d2Fun, τ, a.TermAs[Real]("normal_density(&0, &1, «d2»(S, τ))"), d2Prime),
				functions.ComposeApply.At(cdf, d2Fun),
				real_derivative.DerivativeScale.At(
					a.TermAs[Fun[Real, Real]]("λs:real. exp(-(r * s))"),
					τ,
					a.TermAs[Real]("-(r * exp(-(r * τ)))"),
					K),
				real_derivative.DerivativeMul.At(
					a.TermAs[Fun[Real, Real]]("λs:real. K * exp(-(r * s))"),
					a.TermAs[Fun[Real, Real]]("λs:real. standard_normal_cdf(«d2»(S, s))"),
					τ,
					a.TermAs[Real]("K * -(r * exp(-(r * τ)))"),
					a.TermAs[Real]("normal_density(&0, &1, «d2»(S, τ)) * d₂'"))))
		a.Show(
			"the stock term less the strike term: S·φ(d₁) = K·e^{−rτ}·φ(d₂), "+
				"scaled by d₂', cancels the d₁' terms and leaves S·σ·φ(d₁)/(2√τ)",
			Unfold(BlackScholesCallDef),
			ByArith(
				d1Def,
				d2Def,
				d2PrimeDef,
				sPositive,
				kPositive,
				σPositive,
				τPositive,
				stockTerm,
				strikeTerm,
				real_derivative.DerivativeSub.At(
					a.TermAs[Fun[Real, Real]]("λs:real. S * standard_normal_cdf(«d1»(S, s))"),
					a.TermAs[Fun[Real, Real]]("λs:real. K * exp(-(r * s)) * standard_normal_cdf(«d2»(S, s))"),
					τ,
					stockSlope,
					strikeSlope),
				real_order_ring.NonzeroOfPositive.At(σ),
				Scaled(d2Prime, BlackScholesDensityIdentity.At(S, K, r, σ, τ))))
	}),
})}

// BlackScholesTheta — Theta, the derivative of the call's price in calendar
// time t before the maturity T, with the textbook sign: the price at t is the
// price at the time T − t to maturity, so by the chain rule through
// u ↦ T − u, whose slope is −1, Theta is minus the derivative in the time to
// maturity (BlackScholesThetaMaturity).
var BlackScholesTheta = blackScholesThetaThm{family.Add(registry.ProofEntry{
	Name: "BlackScholesTheta",
	Key:  "prop_8bcaa4f3abc5fe05",
	Build: family.Theorem(Statement{
		Binders: "∀S K r σ T t:real.",
		Hypotheses: []string{
			"&0 < S",
			"&0 < K",
			"&0 < σ",
			"t < T",
		},
		Conclusion: "real_derivative_at(λu:real. black_scholes_call(S, K, r, σ, T - u), " +
			"    t, " +
			"    -(S * σ * normal_density(&0, &1, «d1»(S, T - t)) / (&2 * real_sqrt(T - t))) - " +
			"    r * K * exp(-(r * (T - t))) * standard_normal_cdf(«d2»(S, T - t)))",
	}, func(
		a *Argument,
		S, K, r, σ, T, t *Expr[Real],
		sPositive, kPositive, σPositive, beforeMaturity Fact,
	) {
		price := a.TermAs[Fun[Real, Real]]("λs:real. black_scholes_call(S, K, r, σ, s)")
		reversal := a.TermAs[Fun[Real, Real]]("λu:real. T - u")
		a.Show(
			"the price at t is the price at T − t to maturity: the chain rule through u ↦ T − u, of slope −1",
			ByArith(
				sPositive,
				kPositive,
				σPositive,
				beforeMaturity,
				BlackScholesThetaMaturity.At(S, K, r, σ, a.TermAs[Real]("T - t")),
				real_derivative.DerivativeConst.At(T, t),
				real_derivative.DerivativeId.At(t),
				real_derivative.DerivativeSub.At(
					a.TermAs[Fun[Real, Real]]("λu:real. T"),
					a.TermAs[Fun[Real, Real]]("λu:real. u"),
					t,
					a.TermAs[Real]("&0"),
					a.TermAs[Real]("&1")),
				real_derivative.DerivativeChain.At(
					price,
					reversal,
					t,
					a.TermAs[Real](
						"S * σ * normal_density(&0, &1, «d1»(S, T - t)) / (&2 * real_sqrt(T - t)) + "+
							"r * K * exp(-(r * (T - t))) * standard_normal_cdf(«d2»(S, T - t))"),
					a.TermAs[Real]("&0 - &1")),
				functions.ComposeApply.At(price, reversal)))
	}),
})}
