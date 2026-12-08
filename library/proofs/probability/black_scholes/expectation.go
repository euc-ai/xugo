// expectation.go — the price as a discounted expectation: the expected payoff
// of a call on a lognormal price, and the Black–Scholes price as the
// discounted expected payoff when the log of the price moves as a Brownian
// motion with drift.

package black_scholes

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/measure/borel_function"
	"github.com/euc-ai/xugo/library/proofs/measure/measurable_function"
	"github.com/euc-ai/xugo/library/proofs/measure/measure_integral"
	"github.com/euc-ai/xugo/library/proofs/probability/normal_distribution"
	"github.com/euc-ai/xugo/library/proofs/probability/probability_space"
	"github.com/euc-ai/xugo/library/proofs/real/extended_nonneg_real"
	"github.com/euc-ai/xugo/library/proofs/real/real_continuous"
	"github.com/euc-ai/xugo/library/proofs/real/real_exp_log"
	"github.com/euc-ai/xugo/library/proofs/real/real_sqrt"
	"github.com/euc-ai/xugo/library/proofs/real/real_sup_inf"
	"github.com/euc-ai/xugo/library/registry"
)

// LognormalCallExpectation — the expected payoff of a call struck at a
// positive K on the lognormal price e^X, X normal of mean m and positive
// variance v: the payoff is integrable, and its expectation is the price's
// mean times the probability of exercise under the normal law shifted by v,
// less the strike times the probability of exercise. The call pays e^x − K
// beyond log K, where e^x exceeds K, and nothing elsewhere, so the payoff is
// the stock part e^x·1{x > log K} less the strike part K·1{x > log K}. The
// strike part has expectation K times the normal mass beyond log K; the
// exponential tilt carries the stock part to the normal law of mean m + v,
// scaled by e^{m+v/2}, where the indicator's expectation is the mass beyond
// log K under that law. The upper tail of a normal law reads each mass as Φ,
// and the expectation of the difference is the difference of the expectations.
var LognormalCallExpectation = lognormalCallExpectationThm{family.Add(registry.ProofEntry{
	Name: "LognormalCallExpectation",
	Key:  "prop_5622f893c963fba9",
	Build: family.Theorem(Statement{
		Binders: "∀m v K:real.",
		Hypotheses: []string{
			"&0 < v",
			"&0 < K",
		},
		Conclusion: "real_integrable(𝕌, " +
			"    borel_sets(real_topology), " +
			"    normal_distribution(m, v), " +
			"    «payoff») ∧ " +
			"expectation(𝕌, borel_sets(real_topology), normal_distribution(m, v), «payoff») = " +
			"exp(m + v / &2) * standard_normal_cdf((m + v - log(K)) / real_sqrt(v)) - " +
			"K * standard_normal_cdf((m - log(K)) / real_sqrt(v))",
		Abbrev: Abbrev{
			{Name: "payoff", Text: "λx:real. max(exp(x) - K, &0)"},
			{Name: "inTheMoney", Text: "{x:real | log(K) < x}"},
			{Name: "indicator", Text: "λx:real. COND(x ∈ «inTheMoney», &1, &0)"},
			{Name: "stockPart", Text: "λx:real. exp(x) * COND(x ∈ «inTheMoney», &1, &0)"},
			{Name: "strikePart", Text: "λx:real. COND(x ∈ «inTheMoney», K, &0)"},
		},
	}, func(a *Argument, m, v, K *Expr[Real], vPositive, kPositive Fact) {
		line := a.TermAs[Set[Real]]("𝕌")
		borel := a.TermAs[Set[Set[Real]]]("borel_sets(real_topology)")
		law := a.TermAs[Fun[Set[Real], extended_nonneg_real.ExtendedNonnegReal]](
			"normal_distribution(m, v)")
		shiftedLaw := a.TermAs[Fun[Set[Real], extended_nonneg_real.ExtendedNonnegReal]](
			"normal_distribution(m + v, v)")
		inTheMoney := a.TermAs[Set[Real]]("«inTheMoney»")
		logK, shiftedMean := a.TermAs[Real]("log(K)"), a.TermAs[Real]("m + v")
		zero, one := a.TermAs[Real]("&0"), a.TermAs[Real]("&1")
		indicator := a.TermAs[Fun[Real, Real]]("«indicator»")
		stock := a.TermAs[Fun[Real, Real]]("«stockPart»")
		strike := a.TermAs[Fun[Real, Real]]("«strikePart»")
		difference := a.TermAs[Fun[Real, Real]]("λx:real. «stockPart»(x) - «strikePart»(x)")
		payoff := a.Have(
			"the call pays e^x − K beyond log K, where e^x exceeds K, "+
				"and nothing elsewhere: the stock part less the strike part",
			"«payoff» = (λx:real. «stockPart»(x) - «strikePart»(x))",
			Funext(),
			Derive(func(b *Argument) {
				x := b.FixAs[Real]()
				excess := b.TermAs[Real]("exp(x) - K")
				crossing := b.Have(
					"e^x exceeds K exactly where x exceeds log K, the exponential being increasing",
					"K < exp(x) ⇔ log(K) < x",
					By(Normalized, kPositive, real_exp_log.ExpLog.At(K), real_exp_log.ExpLessIff.At(logK, x)))
				b.Cases(b.Term("log(K) < x"))
				b.When(
					"beyond log K the call is exercised",
					func(c *Argument, beyond Fact) {
						c.Show(
							"max(e^x − K, 0) is e^x − K, and the indicator is 1",
							ByArith(beyond, crossing, real_sup_inf.RealMaxDef.At(excess, zero)))
					})
				b.Otherwise(
					"at or below log K the call lapses",
					func(c *Argument, below Fact) {
						c.Show(
							"max(e^x − K, 0) is 0, and so is the indicator",
							ByArith(below, crossing, real_sup_inf.RealMaxDef.At(excess, zero)))
					})
			}))
		strikePart := a.Have(
			"the strike part has expectation K times the normal mass beyond log K",
			"real_integrable(𝕌, borel_sets(real_topology), normal_distribution(m, v), «strikePart») ∧ "+
				"expectation(𝕌, borel_sets(real_topology), normal_distribution(m, v), «strikePart») = "+
				"K * standard_normal_cdf((m - log(K)) / real_sqrt(v))",
			By(
				vPositive,
				normal_distribution.NormalDistributionProbability.At(m, v),
				borel_function.RaysBorel.At(logK),
				probability_space.ExpectationIndicator.At(line, borel, law, inTheMoney, K),
				normal_distribution.NormalDistributionUpperTail.At(m, v, logK)))
		shiftedMass := a.Have(
			"under the normal law of mean m + v the indicator has expectation the mass beyond log K",
			"real_integrable(𝕌, borel_sets(real_topology), normal_distribution(m + v, v), «indicator») ∧ "+
				"expectation(𝕌, borel_sets(real_topology), normal_distribution(m + v, v), «indicator») = "+
				"standard_normal_cdf((m + v - log(K)) / real_sqrt(v))",
			ByArith(
				vPositive,
				normal_distribution.NormalDistributionProbability.At(shiftedMean, v),
				borel_function.RaysBorel.At(logK),
				probability_space.ExpectationIndicator.At(line, borel, shiftedLaw, inTheMoney, one),
				normal_distribution.NormalDistributionUpperTail.At(shiftedMean, v, logK)))
		stockPart := a.Have(
			"tilting by e^x moves the Borel indicator to the law of mean m + v and scales it by e^{m + v/2}",
			"real_integrable(𝕌, borel_sets(real_topology), normal_distribution(m, v), «stockPart») ∧ "+
				"expectation(𝕌, borel_sets(real_topology), normal_distribution(m, v), «stockPart») = "+
				"exp(m + v / &2) * standard_normal_cdf((m + v - log(K)) / real_sqrt(v))",
			By(
				vPositive,
				shiftedMass,
				borel_function.LineBorelSigmaAlgebra,
				borel_function.RaysBorel.At(logK),
				measurable_function.RealMeasurableIndicator.At(line, borel, inTheMoney, one),
				normal_distribution.NormalDistributionExpTilt.At(m, v, indicator)))
		a.Show(
			"the payoff is the stock part less the strike part, "+
				"integrable with the difference of their expectations",
			payoff.Rw(),
			ByArith(
				vPositive,
				stockPart,
				strikePart,
				normal_distribution.NormalDistributionProbability.At(m, v),
				probability_space.ProbabilityOnDef.At(line, borel, law),
				measure_integral.IntegrableSub.At(line, borel, law, stock, strike),
				measure_integral.IntegralSub.At(line, borel, law, stock, strike),
				probability_space.ExpectationDef.At(line, borel, law, difference),
				probability_space.ExpectationDef.At(line, borel, law, stock),
				probability_space.ExpectationDef.At(line, borel, law, strike)))
	}),
})}

// BlackScholesCallPrice — the Black–Scholes price is the discounted expected
// payoff of the call: when the price at maturity is S·e^{(r−σ²/2)T+σw}, w
// distributed as the normal law of mean 0 and variance T, the payoff is
// integrable and its expectation discounted at the rate r over the time T is
// the price. As S·e^a = e^{log S + a}, the payoff at w is g(w) = h(m + σw),
// with h(x) = max(e^x − K, 0) and m = log S + (r − σ²/2)T. Both N(0, T) and
// the normal law of mean m and variance v = σ²T are read at the standard
// law, through √T·y and m + √v·y, and √v = σ√T, so g under N(0, T) is h
// under N(m, v), whose expectation is the lognormal call's. There
// m + v/2 = log S + rT and the two arguments of Φ are d₁ and d₂, and the
// discount e^{−rT} cancels e^{rT}.
var BlackScholesCallPrice = blackScholesCallPriceThm{family.Add(registry.ProofEntry{
	Name: "BlackScholesCallPrice",
	Key:  "prop_fe58f329dd7230f7",
	Build: family.Theorem(Statement{
		Binders: "∀S K r σ T:real.",
		Hypotheses: []string{
			"&0 < S",
			"&0 < K",
			"&0 < σ",
			"&0 < T",
		},
		Conclusion: "real_integrable(𝕌, " +
			"    borel_sets(real_topology), " +
			"    normal_distribution(&0, T), " +
			"    «payoff») ∧ " +
			"exp(-(r * T)) * " +
			"expectation(𝕌, borel_sets(real_topology), normal_distribution(&0, T), «payoff») = " +
			"black_scholes_call(S, K, r, σ, T)",
		Abbrev: Abbrev{
			{Name: "payoff", Text: "λw:real. max(S * exp((r - σ ^ 2 / &2) * T + σ * w) - K, &0)"},
		},
	}, func(a *Argument, S, K, r, σ, T *Expr[Real], sPositive, kPositive, σPositive, tPositive Fact) {
		line := a.TermAs[Set[Real]]("𝕌")
		borel := a.TermAs[Set[Set[Real]]]("borel_sets(real_topology)")
		zero := a.TermAs[Real]("&0")
		logS, rT := a.TermAs[Real]("log(S)"), a.TermAs[Real]("r * T")
		m, mDef := a.LetAs[Real]("m", "log(S) + (r - σ ^ 2 / &2) * T")
		v, vDef := a.LetAs[Real]("v", "σ ^ 2 * T")
		g, gDef := a.LetAs[Fun[Real, Real]]("g", "λw:real. max(exp(m + σ * w) - K, &0)")
		h := a.TermAs[Fun[Real, Real]]("λx:real. max(exp(x) - K, &0)")
		excess := a.TermAs[Fun[Real, Real]]("λx:real. exp(x) - K")
		vPositive := a.Have(
			"σ²T is positive",
			"&0 < v",
			ByArith(vDef, tPositive, σPositive))
		root := a.Have(
			"√v is σ√T, the square of the positive σ√T being σ²T",
			"real_sqrt(v) = σ * real_sqrt(T)",
			ByArith(
				vDef,
				tPositive,
				σPositive,
				real_sqrt.SqrtPos.At(T),
				real_sqrt.SqrtPowTwo.At(T),
				real_sqrt.SqrtUnique.At(v, a.TermAs[Real]("σ * real_sqrt(T)"))))
		shift := a.Have(
			"S·e^a is e^{log S + a}, so the payoff is g",
			"«payoff» = g",
			Funext(),
			Derive(func(b *Argument) {
				b.FixAs[Real]()
				exponent := b.Have(
					"m + σw is log S plus the payoff's exponent",
					"m + σ * w = log(S) + ((r - σ ^ 2 / &2) * T + σ * w)",
					ByArith(mDef))
				b.Show(
					"e^{log S} is S",
					gDef.Rw(),
					By(
						exponent,
						sPositive,
						real_exp_log.ExpLog.At(S),
						real_exp_log.ExpAdd.At(logS, b.TermAs[Real]("(r - σ ^ 2 / &2) * T + σ * w"))))
			}))
		hBorel := a.Have(
			"h: x ↦ max(e^x − K, 0) is Borel: e^x − K is continuous, and a maximum of Borel functions is Borel",
			"real_measurable(𝕌, borel_sets(real_topology), λx:real. max(exp(x) - K, &0))",
			By(
				borel_function.LineBorelSigmaAlgebra,
				real_exp_log.ExpContinuous,
				real_continuous.ContinuousOnConst.At(K, line),
				real_continuous.ContinuousOnSub.At(
					a.TermAs[Fun[Real, Real]]("real_exp"),
					a.TermAs[Fun[Real, Real]]("λx:real. K"),
					line),
				borel_function.ContinuousBorelMeasurable.At(excess),
				measurable_function.RealMeasurableConst.At(line, borel, zero),
				measurable_function.RealMeasurableMax.At(
					line, borel, excess, a.TermAs[Fun[Real, Real]]("λx:real. &0"))))
		gBorel := a.Have(
			"so is g, its composite with the affine map w ↦ m + σw",
			"real_measurable(𝕌, borel_sets(real_topology), g)",
			By(
				gDef,
				hBorel,
				borel_function.LineBorelSigmaAlgebra,
				borel_function.RealMeasurableIdentity,
				measurable_function.RealMeasurableConst.At(line, borel, m),
				measurable_function.RealMeasurableScale.At(line, borel, a.TermAs[Fun[Real, Real]]("λx:real. x"), σ),
				measurable_function.RealMeasurableAdd.At(
					line,
					borel,
					a.TermAs[Fun[Real, Real]]("λw:real. m"),
					a.TermAs[Fun[Real, Real]]("λw:real. σ * w")),
				borel_function.RealMeasurableCompose.At(
					line, borel, a.TermAs[Fun[Real, Real]]("λw:real. m + σ * w"), h)))
		standard := a.Have(
			"read at the standard law, g at √T·y is max(e^{m + √v·y} − K, 0), √v being σ√T",
			"(λy:real. g(&0 + real_sqrt(T) * y)) = (λy:real. max(exp(m + real_sqrt(v) * y) - K, &0))",
			Funext(),
			Derive(func(b *Argument) {
				y := b.FixAs[Real]()
				exponent := b.Have(
					"the exponents agree",
					"m + σ * (&0 + real_sqrt(T) * y) = m + real_sqrt(v) * y",
					ByArith(Scaled(y, root)))
				b.Show(
					"so do the payoffs",
					gDef.Rw(),
					By(exponent))
			}))
		lawChange := a.Have(
			"under N(0, T), g is integrable with the lognormal call's expectation at N(m, v)",
			"real_integrable(𝕌, borel_sets(real_topology), normal_distribution(&0, T), g) ∧ "+
				"expectation(𝕌, borel_sets(real_topology), normal_distribution(&0, T), g) = "+
				"exp(m + v / &2) * standard_normal_cdf((m + v - log(K)) / real_sqrt(v)) - "+
				"K * standard_normal_cdf((m - log(K)) / real_sqrt(v))",
			By(
				tPositive,
				vPositive,
				kPositive,
				hBorel,
				gBorel,
				standard,
				normal_distribution.NormalDistributionAffine.At(zero, T, g),
				normal_distribution.NormalDistributionAffine.At(m, v, h),
				LognormalCallExpectation.At(m, v, K)))
		exponents := a.Have(
			"m + v/2 is log S + rT, and m + v − log K and m − log K are the numerators of d₁ and d₂",
			"m + v / &2 = log(S) + r * T ∧ "+
				"m + v - log(K) = log(S / K) + (r + σ ^ 2 / &2) * T ∧ "+
				"m - log(K) = log(S / K) + (r - σ ^ 2 / &2) * T",
			ByArith(mDef, vDef, kPositive, sPositive, real_exp_log.LogDiv.At(S, K)))
		value := a.Have(
			"so the expected payoff is S·e^{rT}·Φ(d₁) − K·Φ(d₂)",
			"expectation(𝕌, borel_sets(real_topology), normal_distribution(&0, T), g) = "+
				"S * exp(r * T) * standard_normal_cdf(«d1»(S, T)) - K * standard_normal_cdf(«d2»(S, T))",
			By(
				sPositive,
				lawChange,
				exponents,
				root,
				real_exp_log.ExpLog.At(S),
				real_exp_log.ExpAdd.At(logS, rT)))
		a.Show(
			"discounted by e^{−rT} = 1/e^{rT}, it is S·Φ(d₁) − K·e^{−rT}·Φ(d₂), the Black–Scholes price",
			shift.Rw(),
			// The price is opened in the goal alone, by Simp: an Unfold would
			// open the hypotheses as well and split lawChange, which the close reads.
			Simp(Fwd(BlackScholesCallDef), Fwd(real_exp_log.ExpNeg)),
			ByArith(
				lawChange,
				Scaled(a.TermAs[Real]("real_inv(exp(r * T))"), value),
				real_exp_log.ExpPositive.At(rT)))
	}),
})}
