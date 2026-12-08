// definitions.go — the Black–Scholes price of a European call.

package black_scholes

import (
	"github.com/euc-ai/xugo/library/registry"
)

// BlackScholesCallDef — `black_scholes_call(S, K, r, σ, τ)` is
// S·Φ(d₁) − K·e^{−rτ}·Φ(d₂), the price of a European call on a stock
// at S with strike K, interest rate r, volatility σ and time τ to
// maturity, where d₁ = (log(S/K) + (r + σ²/2)τ)/(σ√τ) and
// d₂ = (log(S/K) + (r − σ²/2)τ)/(σ√τ) = d₁ − σ√τ.
var BlackScholesCallDef = blackScholesCallDefThm{family.Define(registry.DefEntry{
	Name:  "BlackScholesCallDef",
	Key:   "prop_6982694cc4417132",
	Const: "black_scholes_call",
	Type:  "real → real → real → real → real → real",
	Reading: "The formula is the call's price for 0 < S, 0 < K, 0 < σ and 0 < τ, and " +
		"every statement about the price asks them. Outside them it is a number with no " +
		"reading: at τ = 0 or σ = 0 both arguments of Φ divide by zero and are 0, and the " +
		"logarithm of a nonpositive ratio is unspecified. The third argument r is any real.",
	Equations: []string{
		"∀S K r σ τ:real. " +
			"    black_scholes_call(S, K, r, σ, τ) = " +
			"    S * standard_normal_cdf((log(S / K) + (r + σ ^ 2 / &2) * τ) / (σ * real_sqrt(τ))) - " +
			"    K * " +
			"    exp(-(r * τ)) * " +
			"    standard_normal_cdf((log(S / K) + (r - σ ^ 2 / &2) * τ) / (σ * real_sqrt(τ)))",
	},
})}
