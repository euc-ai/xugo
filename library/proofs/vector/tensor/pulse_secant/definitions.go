package pulse_secant

import (
	"github.com/euc-ai/xugo/library/registry"
)

var SecantShellDef = secantShellDefThm{family.Define(registry.DefEntry{
	Name:  "SecantShellDef",
	Key:   "prop_d51c459eee19a374",
	Deps:  []registry.EntryLike{},
	Const: "secant_shell",
	Type:  "num → num → real → (num → real) → bool",
	Equations: []string{
		"∀q:num. ∀k:num. ∀B:real. ∀P:(num → real). " +
			"    secant_shell(q, k, B, P) ⇔ " +
			"    &k ≤ max(|P(0)|, |P(1)| / (B ^ 120 + &1)) ∧ max(|P(0)|, |P(1)| / (B ^ 120 + &1)) ≤ &q * &k",
	},
})}

var SecantGainDef = secantGainDefThm{family.Define(registry.DefEntry{
	Name:  "SecantGainDef",
	Key:   "prop_18ed41579dc8e55a",
	Deps:  []registry.EntryLike{},
	Const: "secant_gain",
	Type:  "num → num → real → (num → real) → real",
	Equations: []string{
		"∀q:num. ∀k:num. ∀B:real. ∀P:(num → real). " +
			"    secant_gain(q, k, B, P) = " +
			"    COND(&2 * P(0) ≤ P(1) ∧ " +
			"        P(1) ≤ &3 * P(0) ∧ " +
			"        &1 + &2 / B ^ 2 ≤ P(0) / &k ∧ " +
			"        P(0) / &k ≤ &q - &2 / B ^ 2, " +
			"        (&1 - &3 * &q / B ^ 2) * P(0) / B ^ 105, " +
			"        &0)",
	},
})}

var SecantInputDef = secantInputDefThm{family.Define(registry.DefEntry{
	Name:  "SecantInputDef",
	Key:   "prop_91e4a036ef652997",
	Deps:  []registry.EntryLike{},
	Const: "secant_input",
	Type:  "num → real → (real → real) → (num → real) → real",
	Equations: []string{
		"∀q:num. ∀B:real. ∀ψ:(real → real). ∀P:(num → real). " +
			"    secant_input(q, B, ψ, P) = " +
			"    max(pulse_taper(q, B, ψ, &0, P(0)) / B ^ 60 - " +
			"        max(P(0) + P(1), max(-(B ^ 120 * P(0)) - P(1), &0)), " +
			"        &0)",
	},
})}

var SecantPriceDef = secantPriceDefThm{family.Define(registry.DefEntry{
	Name:  "SecantPriceDef",
	Key:   "prop_fcd5173dcc228521",
	Deps:  []registry.EntryLike{},
	Const: "secant_price",
	Type: "num → " +
		"num → " +
		"num → " +
		"real → " +
		"(real → real) → " +
		"(site_tensor(num, num → real) → real) → " +
		"set(num) → " +
		"((num → real) → num → num → num) → " +
		"(num → num → num) → " +
		"(num → complex → num) → " +
		"(num → num → num → complex) → " +
		"((num → real) → real) → " +
		"real → " +
		"real",
	Equations: []string{
		"∀q:num. " +
			"∀k:num. " +
			"∀n:num. " +
			"∀B:real. " +
			"∀ψ:(real → real). " +
			"∀J:(site_tensor(num, num → real) → real). " +
			"∀E:set(num). " +
			"∀Z:((num → real) → num → num → num). " +
			"∀Y:(num → num → num). " +
			"∀red:(num → complex → num). " +
			"∀v:(num → num → num → complex). " +
			"∀F:((num → real) → real). " +
			"∀t:real. " +
			"    secant_price(q, k, n, B, ψ, J, E, Z, Y, red, v, F, t) = " +
			"    probe_cost(digit_ring(q), " +
			"        J, " +
			"        E, " +
			"        Z, " +
			"        {i:num | i < 2 * n}, " +
			"        λi:num. λe:num. COND(e ∈ E, COND(i < n, Y(e, i), red(1, v(k, i - n, e))), 0), " +
			"        λi:num. λP:(num → real). " +
			"            COND(i < n, " +
			"                min(pulse_taper(q, B, ψ, &0, P(0)) / B ^ 60, max(B ^ 125 - |P(1)|, &0)), " +
			"                t * min(F(P), &k * pulse_taper(q, B, ψ, &1 / B ^ 2, P(0) / &k)))) / " +
			"    &n",
	},
})}

var SecantCompletionDef = secantCompletionDefThm{family.Define(registry.DefEntry{
	Name: "SecantCompletionDef",
	Key:  "prop_5aafb3ce965bcc1e",
	Deps: []registry.EntryLike{
		SecantGainDef,
		SecantInputDef,
		SecantShellDef,
	},
	Const: "secant_completion",
	Type:  "num → num → real → (real → real) → real",
	Equations: []string{
		"∀q:num. ∀k:num. ∀B:real. ∀ψ:(real → real). " +
			"    secant_completion(q, k, B, ψ) = " +
			"    radial_cost(λP:(num → real). " +
			"            COND(secant_shell(q, k, B, P), " +
			"                max(P(1) - " +
			"                    P(0) - " +
			"                    max(-(B ^ 5000 * P(0)), &0) - " +
			"                    &k * " +
			"                    secant_input(q, " +
			"                        B, " +
			"                        ψ, " +
			"                        (λi:num. COND(i = 0, P(0) / &k, COND(i = 1, -(P(1)) / &k, &0)))) - " +
			"                    secant_gain(q, k, B, P), " +
			"                    &0), " +
			"                &0))",
	},
})}
