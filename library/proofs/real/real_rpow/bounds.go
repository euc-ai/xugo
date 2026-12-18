// bounds.go — a power t^a dominated by a multiple of e^(t/2), a rate built
// from negative powers of n + 1 tending to 0, and a number bounded by B·u^σ
// for every small u > 0 being at most 0.

package real_rpow

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/real/real_exp_log"
	"github.com/euc-ai/xugo/library/proofs/real/real_sequences"
	"github.com/euc-ai/xugo/library/proofs/real/real_sup_inf"
	"github.com/euc-ai/xugo/library/registry"
)

// RpowExpDomination — a power t^a of a nonnegative t is at most
// (2a)^a·e^(t/2): the tangent bound gives t/(2a) ≤ e^(t/(2a)), and raising
// both sides to the power a turns it into (t/(2a))^a ≤ e^(t/2).
var RpowExpDomination = rpowExpDominationThm{family.Add(registry.ProofEntry{
	Name: "RpowExpDomination",
	Key:  "prop_d41bb73d8c486cab",
	Build: family.Theorem(Statement{
		Binders:    "∀a t:real.",
		Hypotheses: []string{"&0 < a", "&0 ≤ t"},
		Conclusion: "real_rpow(t, a) ≤ real_rpow(&2 * a, a) * exp(t / &2)",
	}, func(arg *Argument, a, t *Expr[Real], positive, nonneg Fact) {
		ratio := arg.TermAs[Real]("t / (&2 * a)")
		scale := arg.TermAs[Real]("&2 * a")
		lifted := arg.TermAs[Real]("exp(t / (&2 * a))")
		tangent := arg.Have(
			"t/(2a) lies below its exponential, by the tangent bound",
			"t / (&2 * a) ≤ exp(t / (&2 * a))",
			ByArith(real_exp_log.ExpTangent.At(ratio)))
		raised := arg.Have(
			"raising both sides to the positive power a keeps the order",
			"real_rpow(t / (&2 * a), a) ≤ real_rpow(exp(t / (&2 * a)), a)",
			ByArith(nonneg, positive, tangent, RpowLessEqBase.At(ratio, lifted, a)))
		exponent := arg.Have(
			"a·t/(2a) = t/2",
			"a * (t / (&2 * a)) = t / &2",
			ByArith(positive))
		exponential := arg.Have(
			"the a-th power of e^(t/(2a)) is e^(t/2)",
			"real_rpow(exp(t / (&2 * a)), a) = exp(t / &2)",
			By(
				exponent,
				RpowExp.At(lifted, a),
				real_exp_log.LogExp.At(ratio),
				real_exp_log.ExpPositive.At(ratio)))
		split := arg.Have(
			"t^a = (2a)^a·(t/(2a))^a",
			"real_rpow(t, a) = real_rpow(&2 * a, a) * real_rpow(t / (&2 * a), a)",
			ByArith(nonneg, positive, RpowMulBase.At(scale, ratio, a)))
		arg.Show(
			"multiply the raised bound by (2a)^a ≥ 0",
			ByArith(split, exponential, raised, RpowNonneg.At(scale, a)))
	}),
})}

// PowerRateTendsToZero — the rate (n + 1)^(−σ)/σ + C·(n + 1)^(−1) tends to 0
// for σ > 0: each power of n + 1 with a negative exponent does.
var PowerRateTendsToZero = powerRateTendsToZeroThm{family.Add(registry.ProofEntry{
	Name: "PowerRateTendsToZero",
	Key:  "prop_b8e00ddb9f508030",
	Build: family.Theorem(Statement{
		Binders:    "∀σ C:real.",
		Hypotheses: []string{"&0 < σ"},
		Conclusion: "(λn:num. real_inv(σ) * real_rpow(&(n + 1), -σ) + C * real_rpow(&(n + 1), -&1)) ⟶ &0",
	}, func(a *Argument, σ, C *Expr[Real], positive Fact) {
		first := a.TermAs[Fun[Nat, Real]]("λn:num. real_rpow(&(n + 1), -σ)")
		second := a.TermAs[Fun[Nat, Real]]("λn:num. real_rpow(&(n + 1), -&1)")
		zero := a.TermAs[Real]("&0")
		a.Show(
			"scale the two vanishing powers and add",
			ByArith(
				positive,
				RpowNegTendsToZero.At(σ),
				RpowNegTendsToZero.At(a.TermAs[Real]("&1")),
				real_sequences.LimitScale.At(first, zero, a.TermAs[Real]("real_inv(σ)")),
				real_sequences.LimitScale.At(second, zero, C),
				real_sequences.LimitAdd.At(
					a.TermAs[Fun[Nat, Real]]("λn:num. real_inv(σ) * real_rpow(&(n + 1), -σ)"),
					a.TermAs[Fun[Nat, Real]]("λn:num. C * real_rpow(&(n + 1), -&1)"),
					a.TermAs[Real]("real_inv(σ) * &0"),
					a.TermAs[Real]("C * &0"))))
	}),
})}

// NonposFromPowerBound — a number x bounded by B·u^σ for every u in (0, c],
// σ > 0, is at most zero: were x positive, u = min(c, (x/(|B| + 1))^(1/σ))
// would give x ≤ |B|·x/(|B| + 1) < x.
var NonposFromPowerBound = nonposFromPowerBoundThm{family.Add(registry.ProofEntry{
	Name: "NonposFromPowerBound",
	Key:  "prop_9dff57e36af7cd6e",
	Build: family.Theorem(Statement{
		Binders: "∀x B σ c:real.",
		Hypotheses: []string{
			"&0 < σ",
			"&0 < c",
			"∀u:real. &0 < u ∧ u ≤ c ⇒ x ≤ B * real_rpow(u, σ)",
		},
		Conclusion: "x ≤ &0",
	}, func(arg *Argument, x, B, σ, c *Expr[Real], exponent, positive, bounded Fact) {
		arg.Cases(arg.TermAs[Bool]("&0 < x"))
		arg.When(
			"were x positive, a small enough u would make B·u^σ fall below x",
			func(b *Argument, xPositive Fact) {
				tolerance := b.TermAs[Real]("x / (|B| + &1)")
				root := b.TermAs[Real]("real_rpow(x / (|B| + &1), &1 / σ)")
				u := b.TermAs[Real]("min(c, real_rpow(x / (|B| + &1), &1 / σ))")
				slack := b.Have(
					"δ = x/(|B| + 1) is positive, and |B|·δ < x",
					"&0 < x / (|B| + &1) ∧ |B| * (x / (|B| + &1)) < x",
					ByArith(xPositive))
				choice := b.Have(
					"u = min(c, δ^(1/σ)) lies in (0, c] and below δ^(1/σ)",
					"&0 < min(c, real_rpow(x / (|B| + &1), &1 / σ)) ∧ "+
						"min(c, real_rpow(x / (|B| + &1), &1 / σ)) ≤ c ∧ "+
						"min(c, real_rpow(x / (|B| + &1), &1 / σ)) ≤ real_rpow(x / (|B| + &1), &1 / σ)",
					ByArith(
						positive,
						slack,
						real_sup_inf.LessThanMin.At(c, root, b.TermAs[Real]("&0")),
						real_sup_inf.MinLowerBound.At(c, root),
						RpowPositive.At(tolerance, b.TermAs[Real]("&1 / σ"))))
				small := b.Have(
					"so u^σ ≤ (δ^(1/σ))^σ = δ",
					"real_rpow(min(c, real_rpow(x / (|B| + &1), &1 / σ)), σ) ≤ x / (|B| + &1)",
					ByArith(
						exponent,
						slack,
						choice,
						RpowLessEqBase.At(u, root, σ),
						RpowRpow.At(tolerance, b.TermAs[Real]("&1 / σ"), σ),
						RpowOneExponent.At(tolerance)))
				b.Show(
					"then x ≤ B·u^σ ≤ |B|·δ < x",
					ByArith(bounded.At(u), slack, small, choice, RpowNonneg.At(u, σ)))
			})
		arg.Otherwise(
			"otherwise x ≤ 0 already",
			func(b *Argument, notPositive Fact) {
				b.Show(
					"x is not positive",
					ByArith(notPositive))
			})
	}),
})}
