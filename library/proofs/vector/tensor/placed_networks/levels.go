// levels.go — the choice of exterior degree: the level of the exterior
// algebra on Q generators at which the binomial coefficients on either
// side of it stand in the ratios a split index asks for, and the prices of
// the wires of the neighbouring degrees that follow.

package placed_networks

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/binomial"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_monus"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/real/rational"
	"github.com/euc-ai/xugo/library/proofs/real/real_exp_log"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_field"
	"github.com/euc-ai/xugo/library/proofs/real/real_pow"
	"github.com/euc-ai/xugo/library/proofs/real/real_rpow"
	"github.com/euc-ai/xugo/library/registry"
)

// levelChoice — for every exponent s between −1 and 1 there is a degree b
// of the exterior algebra on Q generators, neither 0 nor Q, at which the
// neighbouring binomial ratios C(Q, b + 1)/C(Q, b) = (Q − b)/(b + 1) and
// C(Q, b − 1)/C(Q, b) = b/(Q − b + 1) are at most Q^s and Q^(−s) up to a
// factor three. With P = Q^s, the balance point x = Q/(1 + P) splits Q as
// x + x·P, and Q^(−s) = 1/P turns this into x = Q^(−s)·(Q − x); since
// P ≤ Q, x is at least 1/2. The level just above the integer part m of x
// does both, unless it would reach Q: then x ≥ Q − 1, and the top level
// Q − 1 does, as 1/Q ≤ P.
var levelChoice = levelChoiceThm{family.Add(registry.ProofEntry{
	Name: "levelChoice",
	Key:  "prop_330655f8bc7caf7a",
	Build: family.Theorem(Statement{
		Binders: "∀Q:num. ∀s:real.",
		Hypotheses: []string{
			"2 ≤ Q",
			"-&1 ≤ s",
			"s ≤ &1",
		},
		Conclusion: "∃b:num. " +
			"    1 ≤ b ∧ " +
			"    b + 1 ≤ Q ∧ " +
			"    &(Q - b) ≤ &3 * real_rpow(&Q, s) * &(b + 1) ∧ " +
			"    &b ≤ &3 * real_rpow(&Q, -s) * &(Q - b + 1)",
	},
		func(a *Argument, Q *Expr[Nat], s *Expr[Real], two, lower, upper Fact) {
			q := a.TermAs[Real]("&Q")
			one := a.TermAs[Real]("&1")
			pDef := a.Let("P", a.TermAs[Real]("real_rpow(&Q, s)"))
			Pʹ, pʹDef := a.LetAs[Real]("P'", "real_rpow(&Q, -s)")
			positive := a.Have(
				"powers of the positive Q are positive",
				"&0 < P ∧ &0 < P'",
				ByArith(
					two,
					pDef,
					pʹDef,
					real_rpow.RpowPositive.At(q, s),
					real_rpow.RpowPositive.At(q, a.TermAs[Real]("-s"))))
			reciprocal := a.Have(
				"Q^(−s) is the reciprocal of Q^s",
				"P' = real_inv(P)",
				ByArith(two, pDef, pʹDef, real_rpow.RpowNeg.At(q, s)))
			atMostQ := a.Have(
				"Q^s ≤ Q¹ = Q, as s ≤ 1",
				"P ≤ &Q",
				ByArith(
					two,
					upper,
					pDef,
					real_rpow.RpowLessEqExponent.At(q, s, one),
					real_rpow.RpowOneExponent.At(q)))
			atLeastOneOverQ := a.Have(
				"Q·Q^s = Q^(1 + s) ≥ Q⁰ = 1, as s ≥ −1",
				"&1 ≤ &Q * P",
				ByArith(
					two,
					lower,
					pDef,
					real_rpow.RpowAdd.At(q, one, s),
					real_rpow.RpowOneExponent.At(q),
					real_rpow.RpowLessEqExponent.At(q, a.TermAs[Real]("&0"), a.TermAs[Real]("&1 + s")),
					real_rpow.RpowZeroExponent.At(q)))

			x, xDef := a.LetAs[Real]("x", "&Q / (&1 + P)")
			balance := a.Have(
				"the balance point x splits Q as x + x·Q^s",
				"&Q - x = x * P",
				ByArith(xDef, positive))
			mirrored := a.Have(
				"the balance multiplied by Q^(−s) = 1/Q^s",
				"P' * (&Q - x) = x",
				ByArith(reciprocal, Scaled(Pʹ, balance), positive))
			half := a.Have(
				"x is at least 1/2, since Q = x·(1 + Q^s) ≤ x·(1 + Q) and Q ≥ 2",
				"&1 ≤ &2 * x",
				ByArith(two, positive, balance, atMostQ))
			_, floor := a.Obtain(
				"the integer part m of x",
				"∃m:num. &m ≤ x ∧ x < &m + &1",
				ByArith(half, rational.NonnegIntegerPart.At(x)))

			a.Cases(a.Term("Q ≤ m + 1"))
			a.When(
				"when x is within one of Q the top level Q − 1 serves",
				func(b *Argument, top Fact) {
					below := b.Have(
						"Q − x ≤ 1, so x = Q^(−s)·(Q − x) is at most Q^(−s)",
						"x ≤ P'",
						ByArith(top, mirrored, floor, positive))
					oneLeft := b.Have(
						"one generator lies above the top level",
						"Q - (Q - 1) = 1",
						ByArith(two))
					b.Take(b.Term("Q - 1"))
					b.Show(
						"Q − b = 1 ≤ 3·Q^s·Q as Q·Q^s ≥ 1, and b ≤ m ≤ x ≤ Q^(−s)",
						ByArith(
							top,
							two,
							oneLeft,
							below,
							floor,
							atLeastOneOverQ,
							nat_monus.SubAddCancel.At(Q, b.TermAs[Nat]("1"))))
				})
			a.Otherwise(
				"otherwise the level m + 1 just above x serves",
				func(b *Argument, low Fact) {
					b.Take(b.Term("m + 1"))
					b.Show(
						"Q − b < Q − x = x·Q^s < b·Q^s, and b ≤ x + 1 ≤ 3x = 3·Q^(−s)·(Q − x) ≤ 3·Q^(−s)·(Q − m)",
						ByArith(
							low,
							balance,
							mirrored,
							half,
							floor,
							positive,
							nat_monus.SubAddCancel.At(Q, b.TermAs[Nat]("m + 1"))))
				})
		}),
})}

// ExteriorLevelRatios — for Q ≥ 2 and −1 ≤ s ≤ 1 some degree l between 1 and
// Q − 1 has the logarithms of its neighbouring binomial coefficients within
// log 3 ± s·log Q of its own. The degree is levelChoice's b. The ratio of
// neighbouring entries of row Q turns its two bounds into
// C(Q, b + 1) ≤ 3·Q^s·C(Q, b), at columns b and b + 1, and
// C(Q, b − 1) ≤ 3·Q^(−s)·C(Q, b), at columns b − 1 and b, the entries being
// positive within the row; log is increasing, turns products into sums and
// takes Q^t to t·log Q, which reads both in logarithms.
var ExteriorLevelRatios = exteriorLevelRatiosThm{family.Add(registry.ProofEntry{
	Name: "ExteriorLevelRatios",
	Key:  "prop_f72e31655e797a5d",
	Build: family.Theorem(Statement{
		Binders: "∀Q:num. ∀s:real.",
		Hypotheses: []string{
			"2 ≤ Q",
			"-&1 ≤ s",
			"s ≤ &1",
		},
		Conclusion: "∃l:num. " +
			"    1 ≤ l ∧ " +
			"    l + 1 ≤ Q ∧ " +
			"    log(&(binomial(Q, l + 1))) ≤ log(&(binomial(Q, l))) + log(&3) + s * log(&Q) ∧ " +
			"    log(&(binomial(Q, l - 1))) ≤ log(&(binomial(Q, l))) + log(&3) - s * log(&Q)",
	},
		func(a *Argument, Q *Expr[Nat], s *Expr[Real], two, lower, upper Fact) {
			b, level := a.UnpackAs[Nat](GroupPremises(two, lower, upper, At(levelChoice, Q, s)))
			parts := a.Conjuncts(
				level,
				"level b lies above 0",
				"and below Q",
				"(Q − b)/(b + 1) is at most 3·Q^s",
				"b/(Q − b + 1) is at most 3·Q^(−s)")
			low, high, up, down := parts[0], parts[1], parts[2], parts[3]
			positive := a.Have(
				"columns b − 1, b and b + 1 lie within row Q, so their entries are positive",
				"0 < binomial(Q, b - 1) ∧ 0 < binomial(Q, b) ∧ 0 < binomial(Q, b + 1)",
				ByArith(
					low,
					high,
					binomial.EqZero.At(Q, a.TermAs[Nat]("b - 1")),
					binomial.EqZero.At(Q, b),
					binomial.EqZero.At(Q, a.TermAs[Nat]("b + 1"))))
			above := a.Have(
				"C(Q, b + 1) = C(Q, b)·(Q − b)/(b + 1) is at most 3·Q^s·C(Q, b)",
				"&binomial(Q, b + 1) ≤ &3 * real_rpow(&Q, s) * &binomial(Q, b)",
				ByArith(low, up, positive, At(binomial.BinomialNextRatio, Q, b)))
			below := a.Have(
				"C(Q, b − 1) = C(Q, b)·b/(Q − b + 1) is at most 3·Q^(−s)·C(Q, b)",
				"&binomial(Q, b - 1) ≤ &3 * real_rpow(&Q, -s) * &binomial(Q, b)",
				Derive(func(c *Argument) {
					shift := c.Have(
						"column b − 1 lies one step further from Q than column b",
						"Q - (b - 1) = Q - b + 1",
						ByArith(low, high))
					ratio := c.Have(
						"so the entries at columns b − 1 and b stand in the ratio b : (Q − b + 1)",
						"b * binomial(Q, b) = (Q - b + 1) * binomial(Q, b - 1)",
						ByArith(
							low,
							shift,
							At(binomial.BinomialNextRatio, Q, c.TermAs[Nat]("b - 1")),
							nat_monus.SubAddCancel.At(b, c.TermAs[Nat]("1"))))
					c.Show(
						"b ≤ 3·Q^(−s)·(Q − b + 1), times C(Q, b) and divided by the positive Q − b + 1",
						ByArith(ratio, down, positive, nat_order.ZeroLessThanSuc.At(c.TermAs[Nat]("Q - b"))))
				}))
			logs := a.Have(
				"a bound x ≤ 3·Q^t·y between positive reals, read in logarithms",
				Statement{
					Binders: "∀x y t:real.",
					Hypotheses: []string{
						"&0 < x",
						"&0 < y",
						"x ≤ &3 * real_rpow(&Q, t) * y",
					},
					Conclusion: "log(x) ≤ log(y) + log(&3) + t * log(&Q)",
				},
				Derive(func(c *Argument) {
					x, y, t := c.FixAs[Real](), c.FixAs[Real](), c.FixAs[Real]()
					bound := c.Assume()
					q := c.TermAs[Real]("&Q")
					c.Show(
						"log is increasing, takes 3·Q^t·y to log 3 + log Q^t + log y, and log Q^t = t·log Q",
						ByArith(
							two,
							bound,
							real_exp_log.LogLessIff.At(c.TermAs[Real]("&3 * real_rpow(&Q, t) * y"), x),
							real_exp_log.LogMul.At(c.TermAs[Real]("&3 * real_rpow(&Q, t)"), y),
							real_exp_log.LogMul.At(c.TermAs[Real]("&3"), c.TermAs[Real]("real_rpow(&Q, t)")),
							real_rpow.LogRpow.At(q, t),
							real_rpow.RpowPositive.At(q, t)))
				}))
			a.Take(b)
			centre := a.TermAs[Real]("&binomial(Q, b)")
			a.Show(
				"the two bounds read in logarithms, at t = s and at t = −s",
				ByArith(
					low,
					high,
					positive,
					above,
					below,
					logs.At(a.TermAs[Real]("&binomial(Q, b + 1)"), centre, s),
					logs.At(a.TermAs[Real]("&binomial(Q, b - 1)"), centre, a.TermAs[Real]("-s"))))
		}),
})}

// ExteriorLevelWires — for q ≥ 2, a power n ≥ 1, a length ρ whose wire of q
// labels costs D = ρ·log₂ q > 0, and g with |g| ≤ D, some degree l between 1 and
// qⁿ − 1 of the exterior algebra on qⁿ generators has the wires of length ρ of
// degree l + 1 and l − 1 costing at most n·(g + η) and n·(η − g) more than the
// wire of degree l, η = ρ·log₂ 3 / n the slack: log 3 is the factor three in
// the ratios ExteriorLevelRatios bounds. With s = g/D in [−1, 1],
// ExteriorLevelRatios at qⁿ gives the degree, its neighbouring coefficients
// within log 3 ± s·log qⁿ of its own in logarithms; times ρ / log 2, with
// log qⁿ = n·log q, the term s·log qⁿ becomes n·s·D = n·g and log 3 becomes n·η.
var ExteriorLevelWires = exteriorLevelWiresThm{family.Add(registry.ProofEntry{
	Name: "ExteriorLevelWires",
	Key:  "prop_6428c3a2522a20c8",
	Build: family.Theorem(Statement{
		Binders: "∀q n:num. ∀ρ g:real.",
		Hypotheses: []string{
			"2 ≤ q",
			"1 ≤ n",
			"&0 < «D»",
			"-«D» ≤ g",
			"g ≤ «D»",
		},
		Conclusion: "∃l:num. " +
			"    1 ≤ l ∧ " +
			"    l + 1 ≤ nat_pow(q, n) ∧ " +
			"    ρ * " +
			"    (log(&(binomial(nat_pow(q, n), l + 1))) - log(&(binomial(nat_pow(q, n), l)))) / " +
			"    log(&2) ≤ " +
			"    &n * (g + «slack») ∧ " +
			"    ρ * " +
			"    (log(&(binomial(nat_pow(q, n), l - 1))) - log(&(binomial(nat_pow(q, n), l)))) / " +
			"    log(&2) ≤ " +
			"    &n * («slack» - g)",
		Abbrev: Abbrev{
			// What the wire of length ρ and q labels costs, and the slack of a
			// split at the power n.
			{Name: "D", Text: "ρ * log(&q) / log(&2)"},
			{Name: "slack", Text: "ρ * log(&3) / log(&2) / &n"},
		},
	}, func(
		a *Argument,
		q, n *Expr[Nat],
		ρ, g *Expr[Real],
		two, positive, moving, lower, upper Fact,
	) {
		D, Ddef := a.LetAs[Real]("D", "«D»")
		logTwo := a.Have(
			"2 exceeds 1, so its log is positive",
			"&0 < log(&2)",
			By(real_exp_log.LogPos.At(a.TermAs[Real]("&2"))))
		logQ := a.Have(
			"q is at least 2, so log q is positive",
			"&0 < log(&q)",
			ByArith(two, real_exp_log.LogPos.At(a.TermAs[Real]("&q"))))
		length := a.Have(
			"D is positive, so the wire's length is",
			"&0 ≤ ρ",
			ByArith(moving, Ddef, logQ, logTwo))
		power := a.Have(
			"log qⁿ is n log q",
			"log(&(nat_pow(q, n))) = &n * log(&q)",
			ByArith(two, real_pow.OfNumPow.At(q, n), real_exp_log.LogPow.At(a.TermAs[Real]("&q"), n)))
		Q := a.TermAs[Nat]("nat_pow(q, n)")
		several := a.Have(
			"qⁿ is at least 2",
			"2 ≤ nat_pow(q, n)",
			ByArith(two, positive, nat_order.LessEqSelfPow.At(q, n)))
		s, sDef := a.LetAs[Real]("s", "g / D")
		fraction := a.Have(
			"so s lies in [−1, 1]",
			"-&1 ≤ s ∧ s ≤ &1",
			ByArith(
				sDef,
				Ddef,
				moving,
				lower,
				upper,
				real_order_field.LessEqDivMulLeft.At(a.TermAs[Real]("-&1"), a.TermAs[Real]("g"), D),
				real_order_field.LessEqDivMulRight.At(a.TermAs[Real]("g"), a.TermAs[Real]("&1"), D)))
		l, levelFact := a.UnpackAs[Nat](
			GroupPremises(several, fraction, At(ExteriorLevelRatios, Q, s)), "l")
		level := a.Conjuncts(
			levelFact,
			"l is at least 1",
			"and l + 1 at most qⁿ",
			"the next binomial coefficient is within log 3 + s log qⁿ of l's",
			"the previous one within log 3 − s log qⁿ")
		costLength := a.Have(
			"D log 2 is the length times log q",
			"D * log(&2) = ρ * log(&q)",
			ByArith(Ddef, logTwo))
		midpoint := a.Have(
			"s D is g",
			"s * D = g",
			ByArith(sDef, Ddef, moving))
		slack := a.Have(
			"n times the slack, times log 2, is the length times log 3",
			"&n * «slack» * log(&2) = ρ * log(&3)",
			ByArith(positive, logTwo))
		upTimes := a.Have(
			"times the length, the next coefficient's excess is at most log 3 + s n log q",
			"ρ * (log(&(binomial(nat_pow(q, n), l + 1))) - log(&(binomial(nat_pow(q, n), l)))) ≤ "+
				"ρ * log(&3) + &n * (s * (ρ * log(&q)))",
			ByArith(level[2], Scaled(a.TermAs[Real]("ρ * s"), power), length))
		up := a.Have(
			"so over log 2 the next coefficient costs at most n·(g + «slack») more",
			"ρ * (log(&(binomial(nat_pow(q, n), l + 1))) - log(&(binomial(nat_pow(q, n), l)))) / log(&2) ≤ "+
				"&n * (g + «slack»)",
			ByArith(
				upTimes,
				slack,
				logTwo,
				Scaled(a.TermAs[Real]("&n * log(&2)"), midpoint),
				Scaled(a.TermAs[Real]("&n * s"), costLength),
				real_order_field.LessEqDivMulRight.At(
					a.TermAs[Real]("ρ * (log(&(binomial(nat_pow(q, n), l + 1))) - log(&(binomial(nat_pow(q, n), l))))"),
					a.TermAs[Real]("&n * (g + «slack»)"),
					a.TermAs[Real]("log(&2)"))))
		downTimes := a.Have(
			"times the length, the previous coefficient's excess is at most log 3 − s n log q",
			"ρ * (log(&(binomial(nat_pow(q, n), l - 1))) - log(&(binomial(nat_pow(q, n), l)))) ≤ "+
				"ρ * log(&3) - &n * (s * (ρ * log(&q)))",
			ByArith(level[3], Scaled(a.TermAs[Real]("ρ * s"), power), length))
		down := a.Have(
			"so over log 2 the previous coefficient costs at most n·(«slack» − g) more",
			"ρ * (log(&(binomial(nat_pow(q, n), l - 1))) - log(&(binomial(nat_pow(q, n), l)))) / log(&2) ≤ "+
				"&n * («slack» - g)",
			ByArith(
				downTimes,
				slack,
				logTwo,
				Scaled(a.TermAs[Real]("&n * log(&2)"), midpoint),
				Scaled(a.TermAs[Real]("&n * s"), costLength),
				real_order_field.LessEqDivMulRight.At(
					a.TermAs[Real]("ρ * (log(&(binomial(nat_pow(q, n), l - 1))) - log(&(binomial(nat_pow(q, n), l))))"),
					a.TermAs[Real]("&n * («slack» - g)"),
					a.TermAs[Real]("log(&2)"))))
		a.Take(l)
		a.Show(
			"the degree l",
			By(level[0], level[1], up, down))
	}),
})}
