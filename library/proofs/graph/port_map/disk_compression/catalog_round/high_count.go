package catalog_round

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/real/real_int"
	"github.com/euc-ai/xugo/library/registry"
)

// ClipHighCount — when every exponent e(i) is at least −L·w, the total exponent d + Σ e is at most
// 0 and d ≥ −L·w·N, with card(I) ≤ N, at most N/B of the exponents reach 2B·L·w: each index
// contributes 2B·L·w if its exponent is that high and 0 otherwise, at most e(i) + L·w in either
// case, so 2B·L·w times the count is at most Σ e + card(I)·L·w ≤ 2L·w·N. The high exponents are
// bounded only together with the others, by subtraction from the total.
var ClipHighCount = clipHighCountThm{family.Add(registry.ProofEntry{
	Name: "ClipHighCount",
	Key:  "prop_e9660b7148c33324",
	Build: family.Theorem(Statement{
		Binders: "∀I:set(A). ∀e:(A → int). ∀B L w N:num. ∀d:int.",
		Hypotheses: []string{
			"finite(I)",
			"0 < L",
			"0 < w",
			"card(I) ≤ N",
			"∀i:A. i ∈ I ⇒ -(L * w) ≤ e(i)",
			"-(L * w * N) ≤ d",
			"d + Σ_{i∈I} e(i) ≤ 0",
		},
		Conclusion: "B * card(«high shifts») ≤ N",
		Abbrev: Abbrev{
			{Name: "high shifts", Text: "{i:A | i ∈ I ∧ 2 * B * L * w ≤ e(i)}"},
		},
	},
		func(
			a *Argument,
			I *Expr[Set[A]],
			e *Arrow[A, Int],
			B, L, w, N *Expr[Nat],
			d *Expr[Int],
			finite, positiveL, positiveW, few, floor, oldExponent, total Fact,
		) {
			height := a.TermAs[Real]("real_of_num(2 * B * L * w)")
			depth := a.TermAs[Real]("real_of_num(L * w)")
			contributions := a.Have(
				"each index contributes 2B·L·w if its exponent is high and 0 otherwise, at most e(i) + L·w",
				Statement{
					Binders: "∀i:A.",
					Hypotheses: []string{
						"i ∈ I",
					},
					Conclusion: "real_of_num(2 * B * L * w) * COND(int_of_num(2 * B * L * w) ≤ e(i), &1, &0) ≤ " +
						"real_of_int(e(i)) + real_of_num(L * w)",
				},
				Derive(func(b *Argument) {
					i := b.FixAs[A]("i")
					inI := b.Assume()
					above := b.Have(
						"e(i) ≥ −L·w, read in the reals",
						"-real_of_num(L * w) ≤ real_of_int(e(i))",
						ByArith(
							floor.At(i),
							inI,
							real_int.LessEqBridge.At(b.TermAs[Int]("-int_of_num(L * w)"), e.Apply(i)),
							real_int.NegBridge.At(b.TermAs[Int]("int_of_num(L * w)")),
							real_int.OfNumBridge.At(b.TermAs[Nat]("L * w"))))
					b.Cases(b.TermAs[Bool]("int_of_num(2 * B * L * w) ≤ e(i)"))
					b.When(
						"a high exponent contributes 2B·L·w ≤ e(i)",
						func(c *Argument, high Fact) {
							c.Show(
								"and L·w is not negative",
								ByArith(
									high,
									above,
									real_int.LessEqBridge.At(c.TermAs[Int]("int_of_num(2 * B * L * w)"), e.Apply(i)),
									real_int.OfNumBridge.At(c.TermAs[Nat]("2 * B * L * w"))))
						})
					b.Otherwise(
						"any other contributes 0 ≤ e(i) + L·w",
						func(c *Argument, notHigh Fact) {
							c.Show(
								"as e(i) ≥ −L·w",
								ByArith(notHigh, above))
						})
				}))
			summed := a.Have(
				"summing over I, 2B·L·w times the count of high exponents is at most Σ e + card(I)·L·w",
				"real_of_num(2 * B * L * w) * real_of_num(card(«high shifts»)) ≤ "+
					"real_of_int(Σ_{i∈I} e(i)) + real_of_num(card(I)) * real_of_num(L * w)",
				ByArith(
					finite,
					contributions,
					real_sum.Monotone.At(
						I,
						a.TermAs[Fun[A, Real]](
							"λi:A. real_of_num(2 * B * L * w) * COND(int_of_num(2 * B * L * w) ≤ e(i), &1, &0)"),
						a.TermAs[Fun[A, Real]]("λi:A. real_of_int(e(i)) + real_of_num(L * w)")),
					real_sum.ScalarLeft.At(
						height,
						a.TermAs[Fun[A, Real]]("λi:A. COND(int_of_num(2 * B * L * w) ≤ e(i), &1, &0)"),
						I),
					real_sum.IndicatorSum.At(I, a.TermAs[Fun[A, Bool]]("λi:A. int_of_num(2 * B * L * w) ≤ e(i)")),
					real_sum.Add.At(
						a.TermAs[Fun[A, Real]]("λi:A. real_of_int(e(i))"),
						a.TermAs[Fun[A, Real]]("λi:A. real_of_num(L * w)"),
						I),
					real_int.IntSumBridge.At(I, e),
					real_sum.Const.At(I, depth)))
			exponents := a.Have(
				"the exponents sum to at most −d ≤ L·w·N",
				"real_of_int(Σ_{i∈I} e(i)) ≤ real_of_num(L * w * N)",
				ByArith(
					oldExponent,
					total,
					real_int.LessEqBridge.At(a.TermAs[Int]("Σ_{i∈I} e(i)"), a.TermAs[Int]("int_of_num(L * w * N)")),
					real_int.OfNumBridge.At(a.TermAs[Nat]("L * w * N"))))
			fewer := a.Have(
				"card(I) ≤ N, scaled by L·w",
				"card(I) * (L * w) ≤ N * (L * w)",
				ByArith(few))
			scaled := a.Have(
				"so 2L·w times B·card(«high shifts») is at most 2L·w·N",
				"B * card(«high shifts») * (2 * L * w) ≤ N * (2 * L * w)",
				ByArith(summed, exponents, fewer))
			a.Show(
				"cancelling the positive 2L·w",
				ByArith(scaled, positiveL, positiveW))
		}),
})}
