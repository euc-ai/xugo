// shifted_products.go — the rising factorials s(s + 1)…(s + n − 1) on the
// right half-plane: a bound for their modulus, that they do not vanish there,
// and that each is an entire function of s.

package gamma_factors

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_abs"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_derivative"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_field"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/real/real_exp_log"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_pow"
	"github.com/euc-ai/xugo/library/proofs/real/real_rpow"
	"github.com/euc-ai/xugo/library/proofs/real/tower/real_construction"
	"github.com/euc-ai/xugo/library/registry"
)

// RisingBound — for Re s = σ > 0 and n ≥ 1 the rising factorial s(s + 1)…(s + n)
// has modulus at most |s|·n!·n^σ·e^(σ + |s|²). Each factor satisfies
// |s + m|² = m²(1 + 2σ/m + |s|²/m²) ≤ m²·e^(2σ/m + |s|²/m²); the exponents
// 2σ/m telescope against log m through log(m) + 1/(m + 1) ≤ log(m + 1), and
// the exponents |s|²/m² against 1/m through 1/(m + 1)² ≤ 1/m − 1/(m + 1).
// The induction runs on the squared modulus, and the bound follows by taking
// square roots.
var RisingBound = risingBoundThm{family.Add(registry.ProofEntry{
	Name: "RisingBound",
	Key:  "prop_68eb40d2e588b8cb",
	Build: family.Sections(Statement{
		Binders:    "∀s:complex. ∀n:num.",
		Hypotheses: []string{"&0 < re(s)", "0 < n"},
		Conclusion: "|complex_rising(s, n + 1)| ≤ " +
			"|s| * &factorial(n) * real_rpow(&n, re(s)) * exp(re(s) + |s| ^ 2)",
	}, func(ctx *Script, headline string) *GoalStackNode {
		logStep := ctx.Lemma(Statement{
			Binders:    "∀m:real.",
			Hypotheses: []string{"&0 < m"},
			Conclusion: "log(m) + &1 / (m + &1) ≤ log(m + &1)",
		}, func(a *Argument, m *Expr[Real], positive Fact) {
			step := a.TermAs[Real]("&1 / (m + &1)")
			growth := a.Have(
				"e^(1/(m + 1)) ≤ (m + 1)/m, since the tangent bound at −1/(m + 1) gives e^(−1/(m + 1)) ≥ m/(m + 1)",
				"m * exp(&1 / (m + &1)) ≤ m + &1",
				ByArith(
					positive,
					real_exp_log.ExpTangent.At(a.TermAs[Real]("-(&1 / (m + &1))")),
					real_exp_log.ExpAdd.At(a.TermAs[Real]("-(&1 / (m + &1))"), step),
					real_exp_log.ExpZero,
					real_exp_log.ExpPositive.At(step)))
			a.Show(
				"the exponential is increasing, so the logarithms compare as their arguments do",
				ByArith(
					growth,
					positive,
					real_exp_log.ExpLessIff.At(a.TermAs[Real]("log(m + &1)"), a.TermAs[Real]("log(m) + &1 / (m + &1)")),
					real_exp_log.ExpAdd.At(a.TermAs[Real]("log(m)"), step),
					real_exp_log.ExpLog.At(m),
					real_exp_log.ExpLog.At(a.TermAs[Real]("m + &1"))))
		})
		factorBound := ctx.Lemma(Statement{
			Binders:    "∀s:complex. ∀m:real.",
			Hypotheses: []string{"&0 < re(s)", "&0 < m"},
			Conclusion: "|s + &m| ^ 2 ≤ m ^ 2 * exp(&2 * re(s) / m + |s| ^ 2 / m ^ 2)",
		}, func(a *Argument, s *Expr[Complex], m *Expr[Real], rePositive, mPositive Fact) {
			shifted := a.TermAs[Complex]("s + &m")
			expansion := a.Have(
				"|s + m|² = m² + 2·re(s)·m + |s|²",
				"|s + &m| ^ 2 = m ^ 2 + &2 * re(s) * m + |s| ^ 2",
				ByArith(
					complex_abs.AbsSquare.At(shifted),
					complex_abs.AbsSquare.At(s),
					complex_field.PartsAdd.At(s, a.TermAs[Complex]("&m")),
					complex_field.PartsOfReal.At(m)))
			a.Show(
				"1 + x ≤ eˣ at x = 2·re(s)/m + |s|²/m², multiplied by m²",
				ByArith(
					expansion,
					rePositive,
					mPositive,
					real_exp_log.ExpTangent.At(a.TermAs[Real]("&2 * re(s) / m + |s| ^ 2 / m ^ 2"))))
		})
		squared := ctx.Lemma(Statement{
			Binders:    "∀s:complex. ∀n:num.",
			Hypotheses: []string{"&0 < re(s)"},
			Conclusion: "|complex_rising(s, n + 1 + 1)| ^ 2 ≤ " +
				"|s| ^ 2 * " +
				"&factorial(n + 1) ^ 2 * " +
				"exp(&2 * re(s) * (&1 + log(&(n + 1))) + |s| ^ 2 * (&2 - &1 / &(n + 1)))",
		}, func(a *Argument, s *Expr[Complex], n *Expr[Nat], rePositive Fact) {
			a.Induct(n)
			a.Base(
				"at n = 0 the product is s(s + 1)",
				func(b *Argument) {
					first := b.Have(
						"the rising factorial of length 1 is s",
						"complex_rising(s, 1) = s",
						ByArith(b.Simplified(
							complex_field.ComplexRisingSucc.At(s, b.TermAs[Nat]("0")),
							Fwd(complex_field.ComplexRisingZero))))
					modulus := b.Have(
						"the modulus of s(s + 1) is |s + 1|·|s|",
						"|complex_rising(s, 1 + 1)| = |s + &1| * |s|",
						ByArith(
							first,
							complex_field.ComplexRisingSucc.At(s, b.TermAs[Nat]("1")),
							complex_abs.AbsMul.At(b.TermAs[Complex]("s + &1"), s)))
					factor := b.Have(
						"the factor bound at m = 1",
						"|s + &1| ^ 2 ≤ exp(&2 * re(s) + |s| ^ 2)",
						ByArith(rePositive, real_order_ring.ZeroLessThanOne, At(factorBound, s, b.TermAs[Real]("&1"))))
					unit := b.Have(
						"1! = 1",
						"factorial(0 + 1) = 1",
						ByArith(nat_arith.Factorial))
					exponent := b.Have(
						"at n = 0 the exponent is 2σ + |s|², as log 1 = 0",
						"&2 * re(s) * (&1 + log(&(0 + 1))) + |s| ^ 2 * (&2 - &1 / &(0 + 1)) = &2 * re(s) + |s| ^ 2",
						ByArith(real_exp_log.LogOne))
					b.Do(exponent.Rw())
					b.Show(
						"multiply the factor bound by |s|²",
						ByArith(
							unit,
							modulus,
							factor,
							real_pow.PowTwoNonneg.At(b.TermAs[Real]("|s|")),
							real_order_ring.LessEqMulLeft.At(
								b.TermAs[Real]("|s| ^ 2"),
								b.TermAs[Real]("|s + &1| ^ 2"),
								b.TermAs[Real]("exp(&2 * re(s) + |s| ^ 2)"))))
				})
			a.Step(
				"the factor s + n + 2 multiplies the bound by (n + 2)²·e^(2σ/(n + 2) + |s|²/(n + 2)²)",
				func(b *Argument, ih Fact) {
					b.Do(Simp(Fwd(nat_arith.Add1)))
					modulus := b.Have(
						"the new product is the old one times s + n + 2",
						"|complex_rising(s, n + 1 + 1 + 1)| ^ 2 = "+
							"|s + &(n + 1 + 1)| ^ 2 * |complex_rising(s, n + 1 + 1)| ^ 2",
						ByArith(
							complex_field.ComplexRisingSucc.At(s, b.TermAs[Nat]("n + 1 + 1")),
							complex_abs.AbsMul.At(
								b.TermAs[Complex]("s + &(n + 1 + 1)"),
								b.TermAs[Complex]("complex_rising(s, n + 1 + 1)"))))
					factor := b.Have(
						"the factor bound at m = n + 2",
						"|s + &(n + 1 + 1)| ^ 2 ≤ "+
							"&(n + 1 + 1) ^ 2 * exp(&2 * re(s) / &(n + 1 + 1) + |s| ^ 2 / &(n + 1 + 1) ^ 2)",
						ByArith(rePositive, At(factorBound, s, b.TermAs[Real]("&(n + 1 + 1)"))))
					logarithms := b.Have(
						"log(n + 1) + 1/(n + 2) ≤ log(n + 2)",
						"log(&(n + 1)) + &1 / &(n + 1 + 1) ≤ log(&(n + 1 + 1))",
						ByArith(At(logStep, b.TermAs[Real]("&(n + 1)"))))
					telescoping := b.Have(
						"1/(n + 2)² ≤ 1/(n + 1) − 1/(n + 2)",
						"&1 / &(n + 1 + 1) ^ 2 ≤ &1 / &(n + 1) - &1 / &(n + 1 + 1)",
						ByArith())
					exponents := b.Have(
						"the exponent grows by at least what the new factor contributes",
						"&2 * re(s) * (&1 + log(&(n + 1))) + "+
							"|s| ^ 2 * (&2 - &1 / &(n + 1)) + "+
							"(&2 * re(s) / &(n + 1 + 1) + |s| ^ 2 / &(n + 1 + 1) ^ 2) ≤ "+
							"&2 * re(s) * (&1 + log(&(n + 1 + 1))) + |s| ^ 2 * (&2 - &1 / &(n + 1 + 1))",
						ByArith(
							logarithms,
							telescoping,
							rePositive,
							real_order_ring.LessEqMulLeft.At(
								b.TermAs[Real]("&2 * re(s)"),
								b.TermAs[Real]("log(&(n + 1)) + &1 / &(n + 1 + 1)"),
								b.TermAs[Real]("log(&(n + 1 + 1))")),
							real_order_ring.LessEqMulLeft.At(
								b.TermAs[Real]("|s| ^ 2"),
								b.TermAs[Real]("&1 / &(n + 1 + 1) ^ 2"),
								b.TermAs[Real]("&1 / &(n + 1) - &1 / &(n + 1 + 1)")),
							real_pow.PowTwoNonneg.At(b.TermAs[Real]("|s|"))))
					old := b.TermAs[Real]("&2 * re(s) * (&1 + log(&(n + 1))) + |s| ^ 2 * (&2 - &1 / &(n + 1))")
					added := b.TermAs[Real]("&2 * re(s) / &(n + 1 + 1) + |s| ^ 2 / &(n + 1 + 1) ^ 2")
					exponentials := b.Have(
						"the exponential is increasing",
						"exp(&2 * re(s) * (&1 + log(&(n + 1))) + |s| ^ 2 * (&2 - &1 / &(n + 1))) * "+
							"exp(&2 * re(s) / &(n + 1 + 1) + |s| ^ 2 / &(n + 1 + 1) ^ 2) ≤ "+
							"exp(&2 * re(s) * (&1 + log(&(n + 1 + 1))) + |s| ^ 2 * (&2 - &1 / &(n + 1 + 1)))",
						ByArith(
							exponents,
							real_exp_log.ExpAdd.At(old, added),
							real_exp_log.ExpLessIff.At(
								b.TermAs[Real]("&2 * re(s) * (&1 + log(&(n + 1 + 1))) + |s| ^ 2 * (&2 - &1 / &(n + 1 + 1))"),
								b.TermAs[Real]("&2 * re(s) * (&1 + log(&(n + 1))) + "+
									"|s| ^ 2 * (&2 - &1 / &(n + 1)) + "+
									"(&2 * re(s) / &(n + 1 + 1) + |s| ^ 2 / &(n + 1 + 1) ^ 2)"))))
					_, topDef := b.LetAs[Real]("F", "&factorial(n + 1 + 1)")
					factorial := b.Have(
						"(n + 2)! = (n + 2)·(n + 1)!",
						"F = &(n + 1 + 1) * &factorial(n + 1)",
						ByArith(
							topDef,
							nat_arith.Factorial,
							real_construction.OfNumMul.At(b.TermAs[Nat]("n + 1 + 1"), b.TermAs[Nat]("factorial(n + 1)"))))
					b.LetAs[Real](
						"A", "exp(&2 * re(s) * (&1 + log(&(n + 1))) + |s| ^ 2 * (&2 - &1 / &(n + 1)))")
					b.LetAs[Real]("B", "exp(&2 * re(s) / &(n + 1 + 1) + |s| ^ 2 / &(n + 1 + 1) ^ 2)")
					b.LetAs[Real](
						"C", "exp(&2 * re(s) * (&1 + log(&(n + 1 + 1))) + |s| ^ 2 * (&2 - &1 / &(n + 1 + 1)))")
					combined := b.Have(
						"the two bounds multiply, every factor being nonnegative",
						"|complex_rising(s, n + 1 + 1 + 1)| ^ 2 ≤ "+
							"&(n + 1 + 1) ^ 2 * B * (|s| ^ 2 * &factorial(n + 1) ^ 2 * A)",
						ByArith(
							modulus,
							factor,
							ih,
							real_pow.PowTwoNonneg.At(b.TermAs[Real]("|s + &(n + 1 + 1)|")),
							real_pow.PowTwoNonneg.At(b.TermAs[Real]("|complex_rising(s, n + 1 + 1)|")),
							real_order_ring.LessEqMul2.At(
								b.TermAs[Real]("|s + &(n + 1 + 1)| ^ 2"),
								b.TermAs[Real]("&(n + 1 + 1) ^ 2 * B"),
								b.TermAs[Real]("|complex_rising(s, n + 1 + 1)| ^ 2"),
								b.TermAs[Real]("|s| ^ 2 * &factorial(n + 1) ^ 2 * A"))))
					weight := b.Have(
						"the weight |s|²·(n + 2)!² is nonnegative",
						"&0 ≤ |s| ^ 2 * F ^ 2",
						ByArith())
					regrouped := b.Have(
						"(n + 2)²·(n + 1)!² = (n + 2)!²",
						"&(n + 1 + 1) ^ 2 * B * (|s| ^ 2 * &factorial(n + 1) ^ 2 * A) = |s| ^ 2 * F ^ 2 * (A * B)",
						ByArith(factorial))
					b.Show(
						"and A·B ≤ C",
						ByArith(
							regrouped,
							weight,
							exponentials,
							combined,
							real_order_ring.LessEqMulLeft.At(
								b.TermAs[Real]("|s| ^ 2 * F ^ 2"),
								b.TermAs[Real]("A * B"),
								b.TermAs[Real]("C"))))
				})
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			s *Expr[Complex],
			n *Expr[Nat],
			rePositive, nPositive Fact,
		) {
			squaredAtN := a.Have(
				"the squared bound at n − 1, as n − 1 + 1 = n",
				"|complex_rising(s, n + 1)| ^ 2 ≤ "+
					"|s| ^ 2 * &factorial(n) ^ 2 * exp(&2 * re(s) * (&1 + log(&n)) + |s| ^ 2 * (&2 - &1 / &n))",
				ByArith(rePositive, nPositive, At(squared, s, a.TermAs[Nat]("n - 1"))))
			power := a.Have(
				"n^σ·e^(σ + |s|²) = e^(σ·log n + σ + |s|²)",
				"real_rpow(&n, re(s)) * exp(re(s) + |s| ^ 2) = exp(re(s) * log(&n) + (re(s) + |s| ^ 2))",
				ByArith(
					nPositive,
					real_rpow.RpowExp.At(a.TermAs[Real]("&n"), a.TermAs[Real]("re(s)")),
					real_exp_log.ExpAdd.At(a.TermAs[Real]("re(s) * log(&n)"), a.TermAs[Real]("re(s) + |s| ^ 2"))))
			half := a.TermAs[Real]("re(s) * log(&n) + (re(s) + |s| ^ 2)")
			exponent := a.Have(
				"the exponent of the squared bound is at most twice σ·log n + σ + |s|²",
				"exp(&2 * re(s) * (&1 + log(&n)) + |s| ^ 2 * (&2 - &1 / &n)) ≤ "+
					"exp(re(s) * log(&n) + (re(s) + |s| ^ 2)) ^ 2",
				ByArith(
					rePositive,
					nPositive,
					real_exp_log.ExpAdd.At(half, half),
					real_exp_log.ExpLessIff.At(
						a.TermAs[Real]("re(s) * log(&n) + (re(s) + |s| ^ 2) + (re(s) * log(&n) + (re(s) + |s| ^ 2))"),
						a.TermAs[Real]("&2 * re(s) * (&1 + log(&n)) + |s| ^ 2 * (&2 - &1 / &n)"))))
			exponentAsPower := a.Have(
				"the same in terms of n^σ",
				"exp(&2 * re(s) * (&1 + log(&n)) + |s| ^ 2 * (&2 - &1 / &n)) ≤ "+
					"(real_rpow(&n, re(s)) * exp(re(s) + |s| ^ 2)) ^ 2",
				By(power, exponent))
			_, factorialDef := a.LetAs[Real]("F", "&factorial(n)")
			weight := a.Have(
				"|s|²·F² is nonnegative",
				"&0 ≤ |s| ^ 2 * F ^ 2",
				ByArith())
			scaled := a.Have(
				"scale by |s|²·F²",
				"|s| ^ 2 * F ^ 2 * exp(&2 * re(s) * (&1 + log(&n)) + |s| ^ 2 * (&2 - &1 / &n)) ≤ "+
					"|s| ^ 2 * F ^ 2 * (real_rpow(&n, re(s)) * exp(re(s) + |s| ^ 2)) ^ 2",
				By(
					weight,
					exponentAsPower,
					real_order_ring.LessEqMulLeft.At(
						a.TermAs[Real]("|s| ^ 2 * F ^ 2"),
						a.TermAs[Real]("exp(&2 * re(s) * (&1 + log(&n)) + |s| ^ 2 * (&2 - &1 / &n))"),
						a.TermAs[Real]("(real_rpow(&n, re(s)) * exp(re(s) + |s| ^ 2)) ^ 2"))))
			squares := a.Have(
				"the squares compare",
				"|complex_rising(s, n + 1)| ^ 2 ≤ (|s| * F * real_rpow(&n, re(s)) * exp(re(s) + |s| ^ 2)) ^ 2",
				ByArith(scaled, squaredAtN))
			a.Show(
				"both sides are nonnegative, so the moduli compare as their squares do",
				ByArith(
					squares,
					factorialDef,
					complex_abs.AbsNonneg.At(a.TermAs[Complex]("complex_rising(s, n + 1)")),
					complex_abs.AbsNonneg.At(s),
					real_rpow.RpowNonneg.At(a.TermAs[Real]("&n"), a.TermAs[Real]("re(s)")),
					real_exp_log.ExpPositive.At(a.TermAs[Real]("re(s) + |s| ^ 2")),
					real_pow.AbsLessEqIffPowTwoLessEq.At(
						a.TermAs[Real]("|complex_rising(s, n + 1)|"),
						a.TermAs[Real]("|s| * F * real_rpow(&n, re(s)) * exp(re(s) + |s| ^ 2)"))))
		})
	}),
})}

// RisingNonzero — on the right half-plane no rising factorial vanishes: the
// real part of each factor s + j is Re s + j > 0.
var RisingNonzero = risingNonzeroThm{family.Add(registry.ProofEntry{
	Name: "RisingNonzero",
	Key:  "prop_a6deb0b012a23379",
	Build: family.Theorem(Statement{
		Binders:    "∀s:complex. ∀n:num.",
		Hypotheses: []string{"&0 < re(s)"},
		Conclusion: "complex_rising(s, n) ≠ &0",
	}, func(a *Argument, s *Expr[Complex], n *Expr[Nat], rePositive Fact) {
		factors := a.Have(
			"no factor vanishes, its real part being re(s) + j > 0",
			"∀j:num. j < n ⇒ s + &j ≠ &0",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("j")
				b.Assume()
				b.Show(
					"the real part of s + j is positive",
					ByArith(
						rePositive,
						complex_field.PartsAdd.At(s, b.TermAs[Complex]("&j")),
						complex_field.PartsOfReal.At(b.TermAs[Real]("&j")),
						complex_field.PartsOfReal.At(b.TermAs[Real]("&0"))))
			}))
		a.Show(
			"so the rising factorial is not zero",
			By(factors, complex_field.ComplexRisingNonzero.At(s, n)))
	}),
})}

// RisingHolomorphic — the rising factorial z(z + 1)…(z + n − 1) is entire:
// induction on n, the empty product being the constant 1 and each step
// multiplying by the entire function z + n.
var RisingHolomorphic = risingHolomorphicThm{family.Add(registry.ProofEntry{
	Name: "RisingHolomorphic",
	Key:  "prop_ff309671d185a8bc",
	Build: family.Theorem("∀n:num. holomorphic_on(𝕌, λz:complex. complex_rising(z, n))",
		func(a *Argument) {
			plane := a.TermAs[Set[Complex]]("𝕌")
			a.Induct("n")
			a.Base(
				"the empty product is the constant 1",
				Simp(Fwd(complex_field.ComplexRisingZero)),
				By(complex_derivative.HolomorphicOnConst.At(plane, a.TermAs[Complex]("&1"))))
			a.Step(
				"the next product is the previous one times z + n",
				func(b *Argument, ih Fact) {
					b.Do(Simp(Fwd(nat_arith.Add1)), Simp(Fwd(complex_field.ComplexRisingSucc)))
					factor := b.TermAs[Fun[Complex, Complex]]("λz:complex. z + &n")
					b.Show(
						"a product of entire functions is entire",
						By(
							ih,
							complex_derivative.HolomorphicOnId.At(plane),
							complex_derivative.HolomorphicOnConst.At(plane, b.TermAs[Complex]("&n")),
							complex_derivative.HolomorphicOnAdd.At(
								plane,
								b.TermAs[Fun[Complex, Complex]]("λz:complex. z"),
								b.TermAs[Fun[Complex, Complex]]("λz:complex. &n")),
							complex_derivative.HolomorphicOnMul.At(
								plane,
								factor,
								b.TermAs[Fun[Complex, Complex]]("λz:complex. complex_rising(z, n)"))))
				})
		}),
})}
