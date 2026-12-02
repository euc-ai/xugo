// exp_order.go — the order of the exponential function: a lower bound
// from its series, positivity, the bound x·exp(−x) ≤ 1, the exponential
// outgrowing every polynomial, and strict monotonicity.

package real_exp_log

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_polynomial"
	"github.com/euc-ai/xugo/library/proofs/real/real_pow"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_series"
	"github.com/euc-ai/xugo/library/proofs/real/real_sgn_abs"
	"github.com/euc-ai/xugo/library/registry"
)

// ExpLowerBound — exp lies above its tangent line at 0 on the
// nonnegative reals. At x ≥ 0 every term xⁿ/n! of the series is
// nonnegative, so a partial sum is at most the sum exp(x), and the
// partial sum up to 1 is x⁰/0! + x¹/1! = 1 + x.
var ExpLowerBound = expLowerBoundThm{family.Add(registry.ProofEntry{
	Name: "ExpLowerBound",
	Key:  "prop_964a5703d643dd71",
	Build: family.Theorem(Statement{
		Binders: "∀x:real.",
		Hypotheses: []string{
			"&0 ≤ x",
		},
		Conclusion: "&1 + x ≤ exp(x)",
	},
		func(arg *Argument, x *Expr[Real], nonneg Fact) {
			zero, one := arg.TermAs[Nat]("0"), arg.TermAs[Nat]("1")

			terms := arg.Have(
				"every term of the series is nonnegative",
				"∀n:num. &0 ≤ real_pow(x, n) / &factorial(n)",
				Derive(func(d *Argument) {
					n := d.FixAs[Nat]()
					positive := d.Have(
						"n! is not 0, so its image in ℝ is positive",
						"&0 < &factorial(n)",
						ByArith(
							nat_arith.FactorialNonzero.At(n),
							real_order_ring.OfNumLessThan.At(zero, d.TermAs[Nat]("factorial(n)"))))
					d.Show(
						"xⁿ is nonnegative with x, and dividing it by the positive n! keeps it so",
						ByArith(nonneg, positive, real_pow.PowNonneg.At(x, n)))
				}))

			partial := arg.BigOpAs[Nat, Real]("Σ_{k∈0 .. 1} real_pow(x, k) / &factorial(k)")
			first := arg.Have(
				"peeling the top point off the partial sum up to 1 leaves x⁰/0! + x¹/1!, which is 1 + x",
				"Σ_{k∈0 .. 1} real_pow(x, k) / &factorial(k) = &1 + x",
				ByArith(
					real_sum.PeelRight.At(one, zero, partial.Summand()),
					real_sum.IntervalPoint.At(zero, partial.Summand())))

			arg.Show(
				"exp(x) is the sum of the series, and a partial sum of a nonnegative series is at most its sum",
				first.RwRev(), // ↦ Σ_{k∈0 .. 1} xᵏ/k! ≤ exp(x)
				By(
					terms,
					ExpSums,
					real_series.SumsPartialLessEq.At(partial.Summand(), arg.TermAs[Real]("exp(x)"), one)))
		}),
})}

// ExpPositive — exp(x) is the square of exp(x/2), exp turning the sum
// x/2 + x/2 into a product, and exp(x/2) is not 0, its product with
// exp(−x/2) being exp(0) = 1. A square of a nonzero real is positive.
var ExpPositive = expPositiveThm{family.Add(registry.ProofEntry{
	Name: "ExpPositive",
	Key:  "prop_c6dd0eb242a4c07d",
	Build: family.Theorem("∀x:real. &0 < exp(x)",
		func(arg *Argument, x *Expr[Real]) {
			half := arg.TermAs[Real]("x / &2")
			halves := arg.Have(
				"x is the sum of its two halves",
				"x / &2 + x / &2 = x",
				ByArith())
			square := arg.Have(
				"so exp(x) = exp(x/2 + x/2) is the square of exp(x/2)",
				"exp(x) = exp(x / &2) * exp(x / &2)",
				By(halves, ExpAdd.At(half, half)))
			unit := arg.Have(
				"exp(x/2)·exp(−x/2) = exp(x/2 + (−x/2)) = exp(0) = 1",
				"exp(x / &2) * exp(-(x / &2)) = &1",
				By(ExpAdd.At(half, arg.TermAs[Real]("-(x / &2)")), real_ring.AddRightInv.At(half), ExpZero))
			arg.Show(
				"a product equal to 1 has no factor 0, so exp(x/2) is not 0 and its square exp(x) is positive",
				ByArith(
					square,
					unit,
					real_ring.MulEqZero.At(arg.TermAs[Real]("exp(x / &2)"), arg.TermAs[Real]("exp(-(x / &2))"))))
		}),
})}

// ExpNegMulBound — from 0 on, x·exp(−x) is at most 1: exp(x) times it
// is x, as exp(x)·exp(−x) = exp(0) = 1, and x < 1 + x ≤ exp(x); the
// positive exp(x) cancels.
var ExpNegMulBound = expNegMulBoundThm{family.Add(registry.ProofEntry{
	Name: "ExpNegMulBound",
	Key:  "prop_f5e980b7aaefd3f1",
	Build: family.Theorem(Statement{
		Binders: "∀x:real.",
		Hypotheses: []string{
			"&0 ≤ x",
		},
		Conclusion: "x * exp(-x) ≤ &1",
	},
		func(arg *Argument, x *Expr[Real], nonneg Fact) {
			unit := arg.Have(
				"exp(x)·exp(−x) = exp(x + (−x)) = exp(0) = 1",
				"exp(x) * exp(-x) = &1",
				By(ExpAdd.At(x, arg.TermAs[Real]("-x")), real_ring.AddRightInv.At(x), ExpZero))
			scaled := arg.Have(
				"so exp(x) times x·exp(−x) is x, below 1 + x ≤ exp(x)",
				"exp(x) * (x * exp(-x)) ≤ exp(x) * &1",
				ByArith(Scaled(x, unit), nonneg, ExpLowerBound.At(x)))
			arg.Show(
				"and the positive exp(x) cancels",
				ByArith(ExpPositive.At(x), scaled))
		}),
})}

// ExpDominatesPolynomial — every polynomial grows more slowly than every
// exponential: for each rate ε > 0 some constant C bounds |p(u)| by C·e^(εu)
// from u = 0 on.
//
// By induction over the polynomials, ε left in the goal so that the
// induction carries the bound at every rate at once. The identity is at
// most e^(εu)/ε, since e^(εu) ≥ 1 + εu, and a constant c at most
// |c|·e^(εu), since e^(εu) ≥ 1; the bounds of a sum add; and a product is
// bounded at rate ε by the product of its factors' bounds at rate ε/2,
// e^(εu) being the square of e^(εu/2). The product is why every rate is
// carried along: its factors are bounded at half the rate.
var ExpDominatesPolynomial = expDominatesPolynomialThm{family.Add(registry.ProofEntry{
	Name: "ExpDominatesPolynomial",
	Key:  "prop_83b1b54852306a45",
	Build: family.Theorem(Statement{
		Binders: "∀p:(real → real). ∀ε:real.",
		Hypotheses: []string{
			"polynomial_function(p)",
			"&0 < ε",
		},
		Conclusion: "∃C:real. ∀u:real. &0 ≤ u ⇒ |p(u)| ≤ C * exp(ε * u)",
	}, func(a *Argument, p *Arrow[Real, Real], polynomial Fact) {
		a.Show(
			"by induction over the polynomials, the bound holding at every rate",
			ByInduction(
				real_polynomial.Induction,
				polynomial,
				Case(
					"the identity: u ≤ e^(εu)/ε, as e^(εu) ≥ 1 + εu",
					Derive(func(b *Argument) {
						b.FixAs[Real]("ε")
						positive := b.Assume()
						b.Take(b.TermAs[Real]("&1 / ε"))
						b.FixAs[Real]("u")
						nonneg := b.Assume()
						below := b.Have(
							"εu < e^(εu), so u ≤ e^(εu)/ε",
							"u ≤ exp(ε * u) / ε",
							ByArith(nonneg, positive, ExpLowerBound.At(b.TermAs[Real]("ε * u"))))
						b.Show(
							"and |u| = u",
							ByArith(below, nonneg))
					})),
				Case(
					"a constant c: |c| ≤ |c|·e^(εu), as e^(εu) ≥ 1",
					Derive(func(b *Argument) {
						b.FixAs[Real]("c")
						b.FixAs[Real]("ε")
						positive := b.Assume()
						b.Take(b.TermAs[Real]("|c|"))
						b.FixAs[Real]("u")
						nonneg := b.Assume()
						b.Show(
							"e^(εu) ≥ 1 + εu ≥ 1",
							ByArith(nonneg, positive, ExpLowerBound.At(b.TermAs[Real]("ε * u"))))
					})),
				Case(
					"a sum: the two bounds add",
					Derive(func(b *Argument) {
						b.FixAs[Fun[Real, Real]]("f")
						b.FixAs[Fun[Real, Real]]("g")
						bounds := b.Conjuncts(
							b.Assume(),
							"f is dominated at every rate",
							"g is dominated at every rate")
						ε := b.FixAs[Real]("ε")
						positive := b.Assume()
						_, fBound := b.UnpackAs[Real](GroupPremises(positive, bounds[0].At(ε)), "C₁")
						_, gBound := b.UnpackAs[Real](GroupPremises(positive, bounds[1].At(ε)), "C₂")
						b.Take(b.TermAs[Real]("C₁ + C₂"))
						u := b.FixAs[Real]("u")
						nonneg := b.Assume()
						b.Show(
							"|f(u) + g(u)| ≤ |f(u)| + |g(u)| ≤ (C₁ + C₂)·e^(εu)",
							ByArith(fBound.At(u), gBound.At(u), nonneg))
					})),
				Case(
					"a product: at rate ε it is bounded by its factors' bounds at rate ε/2",
					Derive(func(b *Argument) {
						b.FixAs[Fun[Real, Real]]("f")
						b.FixAs[Fun[Real, Real]]("g")
						bounds := b.Conjuncts(
							b.Assume(),
							"f is dominated at every rate",
							"g is dominated at every rate")
						b.FixAs[Real]("ε")
						positive := b.Assume()
						halfRate := b.TermAs[Real]("ε / &2")
						half := b.Have(
							"ε/2 is a rate too",
							"&0 < ε / &2",
							ByArith(positive))
						_, fBound := b.UnpackAs[Real](GroupPremises(half, bounds[0].At(halfRate)), "C₁")
						_, gBound := b.UnpackAs[Real](GroupPremises(half, bounds[1].At(halfRate)), "C₂")
						b.Take(b.TermAs[Real]("C₁ * C₂"))
						u := b.FixAs[Real]("u")
						nonneg := b.Assume()
						product := b.Have(
							"the two bounds multiply, both sides being nonnegative",
							"|f(u)| * |g(u)| ≤ C₁ * exp(ε / &2 * u) * (C₂ * exp(ε / &2 * u))",
							By(fBound.At(u), gBound.At(u), nonneg, real_sgn_abs.AbsNonneg, real_order_ring.LessEqMul2))
						halfExponent := b.TermAs[Real]("ε / &2 * u")
						square := b.Have(
							"e^(εu) is the square of e^(εu/2)",
							"exp(ε * u) = exp(ε / &2 * u) * exp(ε / &2 * u)",
							ByArith(ExpAdd.At(halfExponent, halfExponent)))
						b.Show(
							"and |f(u)·g(u)| = |f(u)|·|g(u)|",
							ByArith(
								Scaled(b.TermAs[Real]("C₁ * C₂"), square),
								product,
								real_sgn_abs.AbsMul.At(b.TermAs[Real]("f(u)"), b.TermAs[Real]("g(u)"))))
					}))))
	}),
})}

// ExpLessIff — exp is strictly increasing, so the order of two values of
// exp is the order of their arguments. For u < v the functional equation
// splits exp(v) as exp(u)·exp(v − u), and the tangent line at 0 puts the
// second factor above 1, so exp(v) is the positive exp(u) scaled up.
// Conversely, exp(x) < exp(y) excludes x = y, and it excludes y < x,
// which would put exp(y) below exp(x).
var ExpLessIff = expLessIffThm{family.Add(registry.ProofEntry{
	Name: "ExpLessIff",
	Key:  "prop_ddeca1dcf0d91523",
	Build: family.Theorem("∀x y:real. exp(x) < exp(y) ⇔ x < y",
		func(arg *Argument, x, y *Expr[Real]) {
			increasing := arg.Have(
				"exp is strictly increasing",
				"∀u v:real. u < v ⇒ exp(u) < exp(v)",
				Derive(func(d *Argument) {
					u := d.FixAs[Real]()
					d.FixAs[Real]()
					uBelowV := d.Assume()
					split := d.Have(
						"exp(u)·exp(v − u) is exp(u + (v − u)), which is exp(v)",
						"exp(v) = exp(u) * exp(v - u)",
						Simp(Rev(ExpAdd), Fwd(real_ring.SubAddLeft)),
						Refl())
					above := d.Have(
						"v − u is positive, so exp(v − u) ≥ 1 + (v − u) > 1",
						"&1 < exp(v - u)",
						ByArith(uBelowV, ExpLowerBound.At(d.TermAs[Real]("v - u"))))
					d.Show(
						"so exp(v) is the positive exp(u) times a factor above 1",
						split.Rw(), // ↦ exp(u) < exp(u)·exp(v − u)
						ByArith(above, ExpPositive.At(u)))
				}))

			arg.Iff()
			arg.Backward(
				"this is the monotonicity just proved",
				func(b *Argument, xBelowY Fact) {
					b.Show(
						"read at x < y",
						By(increasing.At(x, y), xBelowY))
				})
			arg.Forward(
				"exp(x) < exp(y) leaves only x < y",
				func(b *Argument, valuesOrdered Fact) {
					b.Cases(b.Term("x = y"))
					b.When(
						"x = y is impossible",
						func(c *Argument, same Fact) {
							c.Show(
								"it would make exp(x) < exp(y) read exp(y) < exp(y)",
								same.Rw(), // ↦ y < y, with exp(y) < exp(y) resident
								ByArith(valuesOrdered))
						})
					b.Otherwise(
						"for x ≠ y it remains to exclude y < x",
						func(c *Argument, distinct Fact) {
							c.Show(
								"y < x would put exp(y) below exp(x), so by totality x < y",
								ByArith(distinct, increasing.At(y, x), valuesOrdered))
						})
				})
		}),
})}

// ExpInjective — exp takes each value once: two different arguments are
// ordered one way or the other, and exp orders their values the same
// way, so the values differ.
var ExpInjective = expInjectiveThm{family.Add(registry.ProofEntry{
	Name: "ExpInjective",
	Key:  "prop_3f97c89c26d814b4",
	Build: family.Theorem("∀x y:real. exp(x) = exp(y) ⇔ x = y",
		func(arg *Argument, x, y *Expr[Real]) {
			arg.Iff()
			arg.Forward(
				"equal values: neither argument is below the other",
				func(b *Argument, same Fact) {
					b.Show(
						"neither x < y nor y < x, for exp would order the equal values strictly",
						ByArith(same, ExpLessIff.At(x, y), ExpLessIff.At(y, x)))
				})
			arg.Backward(
				"equal arguments",
				func(b *Argument, equal Fact) {
					b.Show(
						"equal arguments have equal values",
						By(Normalized, equal))
				})
		}),
})}
