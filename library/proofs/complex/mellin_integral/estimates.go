package mellin_integral

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/real/real_exp_log"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_field"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_polynomial"
	"github.com/euc-ai/xugo/library/proofs/real/real_pow"
	"github.com/euc-ai/xugo/library/proofs/real/real_sgn_abs"
	"github.com/euc-ai/xugo/library/registry"
)

// WeightedSumUpperBound — a finite sum with nonnegative weights m of values x
// that all lie within R of one value x(v) is at most the total weight times
// x(v) + R: each term m(u)·x(u) is at most m(u)·(x(v) + R).
var WeightedSumUpperBound = weightedSumUpperBoundThm{family.Add(registry.ProofEntry{
	Name: "WeightedSumUpperBound",
	Key:  "prop_5ff9e473978d2abe",
	Build: family.Theorem(Statement{
		Binders: "∀P:set(A). ∀m x:(A → real). ∀R:real. ∀v:A.",
		Hypotheses: []string{
			"finite(P)",
			"∀u:A. u ∈ P ⇒ &0 ≤ m(u)",
			"∀u:A. u ∈ P ⇒ |x(u) - x(v)| ≤ R",
		},
		Conclusion: "Σ_{u∈P} m(u) * x(u) ≤ (Σ_{u∈P} m(u)) * (x(v) + R)",
	}, func(
		a *Argument,
		P *Expr[Set[A]],
		m, x *Arrow[A, Real],
		R *Expr[Real],
		v *Expr[A],
		finiteP, nonnegative, spread Fact,
	) {
		below := a.Have(
			"each x(u) is at most x(v) + R",
			"∀u:A. u ∈ P ⇒ x(u) ≤ x(v) + R",
			ByArith(spread, real_sgn_abs.AbsDominates))
		weighted := a.Have(
			"so each weighted term is at most m(u)·(x(v) + R)",
			"∀u:A. u ∈ P ⇒ m(u) * x(u) ≤ m(u) * (x(v) + R)",
			By(nonnegative, below, real_order_ring.LessEqMulLeft))
		a.Show(
			"summing over P, the weighted sum is at most the total weight times x(v) + R",
			By(
				finiteP,
				weighted,
				At(
					real_sum.Monotone.Inst[A](),
					P,
					a.TermAs[Fun[A, Real]]("λu:A. m(u) * x(u)"),
					a.TermAs[Fun[A, Real]]("λu:A. m(u) * (x(v) + R)")),
				At(real_sum.ScalarRight.Inst[A](), a.TermAs[Real]("x(v) + R"), m, P)))
	}),
})}

// PolynomialMinusExponentialBounded — on r ≥ 0 a polynomial minus a positive
// multiple of a growing exponential is bounded above. The polynomial is at most
// C·exp(c r/2) there, and C·e − d·e² is at most d·(C/(2d))² for every e,
// completing the square.
var PolynomialMinusExponentialBounded = polynomialMinusExponentialBoundedThm{family.Add(registry.ProofEntry{
	Name: "PolynomialMinusExponentialBounded",
	Key:  "prop_9a93fe216cc381c6",
	Build: family.Theorem(Statement{
		Binders:    "∀d c:real. ∀p:(real → real).",
		Hypotheses: []string{"&0 < d", "&0 < c", "polynomial_function(p)"},
		Conclusion: "∃M:real. ∀r:real. &0 ≤ r ⇒ p(r) - d * exp(c * r) ≤ M",
	}, func(
		a *Argument,
		d, c *Expr[Real],
		p *Arrow[Real, Real],
		dPositive, cPositive, polynomial Fact,
	) {
		halfPositive := a.Have(
			"c/2 is positive",
			"&0 < c / &2",
			By(cPositive, real_order_field.DivPos))
		C, dominated := a.ObtainAs[Real](
			"the polynomial is at most C·exp(c r/2) on r ≥ 0",
			"∃C:real. ∀r:real. &0 ≤ r ⇒ |p(r)| ≤ C * exp(c / &2 * r)",
			By(polynomial, halfPositive, At(real_exp_log.ExpDominatesPolynomial, p, a.TermAs[Real]("c / &2"))),
			Named("C"))
		a.Take(a.TermAs[Real]("d * (C / (&2 * d)) ^ 2"))
		a.FixAs[Real]("r")
		rNonnegative := a.Assume()
		twiceDPositive := a.Have(
			"2d is positive",
			"&0 < &2 * d",
			By(dPositive, real_order_ring.MulPos))
		cancel := a.Have(
			"C/(2d)·(2d) = C",
			"C / (&2 * d) * (&2 * d) = C",
			By(
				twiceDPositive,
				At(real_order_field.EqDivMulLeft, a.TermAs[Real]("C / (&2 * d)"), C, a.TermAs[Real]("&2 * d"))))
		doubled := a.Have(
			"2·(c/2·r) = c·r",
			"&2 * (c / &2 * r) = c * r",
			ByArith(At(real_order_field.EqDivMulLeft, a.TermAs[Real]("c / &2"), c, a.TermAs[Real]("&2"))))
		square := a.Have(
			"so exp(c r/2)² = exp(c r)",
			"exp(c / &2 * r) ^ 2 = exp(c * r)",
			By(doubled, At(real_exp_log.ExpNatMul, a.TermAs[Nat]("2"), a.TermAs[Real]("c / &2 * r"))))
		completedSquare := a.Have(
			"d·(exp(c r/2) − C/(2d))² is nonnegative",
			"&0 ≤ d * (exp(c / &2 * r) - C / (&2 * d)) ^ 2",
			ByArith(dPositive, real_pow.PowTwoNonneg, real_order_ring.LessEqMulLeft))
		quadratic := a.Have(
			"expanding the square, C·exp(c r/2) − d·exp(c r) is at most d·(C/(2d))²",
			"C * exp(c / &2 * r) - d * exp(c * r) ≤ d * (C / (&2 * d)) ^ 2",
			Derive(func(b *Argument) {
				middle := b.Have(
					"the middle term of the square is C·exp(c r/2)",
					"C / (&2 * d) * (&2 * d) * exp(c / &2 * r) = C * exp(c / &2 * r)",
					By(Normalized, cancel))
				leading := b.Have(
					"its leading term is d·exp(c r)",
					"d * exp(c / &2 * r) ^ 2 = d * exp(c * r)",
					By(square))
				expanded := b.Have(
					"the square expanded is nonnegative",
					"&0 ≤ d * exp(c / &2 * r) ^ 2 - C / (&2 * d) * (&2 * d) * exp(c / &2 * r) + d * (C / (&2 * d)) ^ 2",
					ByArith(completedSquare))
				b.Show(
					"rearranging gives the bound",
					ByArith(Normalized, middle, leading, expanded))
			}))
		a.Show(
			"so p(r) − d·exp(c r) is at most d·(C/(2d))²",
			ByArith(dominated, rNonnegative, quadratic, real_sgn_abs.AbsDominates))
	}),
})}

// DoubleExponentialDecayBound — exp(−d·exp(c r)) decays on r ≥ 0 faster than
// any Gaussian, even after a factor exp(A r)·(1 + r): the exponent
// (A + 1)·r + L·r² − d·exp(c r) is bounded above by some b, and 1 + r ≤ exp(r),
// so M = exp(b) serves.
var DoubleExponentialDecayBound = doubleExponentialDecayBoundThm{family.Add(registry.ProofEntry{
	Name: "DoubleExponentialDecayBound",
	Key:  "prop_62cfaec0f1599863",
	Build: family.Theorem(Statement{
		Binders:    "∀d c A L:real.",
		Hypotheses: []string{"&0 < d", "&0 < c"},
		Conclusion: "∃M:real. " +
			"    &0 < M ∧ " +
			"    (∀r:real. &0 ≤ r ⇒ exp(-d * exp(c * r)) * exp(A * r) * (&1 + r) ≤ M * exp(-(L * r ^ 2)))",
	}, func(a *Argument, d, c, A, L *Expr[Real], dPositive, cPositive Fact) {
		square := a.Have(
			"r ↦ r² is a polynomial",
			"polynomial_function(λr:real. r ^ 2)",
			By(real_polynomial.Id, real_polynomial.Pow))
		linear := a.Have(
			"r ↦ (A + 1)·r is a polynomial",
			"polynomial_function(λr:real. (A + &1) * r)",
			By(real_polynomial.Const, real_polynomial.Id, real_polynomial.Mul))
		quadratic := a.Have(
			"r ↦ L·r² is a polynomial",
			"polynomial_function(λr:real. L * r ^ 2)",
			By(square, real_polynomial.Const, real_polynomial.Mul))
		exponentPolynomial := a.Have(
			"so r ↦ (A + 1)·r + L·r² is a polynomial",
			"polynomial_function(λr:real. (A + &1) * r + L * r ^ 2)",
			By(linear, quadratic, real_polynomial.Add))
		b, bounded := a.ObtainAs[Real](
			"the exponent (A + 1)·r + L·r² − d·exp(c r) is at most some b on r ≥ 0",
			"∃b:real. ∀r:real. &0 ≤ r ⇒ (A + &1) * r + L * r ^ 2 - d * exp(c * r) ≤ b",
			By(
				dPositive,
				cPositive,
				exponentPolynomial,
				At(
					PolynomialMinusExponentialBounded,
					d,
					c,
					a.TermAs[Fun[Real, Real]]("λr:real. (A + &1) * r + L * r ^ 2"))),
			Named("b"))
		positive := a.Have(
			"exp(b) is positive",
			"&0 < exp(b)",
			By(real_exp_log.ExpPositive))
		decay := a.Have(
			"and exp(b)·exp(−L r²) bounds the decaying factor",
			"∀r:real. &0 ≤ r ⇒ exp(-d * exp(c * r)) * exp(A * r) * (&1 + r) ≤ exp(b) * exp(-(L * r ^ 2))",
			Derive(func(e *Argument) {
				r := e.FixAs[Real]("r")
				rNonnegative := e.Assume()
				factorNonnegative := e.Have(
					"exp(−d·exp(c r))·exp(A r) is nonnegative",
					"&0 ≤ exp(-(d * exp(c * r))) * exp(A * r)",
					ByArith(
						At(real_exp_log.ExpPositive, e.TermAs[Real]("-(d * exp(c * r))")),
						At(real_exp_log.ExpPositive, e.TermAs[Real]("A * r")),
						real_order_ring.MulPos))
				tangent := e.Have(
					"1 + r ≤ exp(r) multiplied through",
					"exp(-(d * exp(c * r))) * exp(A * r) * (&1 + r) ≤ exp(-(d * exp(c * r))) * exp(A * r) * exp(r)",
					By(factorNonnegative, At(real_exp_log.ExpTangent, r), real_order_ring.LessEqMulLeft))
				combined := e.Have(
					"the three exponentials combine into one",
					"exp(-(d * exp(c * r))) * exp(A * r) * exp(r) = exp(-(d * exp(c * r)) + A * r + r)",
					By(
						At(real_exp_log.ExpAdd, e.TermAs[Real]("-(d * exp(c * r))"), e.TermAs[Real]("A * r")),
						At(real_exp_log.ExpAdd, e.TermAs[Real]("-(d * exp(c * r)) + A * r"), r)))
				exponent := e.Have(
					"whose exponent is at most b − L r²",
					"-(d * exp(c * r)) + A * r + r ≤ b + -(L * r ^ 2)",
					ByArith(bounded, rNonnegative))
				monotone := e.Have(
					"so that exponential is at most exp(b − L r²)",
					"exp(-(d * exp(c * r)) + A * r + r) ≤ exp(b + -(L * r ^ 2))",
					ByArith(
						exponent,
						At(
							real_exp_log.ExpLessIff,
							e.TermAs[Real]("b + -(L * r ^ 2)"),
							e.TermAs[Real]("-(d * exp(c * r)) + A * r + r"))))
				e.Show(
					"which is exp(b)·exp(−L r²)",
					ByArith(
						Normalized,
						tangent,
						combined,
						monotone,
						At(real_exp_log.ExpAdd, b, e.TermAs[Real]("-(L * r ^ 2)"))))
			}))
		a.Take(a.TermAs[Real]("exp(b)"))
		a.Show(
			"so M = exp(b) will do",
			By(positive, decay))
	}),
})}

// ExponentialDecayCauchyBound — for a > 0, exp(−a·|t|) is at most
// (1 + 4/a²)/(1 + t²): exp(a·|t|) ≥ (1 + a·|t|/2)² ≥ 1 + a²·t²/4, and
// (1 + 4/a²)·(1 + a²·t²/4) ≥ 1 + t².
var ExponentialDecayCauchyBound = exponentialDecayCauchyBoundThm{family.Add(registry.ProofEntry{
	Name: "ExponentialDecayCauchyBound",
	Key:  "prop_c1f1c3893878fec9",
	Build: family.Theorem(Statement{
		Binders:    "∀a t:real.",
		Hypotheses: []string{"&0 < a"},
		Conclusion: "exp(-(a * |t|)) ≤ (&1 + &4 / a ^ 2) / (&1 + t ^ 2)",
	}, func(arg *Argument, a, t *Expr[Real], aPositive Fact) {
		half := arg.TermAs[Real]("a * |t| / &2")
		growth := arg.TermAs[Real]("a * |t|")
		decay := arg.TermAs[Real]("-(a * |t|)")
		absNonnegative := arg.Have(
			"|t| is nonnegative",
			"&0 ≤ |t|",
			By(real_sgn_abs.AbsNonneg.At(t)))
		absSquare := arg.Have(
			"|t|² is t²",
			"|t| ^ 2 = t ^ 2",
			ByArith(
				real_sgn_abs.AbsMul.At(t, t),
				real_order_ring.SquareNonneg.At(t),
				real_sgn_abs.AbsFixedIffNonneg))
		halfNonnegative := arg.Have(
			"a·|t|/2 is nonnegative",
			"&0 ≤ a * |t| / &2",
			ByArith(absNonnegative, aPositive))
		tangent := arg.Have(
			"exp lies above its tangent at 0: 1 + a·|t|/2 ≤ exp(a·|t|/2)",
			"&1 + a * |t| / &2 ≤ exp(a * |t| / &2)",
			By(real_exp_log.ExpTangent.At(half)))
		squared := arg.Have(
			"both sides are nonnegative, so their squares compare the same way",
			"(&1 + a * |t| / &2) ^ 2 ≤ exp(a * |t| / &2) ^ 2",
			ByArith(halfNonnegative, tangent))
		halves := arg.Have(
			"exp(a·|t|/2)² is exp(a·|t|)",
			"exp(a * |t| / &2) ^ 2 = exp(a * |t|)",
			ByArith(real_exp_log.ExpAdd.At(half, half)))
		quadratic := arg.Have(
			"expanding the square, 1 + a²·t²/4 ≤ exp(a·|t|)",
			"&1 + a ^ 2 / &4 * t ^ 2 ≤ exp(a * |t|)",
			ByArith(absSquare, halves, halfNonnegative, squared))
		positive := arg.Have(
			"1 + 4/a² and 1 + t² are positive",
			"&0 < &1 + &4 / a ^ 2 ∧ &0 < &1 + t ^ 2",
			ByArith(aPositive))
		cauchy := arg.Have(
			"1 + t² is at most (1 + 4/a²)·(1 + a²·t²/4)",
			"&1 + t ^ 2 ≤ (&1 + &4 / a ^ 2) * (&1 + a ^ 2 / &4 * t ^ 2)",
			ByArith(aPositive))
		dominated := arg.Have(
			"so 1 + t² is at most (1 + 4/a²)·exp(a·|t|)",
			"&1 + t ^ 2 ≤ (&1 + &4 / a ^ 2) * exp(a * |t|)",
			ByArith(quadratic, cauchy, positive))
		reciprocal := arg.Have(
			"exp(−a·|t|) is positive and inverts exp(a·|t|)",
			"&0 < exp(-(a * |t|)) ∧ exp(a * |t|) * exp(-(a * |t|)) = &1",
			ByArith(
				real_exp_log.ExpPositive.At(decay),
				real_exp_log.ExpAdd.At(growth, decay),
				real_exp_log.ExpZero))
		scaled := arg.Have(
			"multiplying by exp(−a·|t|)",
			"(&1 + t ^ 2) * exp(-(a * |t|)) ≤ (&1 + &4 / a ^ 2) * exp(a * |t|) * exp(-(a * |t|))",
			ByArith(
				Normalized,
				dominated,
				cauchy,
				reciprocal,
				real_order_ring.LessEqMulRight.At(
					arg.TermAs[Real]("&1 + t ^ 2"),
					arg.TermAs[Real]("(&1 + &4 / a ^ 2) * exp(a * |t|)"),
					decay)))
		regrouped := arg.Have(
			"regrouping the right side",
			"(&1 + &4 / a ^ 2) * exp(a * |t|) * exp(-(a * |t|)) = "+
				"(&1 + &4 / a ^ 2) * (exp(a * |t|) * exp(-(a * |t|)))",
			ByArith())
		cancelled := arg.Have(
			"where exp(a·|t|)·exp(−a·|t|) = 1",
			"(&1 + &4 / a ^ 2) * (exp(a * |t|) * exp(-(a * |t|))) = &1 + &4 / a ^ 2",
			ByArith(reciprocal))
		weighted := arg.Have(
			"so (1 + t²)·exp(−a·|t|) is at most 1 + 4/a²",
			"(&1 + t ^ 2) * exp(-(a * |t|)) ≤ &1 + &4 / a ^ 2",
			ByArith(cancelled, regrouped, scaled, reciprocal))
		arg.Show(
			"dividing by the positive 1 + t²",
			ByArith(weighted, positive))
	}),
})}
