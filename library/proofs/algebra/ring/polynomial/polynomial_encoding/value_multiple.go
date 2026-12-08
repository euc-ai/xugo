// value_multiple.go — the value of a constant multiple of a polynomial, and
// over an integral domain its zeros.

package polynomial_encoding

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/integral_domain"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_algebra"
	"github.com/euc-ai/xugo/library/registry"
)

// PolynomialMultipleZeros — over an integral domain, a polynomial and its
// multiple by a nonzero constant c have the same zeros: the value of c·P is c
// times the value of P.
var PolynomialMultipleZeros = polynomialMultipleZerosThm{family.Add(registry.ProofEntry{
	Name: "PolynomialMultipleZeros",
	Key:  "prop_23c31705252efc1c",
	Build: family.Theorem(Statement{
		Binders: "∀R:integral_domain_on(A). ∀S:set(num). ∀P:((num → num) → A). ∀c:A. ∀x:(num → A).",
		Hypotheses: []string{
			"P ∈ polynomial_algebra(R, S)",
			"c ∈ R.carrier",
			"c ≠ R.zero",
			"∀i:num. i ∈ S ⇒ x(i) ∈ R.carrier",
		},
		Conclusion: "polynomial_value(R, λm:(num → num). c * P(m), x) = R.zero ⇔ " +
			"polynomial_value(R, P, x) = R.zero",
	}, func(
		a *Argument,
		R integral_domain.IntegralDomainFact[on.R],
		S *Expr[Set[Nat]],
		P *Arrow[Fun[Nat, Nat], A],
		c *Expr[A],
		x *Arrow[Nat, A],
		polynomial, cIn, nonzero, point Fact,
	) {
		ring := integral_domain.Ring.Read(R)
		r := a.TermAs[RingOps[A]]("R")
		v := a.TermAs[A]("polynomial_value(R, P, x)")
		value := a.Have(
			"the value of c·P is c times the value of P",
			"polynomial_value(R, λm:(num → num). c * P(m), x) = c * polynomial_value(R, P, x)",
			By(
				Normalized,
				ring,
				polynomial,
				cIn,
				point,
				polynomial_algebra.PolynomialAlgebraConstMul.At(r, S, c, P),
				polynomial_algebra.PolynomialAlgebraConstIn.At(r, S, c),
				PolynomialValueConst.At(r, x, c),
				PolynomialValueMul.At(
					r, x, S, a.TermAs[Fun[Fun[Nat, Nat], A]]("polynomial_algebra_const(R, c)"), P)))
		valueIn := a.Have(
			"the value of P lies in R",
			"polynomial_value(R, P, x) ∈ R.carrier",
			By(ring, point, polynomial, PolynomialValueIn.At(r, x, S, P)))
		a.Show(
			"c times the value vanishes exactly when the value does, c being nonzero in a domain",
			By(
				value,
				valueIn,
				cIn,
				nonzero,
				integral_domain.NoZeroDivisors.Read(R).AsFact().At(c, v),
				comm_ring.MulRightZeroOn.Read(ring).AsFact().At(c)))
	}),
})}
