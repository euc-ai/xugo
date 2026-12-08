// mason_stothers.go — the Wronskian of two polynomials and the
// Mason–Stothers theorem over an integral domain, in the divisor form Snyder's
// argument proves, with the generalized Fermat equation for polynomials,
// Fermat's equation and Davenport's bound as its corollaries.

package mason_stothers

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/integral_domain"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_division"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/peano"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
)

// ---------------------------------------------------------------------------
// The Wronskian
// ---------------------------------------------------------------------------

// WronskianOver — the Wronskian of polynomials over c is over c.
var WronskianOver = wronskianOverThm{family.Add(registry.ProofEntry{
	Name: "WronskianOver",
	Key:  "prop_a5171b9a6ca00b99",
	Build: comm_ring.CommRingOn.Law(Statement{
		Binders: "∀p q:(num → A).",
		Hypotheses: []string{
			"polynomial_over(R.carrier, p)",
			"polynomial_over(R.carrier, q)",
		},
		Conclusion: "polynomial_over(R.carrier, polynomial_wronskian(p, q))",
	},
		func(a *Argument, ring comm_ring.CommRingFact[on.R], p, q *Arrow[Nat, A], hypotheses Fact) {
			dp := a.TermAs[Fun[Nat, A]]("polynomial_derivative(p)")
			dq := a.TermAs[Fun[Nat, A]]("polynomial_derivative(q)")
			left := a.TermAs[Fun[Nat, A]]("polynomial_mul(p, polynomial_derivative(q))")
			right := a.TermAs[Fun[Nat, A]]("polynomial_mul(polynomial_derivative(p), q)")
			polynomials := polynomial.PolynomialRingOn.Read(ring)
			a.Show(
				"the Wronskian subtracts two products in the polynomial ring",
				Simp(Fwd(PolynomialWronskianDef)),
				By(
					hypotheses,
					polynomial.DerivativeOverCarrier.Read(ring).At(p),
					polynomial.DerivativeOverCarrier.Read(ring).At(q),
					polynomial.PolynomialMulOver.Read(ring).At(p, dq),
					polynomial.PolynomialMulOver.Read(ring).At(dp, q),
					comm_ring.SubIn.Read(polynomials).AsFact().At(left, right)))
		}),
})}

// WronskianSum — adding one argument to the other leaves the Wronskian
// unchanged.
var WronskianSum = wronskianSumThm{family.Add(registry.ProofEntry{
	Name: "WronskianSum",
	Key:  "prop_ef4cb50f5603573c",
	Build: comm_ring.CommRingOn.Law(Statement{
		Binders: "∀p q:(num → A).",
		Hypotheses: []string{
			"polynomial_over(R.carrier, p)",
			"polynomial_over(R.carrier, q)",
		},
		Conclusion: "polynomial_wronskian(p, p + q) = polynomial_wronskian(p, q) ∧ " +
			"polynomial_wronskian(p + q, q) = polynomial_wronskian(p, q)",
	},
		func(a *Argument, ring comm_ring.CommRingFact[on.R], p, q *Arrow[Nat, A], hypotheses Fact) {
			zero, carrier := a.TermAs[A]("R.zero"), a.TermAs[Set[A]]("R.carrier")
			sumDerivative := a.Have(
				"the derivative of the sum is the sum of the derivatives",
				"polynomial_derivative(p + q) = polynomial_derivative(p) + polynomial_derivative(q)",
				By(
					hypotheses,
					polynomial.PolynomialOverDef.At(zero, carrier, p),
					polynomial.PolynomialOverDef.At(zero, carrier, q),
					polynomial.DerivativeAdd.Read(ring).At(p, q)))
			a.Show(
				"in each difference the two products from the added polynomial cancel",
				Simp(Fwd(PolynomialWronskianDef)),
				sumDerivative.Rw(),
				ByArith(
					polynomial.PolynomialRingOn.Read(ring),
					hypotheses,
					polynomial.DerivativeOverCarrier.Read(ring).At(p),
					polynomial.DerivativeOverCarrier.Read(ring).At(q)))
		}),
})}

// WronskianDivisor — a common divisor of p and its derivative divides
// the Wronskian of p with any q, in either order.
var WronskianDivisor = wronskianDivisorThm{family.Add(registry.ProofEntry{
	Name: "WronskianDivisor",
	Key:  "prop_439ad18a2ee28b7",
	Build: comm_ring.CommRingOn.Law(Statement{
		Binders: "∀d p q:(num → A).",
		Hypotheses: []string{
			"polynomial_over(R.carrier, d)",
			"polynomial_over(R.carrier, q)",
			"polynomial_divides(R, d, p)",
			"polynomial_divides(R, d, polynomial_derivative(p))",
		},
		Conclusion: "polynomial_divides(R, d, polynomial_wronskian(p, q)) ∧ " +
			"polynomial_divides(R, d, polynomial_wronskian(q, p))",
	},
		func(a *Argument, ring comm_ring.CommRingFact[on.R], d, p, q *Arrow[Nat, A], hypotheses Fact) {
			given := a.Conjuncts(
				hypotheses,
				"d is over the carrier",
				"q is over the carrier",
				"d divides p",
				"d divides the derivative of p")
			_, factor := a.UnpackAs[Fun[Nat, A]](
				a.Unfolded(given[2], polynomial_division.PolynomialDividesDef), "r")
			_, derivativeFactor := a.UnpackAs[Fun[Nat, A]](
				a.Unfolded(given[3], polynomial_division.PolynomialDividesDef), "s")
			polynomials := polynomial.PolynomialRingOn.Read(ring)
			derivativeOver := polynomial.DerivativeOverCarrier.Read(ring).At(q)
			pParts := a.Conjuncts(
				factor,
				"r is over the carrier",
				"p is d times r")
			derivativeParts := a.Conjuncts(
				derivativeFactor,
				"s is over the carrier",
				"the derivative of p is d times s")
			a.Show(
				"d divides the Wronskian in either order",
				SplitConj(
					Case(
						"the quotient of W(p, q) is r q′ minus s q",
						Simp(Fwd(polynomial_division.PolynomialDividesDef), Fwd(PolynomialWronskianDef)),
						Witness(
							a.TermAs[Fun[Nat, A]]("polynomial_mul(r, polynomial_derivative(q)) - polynomial_mul(s, q)")),
						SplitConj(
							Case(
								"the quotient lies in the polynomial ring",
								By(
									hypotheses,
									factor,
									derivativeFactor,
									derivativeOver,
									comm_ring.MulIn.Read(polynomials),
									comm_ring.SubIn.Read(polynomials))),
							Case(
								"substitute for p and its derivative and factor out d",
								derivativeParts[1].Rw(),
								pParts[1].Rw(),
								ByArith(polynomials, hypotheses, factor, derivativeFactor, derivativeOver)))),
					Case(
						"the quotient of W(q, p) is q s minus q′ r",
						Simp(Fwd(polynomial_division.PolynomialDividesDef), Fwd(PolynomialWronskianDef)),
						Witness(
							a.TermAs[Fun[Nat, A]]("polynomial_mul(q, s) - polynomial_mul(polynomial_derivative(q), r)")),
						SplitConj(
							Case(
								"the quotient lies in the polynomial ring",
								By(
									hypotheses,
									factor,
									derivativeFactor,
									derivativeOver,
									comm_ring.MulIn.Read(polynomials),
									comm_ring.SubIn.Read(polynomials))),
							Case(
								"substitute for p and its derivative and factor out d",
								derivativeParts[1].Rw(),
								pParts[1].Rw(),
								ByArith(polynomials, hypotheses, factor, derivativeFactor, derivativeOver))))))
		}),
})}

// WronskianVec — the Wronskian vanishes from deg p + deg q on.
var WronskianVec = wronskianVecThm{family.Add(registry.ProofEntry{
	Name: "WronskianVec",
	Key:  "prop_d1b44d5930de361",
	Build: family.Sections(comm_ring.CommRingOn.Statement(Statement{
		Binders: "∀p q:(num → A).",
		Hypotheses: []string{
			"polynomial_over(R.carrier, p)",
			"polynomial_over(R.carrier, q)",
		},
		Conclusion: "vec⟨polynomial_degree(p) + polynomial_degree(q)⟩(polynomial_wronskian(p, q))",
	}),
		func(ctx *Script, headline string) *GoalStackNode {
			productBound := ctx.Lemma(Statement{
				Binders: "∀R:comm_ring_on(A). ∀p q:(num → A).",
				Hypotheses: []string{
					"polynomial_over(R.carrier, p)",
					"polynomial_over(R.carrier, q)",
				},
				Conclusion: "vec⟨polynomial_degree(p) + polynomial_degree(q)⟩( " +
					"    polynomial_mul(p, polynomial_derivative(q)))",
			},
				func(a *Argument, ring comm_ring.CommRingFact[on.R], p, q *Arrow[Nat, A], pOver, qOver Fact) {
					pDegree := a.TermAs[Nat]("polynomial_degree(p)")
					qDegree := a.TermAs[Nat]("polynomial_degree(q)")
					zero, carrier := a.TermAs[A]("R.zero"), a.TermAs[Set[A]]("R.carrier")
					dq := a.TermAs[Fun[Nat, A]]("polynomial_derivative(q)")
					derivativeBound := polynomial.DerivativeVec.Read(ring).At(q)
					a.Cases(a.Term("polynomial_degree(q) = 0"))
					a.When(
						"q of degree zero has zero derivative",
						func(b *Argument, degreeZero Fact) {
							b.Show(
								"the zero product vanishes from the degree sum",
								By(
									pOver,
									qOver,
									degreeZero,
									derivativeBound,
									vec_space.VecDimZero.At(zero, dq),
									comm_ring.MulRightZeroOn.Read(polynomial.PolynomialRingOn.Read(ring)).AsFact().At(p),
									vec_space.VecZero.At(zero, b.TermAs[Nat]("polynomial_degree(p) + polynomial_degree(q)"))))
						})
					a.Otherwise(
						"q of positive degree has a derivative vanishing one place earlier",
						func(b *Argument, degreePositive Fact) {
							k, successor := b.ObtainAs[Nat](
								"the degree of q is a successor",
								"∃k:num. polynomial_degree(q) = suc(k)",
								By(degreePositive, peano.Cases.At(qDegree)))
							b.Show(
								"so the product vanishes from deg p + k + 1, the degree sum, on",
								By(
									pOver,
									qOver,
									successor,
									derivativeBound,
									polynomial.DerivativeOverCarrier.Read(ring).At(q),
									polynomial.DegreeVec.At(zero, carrier, p),
									polynomial.PolynomialMulVec.Read(ring).At(pDegree, k, p, dq),
									nat_arith.AddSuc.At(pDegree, k)))
						})
				})
			return ctx.Theorem(headline,
				func(a *Argument, ring comm_ring.CommRingFact[on.R], p, q *Arrow[Nat, A], pOver, qOver Fact) {
					pDegree, qDegree := a.TermAs[Nat]("polynomial_degree(p)"), a.TermAs[Nat]("polynomial_degree(q)")
					bound := Read(productBound, ring)
					multiplication := comm_ring.MulMonoidOn.Read(polynomial.PolynomialRingOn.Read(ring))
					dp := a.TermAs[Fun[Nat, A]]("polynomial_derivative(p)")
					rightBound := a.Have(
						"interchanging p and q gives the same bound for p′ · q",
						"vec⟨polynomial_degree(p) + polynomial_degree(q)⟩(polynomial_mul(polynomial_derivative(p), q))",
						By(
							pOver,
							qOver,
							bound.At(q, p),
							polynomial.DerivativeOverCarrier.Read(ring).At(p),
							comm_monoid.CommOn.Read(multiplication).AsFact().At(dp, q),
							nat_arith.AddSym.At(pDegree, qDegree)))
					a.Show(
						"the Wronskian is a difference of two products vanishing from the same place on",
						Unfold(PolynomialWronskianDef),
						By(
							pOver,
							qOver,
							bound.At(p, q),
							rightBound,
							vec_space.VecSubOn.Read(ring).AsFact().At(
								a.TermAs[Nat]("polynomial_degree(p) + polynomial_degree(q)"),
								a.TermAs[Fun[Nat, A]]("polynomial_mul(p, polynomial_derivative(q))"),
								a.TermAs[Fun[Nat, A]]("polynomial_mul(polynomial_derivative(p), q)"))))
				})
		}),
})}

// WronskianNonzero — over an integral domain, two coprime polynomials
// with at least one nonzero derivative have a nonzero Wronskian. If it
// vanished, each polynomial would divide its own derivative, which forces
// both derivatives to vanish.
var WronskianNonzero = wronskianNonzeroThm{family.Add(registry.ProofEntry{
	Name: "WronskianNonzero",
	Reading: "The domain is load-bearing: over ℤ/4, 1 + 2t is a unit, so " +
		"coprime to itself, with derivative 2, yet its Wronskian with itself " +
		"is zero. So is coprimality: the Wronskian of t with t is zero.",
	Key: "prop_3666e0a59d353771",
	Build: integral_domain.IntegralDomainOn.Law(Statement{
		Binders: "∀p q:(num → A).",
		Hypotheses: []string{
			"polynomial_over(R.carrier, p)",
			"polynomial_over(R.carrier, q)",
			"polynomial_coprime(R, p, q)",
			"¬(polynomial_derivative(p) = vec_zero ∧ polynomial_derivative(q) = vec_zero)",
		},
		Conclusion: "¬(polynomial_wronskian(p, q) = vec_zero)",
	}, func(
		a *Argument,
		domain integral_domain.IntegralDomainFact[on.R],
		p, q *Arrow[Nat, A],
		pOver, qOver, coprime, derivativeNonzero Fact,
	) {
		ring := integral_domain.Ring.Read(domain)
		derivativeOver := polynomial.DerivativeOverCarrier.Read(ring)
		vanishing := a.Have(
			"equal cross-products make u divide its own derivative, which therefore vanishes",
			Statement{
				Binders: "∀u v:(num → A).",
				Hypotheses: []string{
					"polynomial_over(R.carrier, u)",
					"polynomial_over(R.carrier, v)",
					"polynomial_coprime(R, u, v)",
					"polynomial_mul(u, polynomial_derivative(v)) = polynomial_mul(v, polynomial_derivative(u))",
				},
				Conclusion: "polynomial_derivative(u) = vec_zero",
			},
			Derive(func(b *Argument) {
				u, v := b.FixAs[Fun[Nat, A]]("u"), b.FixAs[Fun[Nat, A]]("v")
				premises := b.Conjuncts(
					b.Assume(),
					"u is over the carrier",
					"v is over the carrier",
					"u and v are coprime",
					"the cross-products are equal")
				uOver, vOver, coprimeUV, crossProducts := premises[0], premises[1], premises[2], premises[3]
				uDerivative := b.TermAs[Fun[Nat, A]]("polynomial_derivative(u)")
				productDivides := b.Have(
					"u divides the product of v with the derivative of u, with quotient the derivative of v",
					"polynomial_divides(R, u, polynomial_mul(v, polynomial_derivative(u)))",
					Simp(Fwd(polynomial_division.PolynomialDividesDef)),
					Witness(b.TermAs[Fun[Nat, A]]("polynomial_derivative(v)")),
					By(vOver, crossProducts, derivativeOver.At(v)))
				b.Show(
					"u and v being coprime, u divides its own derivative",
					By(
						uOver,
						vOver,
						coprimeUV,
						productDivides,
						derivativeOver.At(u),
						polynomial_division.CoprimeDividesProduct.Read(ring).At(u, v, uDerivative),
						polynomial_division.DividesDerivativeZero.Read(domain).At(u)))
			}))
		wronskianZero := a.SupposeNot()
		productsEqual := a.Have(
			"a zero Wronskian equates the two cross-products",
			"polynomial_mul(p, polynomial_derivative(q)) = polynomial_mul(q, polynomial_derivative(p))",
			Derive(func(b *Argument) {
				b.Show(
					"cancel the difference and commute the factors of the second product",
					ByArith(
						polynomial.PolynomialRingOn.Read(ring),
						b.Unfolded(wronskianZero, PolynomialWronskianDef),
						pOver,
						qOver,
						derivativeOver.At(p),
						derivativeOver.At(q)))
			}))
		a.Show(
			"applying the argument in each order makes both derivatives zero",
			By(
				pOver,
				qOver,
				coprime,
				productsEqual,
				derivativeNonzero,
				vanishing.At(p, q),
				vanishing.At(q, p),
				polynomial_division.CoprimeSymm.Read(ring).At(p, q)))
	}),
})}

// ---------------------------------------------------------------------------
// The Mason–Stothers theorem
// ---------------------------------------------------------------------------

// WronskianDivisorProduct — the three common divisors of p, q, and
// p + q with their derivatives divide the same Wronskian. Coprimality
// of p and q makes the divisors pairwise coprime, so their product
// divides the Wronskian as well.
var WronskianDivisorProduct = wronskianDivisorProductThm{family.Add(registry.ProofEntry{
	Name: "WronskianDivisorProduct",
	Key:  "prop_1e461f9ba653951e",
	Build: comm_ring.CommRingOn.Law(Statement{
		Binders: "∀p q d e f:(num → A).",
		Hypotheses: []string{
			"polynomial_over(R.carrier, p)",
			"polynomial_over(R.carrier, q)",
			"polynomial_over(R.carrier, d)",
			"polynomial_over(R.carrier, e)",
			"polynomial_over(R.carrier, f)",
			"polynomial_coprime(R, p, q)",
			"polynomial_divides(R, d, p)",
			"polynomial_divides(R, d, polynomial_derivative(p))",
			"polynomial_divides(R, e, q)",
			"polynomial_divides(R, e, polynomial_derivative(q))",
			"polynomial_divides(R, f, p + q)",
			"polynomial_divides(R, f, polynomial_derivative(p + q))",
		},
		Conclusion: "polynomial_divides(R, " +
			"    polynomial_mul(polynomial_mul(d, e), f), " +
			"    polynomial_wronskian(p, q))",
	}, func(
		a *Argument,
		ring comm_ring.CommRingFact[on.R],
		p, q, d, e, f *Arrow[Nat, A],
		pOver, qOver, dOver, eOver, fOver, coprime Fact,
		dDividesP, dDividesPPrime, eDividesQ, eDividesQPrime, fDividesSum, fDividesSumPrime Fact,
	) {
		polynomialRing := polynomial.PolynomialRingOn.Read(ring)
		sum := a.TermAs[Fun[Nat, A]]("p + q")
		wronskian := a.TermAs[Fun[Nat, A]]("polynomial_wronskian(p, q)")
		pairProduct := a.TermAs[Fun[Nat, A]]("polynomial_mul(d, e)")
		wronskianDivisor := WronskianDivisor.Read(ring)
		divisors := a.Have(
			"the common divisors each divide W(p, q), with W(p + q, q) equal to W(p, q)",
			"polynomial_divides(R, d, polynomial_wronskian(p, q)) ∧ "+
				"polynomial_divides(R, e, polynomial_wronskian(p, q)) ∧ "+
				"polynomial_divides(R, f, polynomial_wronskian(p, q))",
			By(
				dOver,
				eOver,
				fOver,
				pOver,
				qOver,
				dDividesP,
				dDividesPPrime,
				eDividesQ,
				eDividesQPrime,
				fDividesSum,
				fDividesSumPrime,
				WronskianSum.Read(ring).At(p, q),
				wronskianDivisor.At(d, p, q),
				wronskianDivisor.At(e, q, p),
				wronskianDivisor.At(f, sum, q)))
		coprimeSum := polynomial_division.CoprimeSum.Read(ring)
		sumsCoprime := a.Have(
			"p and q are each coprime to p + q",
			"polynomial_coprime(R, p, p + q) ∧ polynomial_coprime(R, q, p + q)",
			By(
				Normalized,
				pOver,
				qOver,
				coprime,
				comm_monoid.CommOn.Read(comm_ring.AddMonoidOn.Read(polynomialRing)).AsFact().At(q, p),
				polynomial_division.CoprimeSymm.Read(ring).At(p, q),
				coprimeSum.At(p, q),
				coprimeSum.At(q, p)))
		coprimeDivisor := polynomial_division.CoprimeDivisor.Read(ring)
		pairwiseCoprime := a.Have(
			"each pair of divisors inherits coprimality from its two dividends",
			"polynomial_coprime(R, d, e) ∧ polynomial_coprime(R, d, f) ∧ polynomial_coprime(R, e, f)",
			By(
				dOver,
				eOver,
				fOver,
				coprime,
				sumsCoprime,
				dDividesP,
				eDividesQ,
				fDividesSum,
				coprimeDivisor.At(p, q, d, e),
				coprimeDivisor.At(p, sum, d, f),
				coprimeDivisor.At(q, sum, e, f)))
		wronskianOver := a.Have(
			"the Wronskian is over the coefficient ring",
			"polynomial_over(R.carrier, polynomial_wronskian(p, q))",
			By(pOver, qOver, WronskianOver.Read(ring).At(p, q)))
		productDivides := polynomial_division.CoprimeProductDivides.Read(ring)
		firstProduct := a.Have(
			"the product of d and e divides the Wronskian and is coprime to f",
			"polynomial_divides(R, polynomial_mul(d, e), polynomial_wronskian(p, q)) ∧ "+
				"polynomial_coprime(R, polynomial_mul(d, e), f)",
			By(
				dOver,
				eOver,
				fOver,
				wronskianOver,
				divisors,
				pairwiseCoprime,
				productDivides.At(d, e, wronskian),
				polynomial_division.CoprimeMul.Read(ring).At(d, e, f)))
		a.Show(
			"multiply the two coprime divisors d e and f",
			By(
				dOver,
				eOver,
				fOver,
				wronskianOver,
				divisors,
				firstProduct,
				polynomial.PolynomialMulOver.Read(ring).At(d, e),
				productDivides.At(pairProduct, f, wronskian)))
	}),
})}

// MasonStothers — over an integral domain, let p and q be coprime with
// at least one nonzero derivative. If d divides p and p′, e divides q and
// q′, and f divides p+q and (p+q)′, then their degrees sum below the sum
// of the degrees of any two of p, q and p+q. Snyder's argument bounds
// the degree of the nonzero Wronskian from below by divisibility and
// from above by its vanishing from each pair's degree sum on.
var MasonStothers = masonStothersThm{family.Add(registry.ProofEntry{
	Name: "MasonStothers",
	Reading: "Coprimality is load-bearing: over ℚ, p = q = t³ with d = e = f = t² " +
		"meet the divisibility hypotheses, and 6 < 6 fails. So is the hypothesis on " +
		"the derivatives, which is stronger than nonconstancy: in characteristic ℓ ≠ " +
		"2, p = t^ℓ and q = (t + 1)^ℓ with d = p, e = q and f = (2t + 1)^ℓ give 3ℓ < 2ℓ.",
	Key: "prop_d767ff3c54dc0d35",
	Build: integral_domain.IntegralDomainOn.Law(Statement{
		Binders: "∀p q d e f:(num → A).",
		Hypotheses: []string{
			"polynomial_over(R.carrier, p)",
			"polynomial_over(R.carrier, q)",
			"polynomial_over(R.carrier, d)",
			"polynomial_over(R.carrier, e)",
			"polynomial_over(R.carrier, f)",
			"polynomial_coprime(R, p, q)",
			"¬(polynomial_derivative(p) = vec_zero ∧ polynomial_derivative(q) = vec_zero)",
			"polynomial_divides(R, d, p)",
			"polynomial_divides(R, d, polynomial_derivative(p))",
			"polynomial_divides(R, e, q)",
			"polynomial_divides(R, e, polynomial_derivative(q))",
			"polynomial_divides(R, f, p + q)",
			"polynomial_divides(R, f, polynomial_derivative(p + q))",
		},
		Conclusion: "polynomial_degree(d) + polynomial_degree(e) + polynomial_degree(f) < " +
			"polynomial_degree(p) + polynomial_degree(q) ∧ " +
			"polynomial_degree(d) + polynomial_degree(e) + polynomial_degree(f) < " +
			"polynomial_degree(p) + polynomial_degree(p + q) ∧ " +
			"polynomial_degree(d) + polynomial_degree(e) + polynomial_degree(f) < " +
			"polynomial_degree(q) + polynomial_degree(p + q)",
		Abbrev: Abbrev{
			{Name: "divisorProduct", Text: "polynomial_mul(polynomial_mul(d, e), f)"},
			{Name: "wronskianDegree", Text: "polynomial_degree(polynomial_wronskian(p, q))"},
		},
	}, func(
		a *Argument,
		domain integral_domain.IntegralDomainFact[on.R],
		p, q, d, e, f *Arrow[Nat, A],
		pOver, qOver, dOver, eOver, fOver, coprime, derivativeNonzero Fact,
		dDividesP, dDividesPPrime, eDividesQ, eDividesQPrime, fDividesSum, fDividesSumPrime Fact,
	) {
		ring := integral_domain.Ring.Read(domain)
		polynomialRing := polynomial.PolynomialRingOn.Read(ring)
		multiplyOver := polynomial.PolynomialMulOver.Read(ring)
		leftZero, rightZero :=
			comm_ring.MulLeftZeroOn.Read(polynomialRing), comm_ring.MulRightZeroOn.Read(polynomialRing)
		wronskian := a.TermAs[Fun[Nat, A]]("polynomial_wronskian(p, q)")
		pairProduct := a.TermAs[Fun[Nat, A]]("polynomial_mul(d, e)")
		product := a.TermAs[Fun[Nat, A]]("«divisorProduct»")
		wronskianNonzero := a.Have(
			"coprimality and the nonzero derivative give a nonzero Wronskian",
			"polynomial_wronskian(p, q) ≠ vec_zero",
			By(derivativeNonzero, coprime, pOver, qOver, WronskianNonzero.Read(domain).At(p, q)))
		productDivides := a.Have(
			"the product of the three common divisors divides the Wronskian",
			"polynomial_divides(R, «divisorProduct», polynomial_wronskian(p, q))",
			By(
				coprime,
				dDividesP,
				dDividesPPrime,
				eDividesQ,
				eDividesQPrime,
				fDividesSum,
				fDividesSumPrime,
				dOver,
				eOver,
				fOver,
				pOver,
				qOver,
				WronskianDivisorProduct.Read(ring).At(p, q, d, e, f)))
		quotient, factorization := a.UnpackAs[Fun[Nat, A]](
			a.Unfolded(productDivides, polynomial_division.PolynomialDividesDef),
			"r")
		productNonzero := a.Have(
			"a zero divisor product would make the Wronskian zero as well",
			"«divisorProduct» ≠ vec_zero",
			By(wronskianNonzero, factorization, leftZero.AsFact().At(quotient)))
		pairProductOver := a.Have(
			"the product of d and e is over the domain",
			"polynomial_over(R.carrier, polynomial_mul(d, e))",
			By(dOver, eOver, multiplyOver.At(d, e)))
		factorsNonzero := a.Have(
			"a zero factor anywhere in the product would make it zero",
			"d ≠ vec_zero ∧ e ≠ vec_zero ∧ f ≠ vec_zero ∧ polynomial_mul(d, e) ≠ vec_zero",
			By(
				productNonzero,
				pairProductOver,
				dOver,
				eOver,
				fOver,
				leftZero.AsFact().At(e),
				rightZero.AsFact().At(d),
				leftZero.AsFact().At(f),
				rightZero.AsFact().At(pairProduct)))
		sum := a.TermAs[Fun[Nat, A]]("p + q")
		sumOver := a.Have(
			"the sum of the two polynomials is over the domain",
			"polynomial_over(R.carrier, p + q)",
			BySets(pOver, qOver, comm_ring.AddIn.Read(polynomialRing).AsFact().At(p, q)))
		degreeMul := polynomial.DegreeMul.Read(domain)
		lower := a.Have(
			"the divisor degrees add to the product degree, which is at most the Wronskian's degree",
			"polynomial_degree(d) + polynomial_degree(e) + polynomial_degree(f) ≤ «wronskianDegree»",
			ByArith(
				wronskianNonzero,
				factorsNonzero,
				pairProductOver,
				productDivides,
				dOver,
				eOver,
				fOver,
				multiplyOver.At(pairProduct, f),
				degreeMul.At(d, e),
				degreeMul.At(pairProduct, f),
				polynomial_division.DividesDegree.Read(domain).At(product, wronskian)))
		cutoff := WronskianVec.Read(ring)
		belowCutoff := func(bound string) Fact {
			return polynomial.DegreeBelow.Inst[A]().At(a.TermAs[A]("R.zero"), wronskian, a.TermAs[Nat](bound))
		}
		upper := a.Have(
			"each degree sum bounds the point where the same Wronskian starts vanishing",
			"«wronskianDegree» < polynomial_degree(p) + polynomial_degree(q) ∧ "+
				"«wronskianDegree» < polynomial_degree(p) + polynomial_degree(p + q) ∧ "+
				"«wronskianDegree» < polynomial_degree(q) + polynomial_degree(p + q)",
			ByArith(
				wronskianNonzero,
				pOver,
				qOver,
				sumOver,
				WronskianSum.Read(ring).At(p, q),
				cutoff.At(p, q),
				cutoff.At(p, sum),
				cutoff.At(sum, q),
				belowCutoff("polynomial_degree(p) + polynomial_degree(q)"),
				belowCutoff("polynomial_degree(p) + polynomial_degree(p + q)"),
				belowCutoff("polynomial_degree(q) + polynomial_degree(p + q)")))
		a.Show(
			"combine the lower bound with each strict upper bound",
			ByArith(lower, upper))
	}),
})}

// ---------------------------------------------------------------------------
// The generalized Fermat equation, Fermat's equation and Davenport's bound
// ---------------------------------------------------------------------------

// MasonStothersPowers — Mason–Stothers for a sum of powers: when
// xᵃ + yᵇ = zᶜ with nonzero exponents, the two powers on the left coprime
// and the three powers not all of zero derivative, each of a·deg x,
// b·deg y and c·deg z lies below deg x + deg y + deg z. The two summands
// are then not both of zero derivative, or their sum zᶜ would be too. The powers one below the
// exponents are Mason–Stothers divisors of xᵃ, yᵇ and zᶜ, and each of the
// three bounds cancels to one of the three claims.
var MasonStothersPowers = masonStothersPowersThm{family.Add(registry.ProofEntry{
	Name: "MasonStothersPowers",
	Key:  "prop_182c415088e10ec7",
	Build: integral_domain.IntegralDomainOn.Law(Statement{
		Binders: "∀a b c:num. ∀x y z:(num → A).",
		Hypotheses: []string{
			"¬(a = 0)",
			"¬(b = 0)",
			"¬(c = 0)",
			"polynomial_over(R.carrier, x)",
			"polynomial_over(R.carrier, y)",
			"polynomial_over(R.carrier, z)",
			"polynomial_coprime(R, polynomial_pow(x, a), polynomial_pow(y, b))",
			"¬(polynomial_derivative(polynomial_pow(x, a)) = vec_zero ∧ " +
				"    polynomial_derivative(polynomial_pow(y, b)) = vec_zero ∧ " +
				"    polynomial_derivative(polynomial_pow(z, c)) = vec_zero)",
			"polynomial_pow(x, a) + polynomial_pow(y, b) = polynomial_pow(z, c)",
		},
		Conclusion: "a * polynomial_degree(x) < «degreeSum» ∧ " +
			"b * polynomial_degree(y) < «degreeSum» ∧ " +
			"c * polynomial_degree(z) < «degreeSum»",
		Abbrev: Abbrev{
			{Name: "degreeSum", Text: "polynomial_degree(x) + polynomial_degree(y) + polynomial_degree(z)"},
			// written over the predecessors i, j, k of a, b, c that the proof obtains
			{Name: "divisorDegrees", Text: "polynomial_degree(polynomial_pow(x, i)) + " +
				"polynomial_degree(polynomial_pow(y, j)) + " +
				"polynomial_degree(polynomial_pow(z, k))"},
		},
	}, func(
		arg *Argument,
		domain integral_domain.IntegralDomainFact[on.R],
		a, b, c *Expr[Nat],
		x, y, z *Arrow[Nat, A],
		aNonzero, bNonzero, cNonzero, xOver, yOver, zOver, coprime, derivativeNonzero, equation Fact,
	) {
		ring := integral_domain.Ring.Read(domain)
		powerOver := polynomial.PolynomialPowOver.Read(ring)
		xPower, yPower :=
			arg.TermAs[Fun[Nat, A]]("polynomial_pow(x, a)"), arg.TermAs[Fun[Nat, A]]("polynomial_pow(y, b)")
		i, aSuccessor := arg.ObtainAs[Nat](
			"a is a successor, being nonzero",
			"∃i:num. a = suc(i)",
			By(Normalized, aNonzero, peano.Cases.At(a)))
		j, bSuccessor := arg.ObtainAs[Nat](
			"so is b",
			"∃j:num. b = suc(j)",
			By(Normalized, bNonzero, peano.Cases.At(b)))
		k, cSuccessor := arg.ObtainAs[Nat](
			"and so is c",
			"∃k:num. c = suc(k)",
			By(Normalized, cNonzero, peano.Cases.At(c)))
		summandsDerivative := arg.Have(
			"the two summands are not both of zero derivative, or zᶜ, their sum, would be too",
			"¬(polynomial_derivative(polynomial_pow(x, a)) = vec_zero ∧ "+
				"    polynomial_derivative(polynomial_pow(y, b)) = vec_zero)",
			Derive(func(branch *Argument) {
				bothZero := branch.SupposeNot()
				coefficients := branch.Have(
					"the coefficients of the two summands lie in the domain",
					"∀n:num. polynomial_pow(x, a)(n) ∈ R.carrier ∧ polynomial_pow(y, b)(n) ∈ R.carrier",
					By(xOver, yOver, powerOver.At(a, x), powerOver.At(b, y), polynomial.PolynomialOverDef))
				zPowerDerivativeZero := branch.Have(
					"then the derivative of zᶜ = xᵃ + yᵇ is the sum of two zero derivatives",
					"polynomial_derivative(polynomial_pow(z, c)) = vec_zero",
					ByArith(
						polynomial.PolynomialRingOn.Read(ring),
						coefficients,
						equation,
						bothZero,
						polynomial.DerivativeAdd.Read(ring).At(xPower, yPower)))
				branch.Show(
					"against the three powers not all being of zero derivative",
					By(derivativeNonzero, bothZero, zPowerDerivativeZero))
			}))
		nextPower := polynomial_division.PowDividesNextPow.Read(ring)
		sumDivisibility := arg.Have(
			"zᵏ divides zᶜ = xᵃ + yᵇ and its derivative",
			"polynomial_divides(R, polynomial_pow(z, k), polynomial_pow(x, a) + polynomial_pow(y, b)) ∧ "+
				"polynomial_divides(R, "+
				"    polynomial_pow(z, k), "+
				"    polynomial_derivative(polynomial_pow(x, a) + polynomial_pow(y, b)))",
			By(equation, cSuccessor, zOver, nextPower.At(k, z)))
		bounds := arg.Have(
			"Mason–Stothers at xᵃ + yᵇ = zᶜ, with the divisors xⁱ, yʲ and zᵏ, "+
				"bounds their degrees by the degrees of each pair of xᵃ, yᵇ, zᶜ",
			"«divisorDegrees» < "+
				"polynomial_degree(polynomial_pow(x, a)) + polynomial_degree(polynomial_pow(y, b)) ∧ "+
				"«divisorDegrees» < "+
				"polynomial_degree(polynomial_pow(x, a)) + polynomial_degree(polynomial_pow(z, c)) ∧ "+
				"«divisorDegrees» < "+
				"polynomial_degree(polynomial_pow(y, b)) + polynomial_degree(polynomial_pow(z, c))",
			By(
				summandsDerivative,
				equation,
				aSuccessor,
				bSuccessor,
				sumDivisibility,
				coprime,
				xOver,
				yOver,
				zOver,
				nextPower.At(i, x),
				nextPower.At(j, y),
				powerOver.At(a, x),
				powerOver.At(b, y),
				powerOver.At(i, x),
				powerOver.At(j, y),
				powerOver.At(k, z),
				MasonStothers.Read(domain).At(
					xPower,
					yPower,
					arg.TermAs[Fun[Nat, A]]("polynomial_pow(x, i)"),
					arg.TermAs[Fun[Nat, A]]("polynomial_pow(y, j)"),
					arg.TermAs[Fun[Nat, A]]("polynomial_pow(z, k)"))))
		degreePower := polynomial.DegreePow.Read(domain)
		arg.Show(
			"in degrees, with a = i + 1, b = j + 1 and c = k + 1, each bound "+
				"cancels to one of a·deg x, b·deg y and c·deg z below the degree sum",
			ByArith(
				bounds,
				aSuccessor,
				bSuccessor,
				cSuccessor,
				xOver,
				yOver,
				zOver,
				degreePower.At(a, x),
				degreePower.At(b, y),
				degreePower.At(c, z),
				degreePower.At(i, x),
				degreePower.At(j, y),
				degreePower.At(k, z)))
	}),
})}

// FermatCatalanPolynomial — the generalized Fermat, or Fermat–Catalan,
// equation over the polynomials of an integral domain: for exponents a, b
// and c that are not zero in the ring and satisfy 1/a + 1/b + 1/c ≤ 1, a
// solution of xᵃ + yᵇ = zᶜ with x and y coprime has x, y and z all of zero
// derivative. When both powers on the left have zero derivative, so does
// zᶜ, and the vanishing descends to the bases. Otherwise Mason–Stothers
// for the sum of powers puts a·deg x, b·deg y and c·deg z each below the
// sum S of the degrees; scaled by bc, ca and ab and added, they give
// abc·S < (ab + bc + ca)·S, against the exponent condition.
var FermatCatalanPolynomial = fermatCatalanPolynomialThm{family.Add(registry.ProofEntry{
	Name: "FermatCatalanPolynomial",
	Reading: "The exponent condition is load-bearing: at a = b = c = 2, (t² − 1)² + " +
		"(2t)² = (t² + 1)² over ℚ, and 12 ≤ 8 fails. So are the numerals: in " +
		"characteristic 3, t³ + 1³ = (t + 1)³ at a = b = c = 3 with t' = 1. Coprimality " +
		"is what excludes x = y = t with z = w • t for w³ = 2, at a = b = c = 3 over ℝ.",
	Key: "prop_6109deda6cc0a549",
	Build: integral_domain.IntegralDomainOn.Law(Statement{
		Binders: "∀a b c:num. ∀x y z:(num → A).",
		Hypotheses: []string{
			"a * b + b * c + c * a ≤ a * b * c",
			"¬(«numeral»(a) = R.zero)",
			"¬(«numeral»(b) = R.zero)",
			"¬(«numeral»(c) = R.zero)",
			"polynomial_over(R.carrier, x)",
			"polynomial_over(R.carrier, y)",
			"polynomial_over(R.carrier, z)",
			"polynomial_coprime(R, x, y)",
			"polynomial_pow(x, a) + polynomial_pow(y, b) = polynomial_pow(z, c)",
		},
		Conclusion: "polynomial_derivative(x) = vec_zero ∧ " +
			"polynomial_derivative(y) = vec_zero ∧ " +
			"polynomial_derivative(z) = vec_zero",
		Abbrev: Abbrev{
			{Name: "degreeSum", Text: "polynomial_degree(x) + polynomial_degree(y) + polynomial_degree(z)"},
		},
	}, func(
		arg *Argument,
		domain integral_domain.IntegralDomainFact[on.R],
		a, b, c *Expr[Nat],
		x, y, z *Arrow[Nat, A],
		condition, aNumeralNonzero, bNumeralNonzero, cNumeralNonzero, xOver, yOver, zOver, coprime, equation Fact,
	) {
		ring := integral_domain.Ring.Read(domain)
		someDerivativeNonzero := arg.Unless(
			arg.Term("polynomial_derivative(polynomial_pow(x, a)) = vec_zero ∧ "+
				"polynomial_derivative(polynomial_pow(y, b)) = vec_zero ∧ "+
				"polynomial_derivative(polynomial_pow(z, c)) = vec_zero"),
			"the derivatives of the three powers vanish",
			Given(func(branch *Argument, derivativesZero Fact) {
				vanishing := polynomial.PowDerivativeZero.Read(domain)
				branch.Show(
					"the exponents are nonzero in the ring, so vanishing descends from each power to its base",
					By(
						aNumeralNonzero,
						bNumeralNonzero,
						cNumeralNonzero,
						derivativesZero,
						xOver,
						yOver,
						zOver,
						vanishing.At(a, x),
						vanishing.At(b, y),
						vanishing.At(c, z)))
			}))
		exponentsNonzero := arg.Have(
			"a, b and c are not zero, the numeral at zero being R.zero",
			"¬(a = 0) ∧ ¬(b = 0) ∧ ¬(c = 0)",
			By(aNumeralNonzero, bNumeralNonzero, cNumeralNonzero, comm_monoid.MonoidPowDef))
		degreeBounds := arg.Have(
			"Mason–Stothers for the sum of powers puts a·deg x, b·deg y and c·deg z below the degree sum",
			"a * polynomial_degree(x) < «degreeSum» ∧ "+
				"b * polynomial_degree(y) < «degreeSum» ∧ "+
				"c * polynomial_degree(z) < «degreeSum»",
			By(
				exponentsNonzero,
				someDerivativeNonzero,
				xOver,
				yOver,
				zOver,
				coprime,
				equation,
				polynomial_division.CoprimePow.Read(ring).At(a, b, x, y),
				MasonStothersPowers.Read(domain).At(a, b, c, x, y, z)))
		scaled := arg.Have(
			"multiply the three bounds by the positive products bc, ca and ab",
			"a * b * c * polynomial_degree(x) < b * c * «degreeSum» ∧ "+
				"a * b * c * polynomial_degree(y) < c * a * «degreeSum» ∧ "+
				"a * b * c * polynomial_degree(z) < a * b * «degreeSum»",
			ByArith(degreeBounds, exponentsNonzero))
		scaledSum := arg.Have(
			"adding them, abc times the degree sum lies below ab + bc + ca times it",
			"a * b * c * «degreeSum» < (a * b + b * c + c * a) * «degreeSum»",
			ByArith(scaled))
		arg.Show(
			"which the exponent condition ab + bc + ca ≤ abc forbids",
			ByArith(scaledSum, condition))
	}),
})}

// FermatPolynomial — Fermat's equation over the polynomials of an
// integral domain: for an exponent n ≥ 3 that is not zero in the ring, a
// solution with x and y coprime has x, y and z all of zero derivative. It
// is the generalized equation at a = b = c = n, whose condition
// 3n² ≤ n³ holds for n ≥ 3.
var FermatPolynomial = fermatPolynomialThm{family.Add(registry.ProofEntry{
	Name: "FermatPolynomial",
	Reading: "The hypotheses on n are load-bearing: in characteristic 3, t³ + 1³ " +
		"= (t + 1)³ with t' = 1, and at n = 2, (t² − 1)² + (2t)² = (t² + 1)² over ℚ. " +
		"Coprimality is what excludes x = y = t with z = w • t for wⁿ = 2 over ℝ.",
	Key: "prop_15116f8e4002b401",
	Build: integral_domain.IntegralDomainOn.Law(Statement{
		Binders: "∀n:num. ∀x y z:(num → A).",
		Hypotheses: []string{
			"3 ≤ n",
			"¬(«numeral»(n) = R.zero)",
			"polynomial_over(R.carrier, x)",
			"polynomial_over(R.carrier, y)",
			"polynomial_over(R.carrier, z)",
			"polynomial_coprime(R, x, y)",
			"polynomial_pow(x, n) + polynomial_pow(y, n) = polynomial_pow(z, n)",
		},
		Conclusion: "polynomial_derivative(x) = vec_zero ∧ " +
			"polynomial_derivative(y) = vec_zero ∧ " +
			"polynomial_derivative(z) = vec_zero",
	}, func(
		a *Argument,
		domain integral_domain.IntegralDomainFact[on.R],
		n *Expr[Nat],
		x, y, z *Arrow[Nat, A],
		atLeastThree, numeralNonzero, xOver, yOver, zOver, coprime, equation Fact,
	) {
		condition := a.Have(
			"for n ≥ 3, three times n² is at most n³",
			"n * n + n * n + n * n ≤ n * n * n",
			ByArith(atLeastThree))
		a.Show(
			"Fermat's equation is the generalized one at a = b = c = n",
			By(
				condition,
				numeralNonzero,
				xOver,
				yOver,
				zOver,
				coprime,
				equation,
				FermatCatalanPolynomial.Read(domain).At(n, n, n, x, y, z)))
	}),
})}

// DavenportCoprime — Davenport's bound for coprime f and g over an
// integral domain in which 3 is not zero: when f has a nonzero derivative,
// f³ − g² has degree at least half the degree of f, plus one. With
// h = f³ − g², Mason–Stothers for the sum of powers g² + h¹ = f³, the
// summands coprime and f³ of nonzero derivative, puts 2·deg g and 3·deg f
// below deg g + deg h + deg f. Each bound is strict, so in ℕ their sum
// gains two: deg f + 2 ≤ 2·deg h.
var DavenportCoprime = davenportCoprimeThm{family.Add(registry.ProofEntry{
	Name: "DavenportCoprime",
	Reading: "3 ≠ R.zero is load-bearing: over 𝔽₃, f = t² + t and g = (t − 1)³ " +
		"are coprime with f' = 2t + 1 ≠ 0, and f³ − g² = 2 is constant. So is f' ≠ 0, " +
		"which is stronger than f nonconstant: in characteristic 2, f = t² and g = t³ " +
		"+ 1 give f³ − g² = 1. So is coprimality: f = t² and g = t³ give f³ − g² = 0.",
	Key: "prop_30ae76b06585d60",
	Build: integral_domain.IntegralDomainOn.Law(Statement{
		Binders: "∀f g:(num → A).",
		Hypotheses: []string{
			"polynomial_over(R.carrier, f)",
			"polynomial_over(R.carrier, g)",
			"polynomial_coprime(R, f, g)",
			"¬(polynomial_derivative(f) = vec_zero)",
			"¬(«numeral»(3) = R.zero)",
		},
		Conclusion: "polynomial_degree(f) + 2 ≤ " +
			"2 * polynomial_degree(polynomial_pow(f, 3) - polynomial_pow(g, 2))",
	}, func(
		a *Argument,
		domain integral_domain.IntegralDomainFact[on.R],
		f, g *Arrow[Nat, A],
		fOver, gOver, coprime, derivativeNonzero, numeralNonzero Fact,
	) {
		ring := integral_domain.Ring.Read(domain)
		polynomials := polynomial.PolynomialRingOn.Read(ring)
		powerOver := polynomial.PolynomialPowOver.Read(ring)
		one, two, three := a.TermAs[Nat]("1"), a.TermAs[Nat]("2"), a.TermAs[Nat]("3")
		fCube, gSquare :=
			a.TermAs[Fun[Nat, A]]("polynomial_pow(f, 3)"), a.TermAs[Fun[Nat, A]]("polynomial_pow(g, 2)")
		h, hDef := a.LetAs[Fun[Nat, A]]("h", "polynomial_pow(f, 3) - polynomial_pow(g, 2)")
		members := a.Have(
			"f³ and g² lie in the polynomial ring",
			"polynomial_pow(f, 3) ∈ «polynomialRingCarrier» ∧ polynomial_pow(g, 2) ∈ «polynomialRingCarrier»",
			By(fOver, gOver, powerOver.At(three, f), powerOver.At(two, g)))
		equation := a.Have(
			"by the definition of h, g² + h is f³",
			"polynomial_pow(g, 2) + h = polynomial_pow(f, 3)",
			ByArith(polynomials, hDef, fOver, gOver))
		hOver := a.Have(
			"h, a difference in the polynomial ring, is a polynomial over the domain",
			"polynomial_over(R.carrier, h)",
			By(Normalized, hDef, members, comm_ring.SubIn.Read(polynomials).AsFact().At(fCube, gSquare)))
		summandsCoprime := a.Have(
			"powers of coprime f and g are coprime, and g², coprime to g² + h = f³, is coprime to h",
			"polynomial_coprime(R, polynomial_pow(g, 2), h)",
			By(
				coprime,
				fOver,
				gOver,
				hOver,
				equation,
				powerOver.At(three, f),
				powerOver.At(two, g),
				polynomial_division.CoprimePow.Read(ring).At(three, two, f, g),
				polynomial_division.CoprimeSymm.Read(ring).At(fCube, gSquare),
				polynomial_division.CoprimeSum.Read(ring).At(gSquare, h)))
		cubeDerivativeNonzero := a.Have(
			"f³ has a nonzero derivative, 3 being nonzero in the domain and f′ not zero",
			"¬(polynomial_derivative(polynomial_pow(f, 3)) = vec_zero)",
			By(
				numeralNonzero,
				derivativeNonzero,
				fOver,
				polynomial.PowDerivativeZero.Read(domain).At(three, f)))
		hFirst := a.Have(
			"h is its own first power",
			"polynomial_pow(h, 1) = h",
			ByArith(polynomials, hOver))
		exponentsNonzero := a.Have(
			"the exponents 2, 1 and 3 are not zero",
			"¬(2 = 0) ∧ ¬(1 = 0) ∧ ¬(3 = 0)",
			ByArith())
		bounds := a.Have(
			"Mason–Stothers for the sum of powers g² + h¹ = f³ puts 2·deg g and 3·deg f below the degree sum",
			"2 * polynomial_degree(g) < polynomial_degree(g) + polynomial_degree(h) + polynomial_degree(f) ∧ "+
				"3 * polynomial_degree(f) < polynomial_degree(g) + polynomial_degree(h) + polynomial_degree(f)",
			By(
				exponentsNonzero,
				hFirst,
				equation,
				cubeDerivativeNonzero,
				summandsCoprime,
				gOver,
				hOver,
				fOver,
				MasonStothersPowers.Read(domain).At(two, one, three, g, h, f)))
		a.Show(
			"so deg g < deg h + deg f and 2·deg f < deg g + deg h; each is strict, so their sum gains two",
			ByArith(bounds))
	}),
})}
