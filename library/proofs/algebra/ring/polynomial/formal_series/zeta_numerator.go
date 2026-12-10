// zeta_numerator.go — series whose tail is that of a Riemann–Roch count,
// cleared to polynomials by the factors 1 − T and 1 − cT or their d-step
// versions: (1 − T) clears an eventually constant series to a polynomial
// with that constant as its value at one; the numerator (1 − T)(1 − cT)·a
// of a series following the tail past degree 2g − 2 vanishes past
// degree 2g, starts at one and takes the value h at one; and a series
// supported on the multiples of d whose tail there is a Riemann–Roch count
// is cleared to a polynomial by (1 − Tᵈ)(1 − cᵈTᵈ) and has a simple pole
// at one.

package formal_series

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/integral_domain"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_evaluation"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_monus"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
)

// EventuallyConstantDifference — for a series f over a commutative ring that
// is the constant C from M on, (1 − T)·f vanishes from M + 1 on, so is a
// polynomial, and takes the value C at one. Multiplying by 1 − T takes the
// first difference f(n) − f(n − 1), f(0) at n = 0 (BinomialConvolution at
// c = 1 and shift one), whose two terms are both C from M + 1 on; at one the
// polynomial takes the sum of its coefficients below M + 1 (EvalOneBelow),
// and those first differences telescope to f(M), which is C.
var EventuallyConstantDifference = eventuallyConstantDifferenceThm{family.Add(registry.ProofEntry{
	Name: "EventuallyConstantDifference",
	Key:  "prop_cf393cecbcabab5",
	Build: comm_ring.CommRingOn.Law(Statement{
		Binders: "∀f:(num → A). ∀C:A. ∀M:num.",
		Hypotheses: []string{
			"∀n:num. f(n) ∈ R.carrier",
			"∀i:num. M ≤ i ⇒ f(i) = C",
		},
		Conclusion: "vec⟨suc(M)⟩(polynomial_mul(«1−T», f)) ∧ " +
			"polynomial_over(R.carrier, polynomial_mul(«1−T», f)) ∧ " +
			"polynomial_eval(polynomial_mul(«1−T», f), R.one) = C",
	}, func(
		arg *Argument,
		ring comm_ring.CommRingFact[on.R],
		f *Arrow[Nat, A],
		C *Expr[A],
		M *Expr[Nat],
		coefficients, tail Fact,
	) {
		one := arg.MemberOf[on.R](arg.TermAs[A]("R.one"), comm_ring.OneIn.Read(ring))
		first := arg.TermAs[Nat]("1")
		cleared := arg.TermAs[Fun[Nat, A]]("polynomial_mul(«1−T», f)")
		variable := arg.Have(
			"T is a polynomial over the ring, so every coefficient of it lies there",
			"∀i:num. basis_vector(1, i) ∈ R.carrier",
			By(polynomial.BasisVectorOver.Read(ring).At(first), polynomial.PolynomialOverDef))
		difference := arg.Have(
			"multiplying by 1 − T, which is 1 − 1·T, takes the first difference",
			"∀n:num. polynomial_mul(«1−T», f, n) = f(n) + COND(1 ≤ n, -f(n - 1), R.zero)",
			arg.ForEach(func(n *Expr[Nat]) Action {
				return By(
					coefficients,
					variable,
					vec_space.SmulOneOn.Read(ring).At(arg.TermAs[Fun[Nat, A]]("basis_vector(1)")),
					comm_monoid.LeftIdentityOn.Read(comm_ring.MulMonoidOn.Read(ring)),
					polynomial.BinomialConvolution.Read(ring).At(one, first, n, f))
			}))
		inRing := arg.Have(
			"so every coefficient of (1 − T)·f lies in the ring",
			"∀n:num. polynomial_mul(«1−T», f, n) ∈ R.carrier",
			By(
				coefficients,
				difference,
				comm_ring.AddIn.Read(ring),
				comm_ring.NegIn.Read(ring),
				comm_ring.ZeroIn.Read(ring)))
		constant := arg.Have(
			"C is f(M), so it lies in the ring",
			"C ∈ R.carrier",
			By(Normalized, coefficients.At(M), tail.At(M), nat_order.LessEqRefl.At(M)))
		support := arg.Have(
			"from suc(M) on, f(n) and f(n − 1) are both C, so the difference vanishes",
			"vec⟨suc(M)⟩(polynomial_mul(«1−T», f))",
			Derive(func(arg *Argument) {
				arg.Do(Unfold(vec_space.VecDef))
				i := arg.FixAs[Nat]("i")
				beyond := arg.Assume()
				previous := arg.TermAs[Nat]("i - 1")
				arg.Show(
					"the two values cancel",
					ByArith(
						ring,
						constant,
						beyond,
						coefficients.At(i),
						coefficients.At(previous),
						difference.At(i),
						tail.At(i),
						tail.At(previous)))
			}))
		isPolynomial := arg.Have(
			"so the difference is a polynomial over the ring",
			"polynomial_over(R.carrier, polynomial_mul(«1−T», f))",
			By(support, inRing, polynomial.PolynomialOverDef))
		clauses := finite_sum.ModuleSumBelowClauses.Read(comm_ring.AddMonoidOn.Read(ring)).At(cleared)
		next := arg.Have(
			"a sum of coefficients below suc(k) adds the one at k to the sum below k",
			"∀k:num. "+
				"    module_sum(R.add, R.zero, {j:num | j < suc(k)}, polynomial_mul(«1−T», f)) = "+
				"    module_sum(R.add, R.zero, {j:num | j < k}, polynomial_mul(«1−T», f)) + "+
				"    polynomial_mul(«1−T», f, k)",
			By(inRing, clauses))
		telescope := arg.Have(
			"the first differences telescope: the coefficients below suc(k) sum to f(k)",
			"∀k:num. module_sum(R.add, R.zero, {j:num | j < suc(k)}, polynomial_mul(«1−T», f)) = f(k)",
			Derive(func(arg *Argument) {
				k := arg.FixAs[Nat]("k")
				origin := arg.TermAs[Nat]("0")
				arg.Induct(k)
				arg.Base(
					"below one the sum is the coefficient at zero, which is f(0)",
					ByArith(ring, clauses, next.At(origin), difference.At(origin), coefficients.At(origin)))
				arg.Step(
					"the coefficient at suc(k), f(suc(k)) less f(k), moves the sum from f(k) to f(suc(k))",
					func(arg *Argument, ih Fact) {
						successor := arg.TermAs[Nat]("suc(k)")
						arg.Show(
							"the sum below suc(suc(k)) is f(k) plus f(suc(k)) less f(k)",
							ByArith(
								ring,
								ih,
								next.At(successor),
								difference.At(successor),
								coefficients.At(successor),
								coefficients.At(k)))
					})
			}))
		value := arg.Have(
			"its value at one telescopes to f(M), which is C",
			"polynomial_eval(polynomial_mul(«1−T», f), R.one) = C",
			CalcEq(
				Leg(
					arg.TermAs[A]("module_sum(R.add, R.zero, {i:num | i < suc(M)}, polynomial_mul(«1−T», f))"),
					"at one, a polynomial takes the sum of its coefficients below its support bound",
					By(
						isPolynomial,
						support,
						polynomial_evaluation.EvalOneBelow.Read(ring).AsFact().At(arg.TermAs[Nat]("suc(M)"), cleared))),
				Leg(
					arg.TermAs[A]("f(M)"),
					"the first differences telescope",
					By(telescope.At(M))),
				FinalLeg(
					"and f is C from M on",
					By(tail.At(M), nat_order.LessEqRefl.At(M)))))
		arg.Show(
			"the difference vanishes from suc(M) on, is a polynomial and takes the value C at one",
			By(support, isPolynomial, value))
	}),
})}

// RiemannRochNumerator — for a series a over an integral domain that starts at
// one and, past degree 2g − 2, follows the Riemann–Roch tail
// (c − 1)·a(n) = h·(c^(n+1−g) − 1), the numerator (1 − T)(1 − cT)·a vanishes
// past degree 2g, has constant coefficient one and takes the value h at one.
// The numerator is 1 − T times U = (1 − cT)·a, whose coefficient at n is a(n)
// less c·a(n − 1) past 0 and a(0) at 0. From 2g on, (c − 1)·U(n) is
// (c − 1)·h: past 0 by the tail at n and at n − 1, c^(n+1−g) being c times
// c^(n−g); at 0, in that range only when g = 0, by the tail at 0 alone. Then
// c − 1, not zero as c is not one, cancels in the domain, so U is the
// constant h from 2g on, and EventuallyConstantDifference gives the vanishing
// past 2g and the value h at one; the constant coefficient is that of the
// binomial 1 − T, one (BinomialOver), times U(0) = a(0) = 1.
var RiemannRochNumerator = riemannRochNumeratorThm{family.Add(registry.ProofEntry{
	Name: "RiemannRochNumerator",
	Key:  "prop_562162937c2d4549",
	Build: integral_domain.IntegralDomainOn.Law(Statement{
		Binders: "∀c h:A. ∀g:num. ∀a:(num → A).",
		Hypotheses: []string{
			"c ∈ R.carrier",
			"h ∈ R.carrier",
			"∀n:num. a(n) ∈ R.carrier",
			"c ≠ R.one",
			"a(0) = R.one",
			"∀n:num. 2 * g ≤ n + 1 ⇒ (c - R.one) * a(n) = h * («power»(n + 1 - g) - R.one)",
		},
		Conclusion: "(∀n:num. 2 * g < n ⇒ «numerator»(n) = R.zero) ∧ " +
			"«numerator»(0) = R.one ∧ " +
			"polynomial_eval(«numerator», R.one) = h",
		Abbrev: Abbrev{
			{Name: "power", Text: "λn:num. monoid_pow(R.mul, R.one, c, n)"},
			{Name: "1−cT", Text: "basis_vector(0) - c • basis_vector(1)"},
			{Name: "numerator", Text: "polynomial_mul(polynomial_mul(«1−T», «1−cT»), a)"},
		},
	}, func(
		arg *Argument,
		domain integral_domain.IntegralDomainFact[on.R],
		c, h *Member[A, on.R],
		g *Expr[Nat],
		a *Arrow[Nat, A],
		coefficients, notOne, initialOne, tail Fact,
	) {
		ring := integral_domain.Ring.Read(domain)
		one := arg.MemberOf[on.R](arg.TermAs[A]("R.one"), comm_ring.OneIn.Read(ring))
		origin, first := arg.TermAs[Nat]("0"), arg.TermAs[Nat]("1")
		oneMinusT, oneMinusCT :=
			arg.TermAs[Fun[Nat, A]]("«1−T»"), arg.TermAs[Fun[Nat, A]]("«1−cT»")
		U := arg.TermAs[Fun[Nat, A]]("polynomial_mul(«1−cT», a)")
		variable := arg.Have(
			"T is a polynomial over the ring, so every coefficient of it lies there",
			"∀i:num. basis_vector(1, i) ∈ R.carrier",
			By(polynomial.BasisVectorOver.Read(ring).At(first), polynomial.PolynomialOverDef))
		binomials := arg.Have(
			"1 − T, the binomial 1 − 1·T, and 1 − cT are polynomials over the ring, 1 − T starting with one",
			"polynomial_over(R.carrier, «1−T») ∧ «1−T»(0) = R.one ∧ polynomial_over(R.carrier, «1−cT»)",
			By(
				one,
				c,
				variable,
				vec_space.SmulOneOn.Read(ring).At(arg.TermAs[Fun[Nat, A]]("basis_vector(1)")),
				At(Read(polynomial.BinomialOver, ring), one, first),
				At(Read(polynomial.BinomialOver, ring), c, first)))
		factors := arg.Have(
			"so every coefficient of them lies in the ring, as every term of a does",
			"∀i:num. «1−T»(i) ∈ R.carrier ∧ «1−cT»(i) ∈ R.carrier ∧ a(i) ∈ R.carrier",
			By(binomials, coefficients, polynomial.PolynomialOverDef))
		linearProduct := arg.Have(
			"(1 − cT)·a at n is a(n) less c·a(n − 1), the subtracted term present from n = 1 on",
			"∀n:num. polynomial_mul(«1−cT», a, n) = a(n) + COND(1 ≤ n, -(c * a(n - 1)), R.zero)",
			arg.ForEach(func(n *Expr[Nat]) Action {
				return By(coefficients, polynomial.BinomialConvolution.Read(ring).At(c, first, n, a))
			}))
		products := arg.Have(
			"the coefficients of (1 − cT)·a lie in the ring",
			"∀n:num. polynomial_mul(«1−cT», a, n) ∈ R.carrier",
			By(factors, polynomial.SeriesMulIn.Read(ring)))
		cMinusOne := comm_ring.SubIn.Read(ring).At(c, one)
		cMinusOneNonzero := arg.Have(
			"c − 1 is not zero, since c is not one",
			"c - R.one ≠ R.zero",
			ByArith(ring, c, notOne))
		constantTail := arg.Have(
			"from 2g on, U = (1 − cT)·a is the constant h",
			"∀i:num. 2 * g ≤ i ⇒ polynomial_mul(«1−cT», a, i) = h",
			Derive(func(arg *Argument) {
				i := arg.FixAs[Nat]("i")
				reached := arg.Assume()
				value := arg.MemberOf[on.R](arg.TermAs[A]("polynomial_mul(«1−cT», a, i)"), products.At(i))
				scaled := arg.Have(
					"c − 1 times U(i) is c − 1 times h",
					"(c - R.one) * polynomial_mul(«1−cT», a, i) = (c - R.one) * h",
					Derive(func(arg *Argument) {
						positive := arg.Unless(
							arg.TermAs[Bool]("i = 0"),
							"at zero, which 2g reaches only at g = 0, U(0) is a(0) "+
								"and the tail at zero reads (c − 1)·a(0) = h·(c − 1)",
							Given(func(arg *Argument, iZero Fact) {
								genusZero := arg.Have(
									"the genus is zero",
									"g = 0",
									ByArith(reached, iZero))
								arg.Show(
									"the tail at zero, its power being c itself",
									ByArith(
										ring,
										c,
										h,
										value,
										genusZero,
										iZero,
										coefficients.At(origin),
										linearProduct.At(i),
										tail.At(origin)))
							}))
						previous := arg.TermAs[Nat]("i - 1")
						step := arg.Have(
							"past zero, i and i − 1 both lie in the tail, and the exponent at i − 1 is i − g",
							"2 * g ≤ i + 1 ∧ 2 * g ≤ i - 1 + 1 ∧ i - 1 + 1 - g = i - g",
							ByArith(reached, positive))
						power := arg.Have(
							"the power at i is c times the power at i − 1",
							"«power»(i + 1 - g) = c * «power»(i - g)",
							ByArith(reached, comm_monoid.MonoidPowDef))
						equations := arg.Have(
							"read the two tail equations through the one-step power law",
							"(c - R.one) * a(i) = h * (c * «power»(i - g) - R.one) ∧ "+
								"(c - R.one) * a(i - 1) = h * («power»(i - g) - R.one)",
							By(step, power, tail.At(i), tail.At(previous)))
						parts := arg.Conjuncts(
							equations,
							"the tail value at i",
							"the tail value at i − 1")
						atI, atPrevious := parts[0], parts[1]
						arg.Show(
							"the geometric terms cancel in the scaled difference",
							ByArith(
								ring,
								c,
								h,
								positive,
								coefficients.At(i),
								coefficients.At(previous),
								linearProduct.At(i),
								atI,
								Scaled(c, atPrevious)))
					}))
				arg.Show(
					"cancel c − 1, which is not zero, in the domain",
					By(scaled, cMinusOneNonzero, integral_domain.MulCancelLeft.Read(domain).At(cMinusOne, value, h)))
			}))
		numerator := arg.Have(
			"the numerator is 1 − T times U",
			"«numerator» = polynomial_mul(«1−T», polynomial_mul(«1−cT», a))",
			By(factors, polynomial.PolynomialMulAssoc.Read(ring).At(oneMinusT, oneMinusCT, a)))
		cleared := arg.Have(
			"so the numerator vanishes from 2g + 1 on and takes the value h at one",
			"vec⟨suc(2 * g)⟩(«numerator») ∧ polynomial_eval(«numerator», R.one) = h",
			By(
				products,
				constantTail,
				numerator,
				EventuallyConstantDifference.Read(ring).At(U, h, arg.TermAs[Nat]("2 * g"))))
		parts := arg.Conjuncts(
			cleared,
			"the numerator vanishes from 2g + 1 on",
			"and takes the value h at one")
		support, valueAtOne := parts[0], parts[1]
		vanishing := arg.Unfolded(support, vec_space.VecDef)
		arg.Show(
			"the three numerator properties",
			SplitConjAll(
				Case(
					"coefficients past twice the genus vanish",
					Derive(func(arg *Argument) {
						n := arg.FixAs[Nat]("n")
						beyond := arg.Assume()
						arg.Show(
							"n is at least 2g + 1, where the numerator vanishes",
							ByArith(beyond, vanishing.At(n)))
					})),
				Case(
					"the constant coefficient is that of 1 − T times that of U, one each",
					Derive(func(arg *Argument) {
						atZero := arg.Have(
							"the constant coefficient of a product is the product of the constant coefficients",
							"«numerator»(0) = «1−T»(0) * polynomial_mul(«1−cT», a, 0)",
							By(numerator, factors, products, polynomial.PolynomialMulAtZero.Read(ring).At(oneMinusT, U)))
						uStart := arg.Have(
							"U starts with a(0), which is one",
							"polynomial_mul(«1−cT», a, 0) = R.one",
							ByArith(ring, c, initialOne, coefficients.At(origin), linearProduct.At(origin)))
						arg.Show(
							"so the numerator starts with one times one",
							ByArith(ring, atZero, binomials, uStart))
					})),
				Case(
					"the numerator takes the value h at one",
					By(valueAtOne))))
	}),
})}

// PeriodicTailRationality — a series a, zero off the multiples of d and on
// them eventually (c − 1)·a(d·j) = h·(c^(d·j+1−g) − 1), is cleared to a
// polynomial by the two d-step factors 1 − Tᵈ and 1 − cᵈTᵈ and has a simple
// pole at one, provided h is not zero and cᵈ is not one. a is the series B,
// B(j) = a(d·j), with Tᵈ substituted for T, and on B the d-steps are single
// steps: past the tail's bound, where the exponent at j is d more than the
// exponent at j − 1, U = (1 − cᵈT)·B has (c − 1)·U(j) = h·(cᵈ − 1). The
// factor c − 1 is not zero, since cᵈ is not one, and cancels in the domain:
// U is eventually a constant, and that constant is not zero, (c − 1) times
// it being the product of the nonzero h and cᵈ − 1. So (1 − T)·U is a
// polynomial with that value at one (EventuallyConstantDifference), and with
// 1 − cᵈT it witnesses the simple pole of B. Substituting Tᵈ carries
// (1 − T)(1 − cᵈT)·B to (1 − Tᵈ)(1 − cᵈTᵈ)·a, a polynomial again, and the
// simple pole of B to that of a (SimplePoleSubstitute).
var PeriodicTailRationality = periodicTailRationalityThm{family.Add(registry.ProofEntry{
	Name: "PeriodicTailRationality",
	Key:  "prop_b2bb7eeeb21f6348",
	Build: family.Sections(integral_domain.IntegralDomainOn.Statement(Statement{
		Binders: "∀c h:A. ∀g d:num. ∀a:(num → A).",
		Hypotheses: []string{
			"characteristic_zero(R)",
			"c ∈ R.carrier",
			"h ∈ R.carrier",
			"∀n:num. a(n) ∈ R.carrier",
			"h ≠ R.zero",
			"«power»(d) ≠ R.one",
			"0 < d",
			"∀n:num. ¬(∃j:num. d * j = n) ⇒ a(n) = R.zero",
			"∃N:num. ∀j:num. N ≤ j ⇒ (c - R.one) * a(d * j) = h * («power»(d * j + 1 - g) - R.one)",
		},
		Conclusion: "polynomial_over(R.carrier, " +
			"    polynomial_mul(polynomial_mul(«1−Tᵈ»(d), «1−cᵈTᵈ»), a)) ∧ " +
			"series_simple_pole_one(R, a)",
		Abbrev: Abbrev{
			{Name: "power", Text: "λn:num. monoid_pow(R.mul, R.one, c, n)"},
			{Name: "1−cᵈTᵈ", Text: "basis_vector(0) - «power»(d) • basis_vector(d)"},
		},
	}), func(ctx *Script, headline string) *GoalStackNode {
		simplePoleCore := ctx.Lemma(integral_domain.IntegralDomainOn.Statement(Statement{
			Binders: "∀r C:A. ∀b:(num → A). ∀M:num.",
			Hypotheses: []string{
				"r ∈ R.carrier",
				"∀n:num. b(n) ∈ R.carrier",
				"r ≠ R.one",
				"C ≠ R.zero",
				"∀j:num. M ≤ j ⇒ polynomial_mul(basis_vector(0) - r • basis_vector(1), b, j) = C",
			},
			Conclusion: "polynomial_over(R.carrier, " +
				"    polynomial_mul(polynomial_mul(«1−T», basis_vector(0) - r • basis_vector(1)), b)) ∧ " +
				"series_simple_pole_one(R, b)",
		}), func(
			arg *Argument,
			domain integral_domain.IntegralDomainFact[on.R],
			r *Member[A, on.R],
			C *Expr[A],
			b *Arrow[Nat, A],
			M *Expr[Nat],
			coefficients, notOne, nonzero, tail Fact,
		) {
			ring := integral_domain.Ring.Read(domain)
			one := arg.MemberOf[on.R](arg.TermAs[A]("R.one"), comm_ring.OneIn.Read(ring))
			first := arg.TermAs[Nat]("1")
			oneMinusT := arg.TermAs[Fun[Nat, A]]("«1−T»")
			linear := arg.TermAs[Fun[Nat, A]]("basis_vector(0) - r • basis_vector(1)")
			variable := arg.Have(
				"T is a polynomial over R, so every coefficient of it lies there",
				"∀i:num. basis_vector(1, i) ∈ R.carrier",
				By(polynomial.BasisVectorOver.Read(ring).At(first), polynomial.PolynomialOverDef))
			factors := arg.Have(
				"1 − T, the binomial 1 − 1·T, and 1 − r·T are polynomials over R, 1 − r·T starting with one",
				"polynomial_over(R.carrier, «1−T») ∧ "+
					"polynomial_over(R.carrier, basis_vector(0) - r • basis_vector(1)) ∧ "+
					"(basis_vector(0) - r • basis_vector(1))(0) = R.one",
				By(
					one,
					r,
					variable,
					vec_space.SmulOneOn.Read(ring).At(arg.TermAs[Fun[Nat, A]]("basis_vector(1)")),
					At(Read(polynomial.BinomialOver, ring), one, first),
					At(Read(polynomial.BinomialOver, ring), r, first)))
			factorCoefficients := arg.Have(
				"so their coefficients lie in R",
				"∀i:num. «1−T»(i) ∈ R.carrier ∧ (basis_vector(0) - r • basis_vector(1))(i) ∈ R.carrier",
				By(factors, polynomial.PolynomialOverDef))
			productIn := arg.Have(
				"so do those of (1 − r·T)·b",
				"∀n:num. polynomial_mul(basis_vector(0) - r • basis_vector(1), b, n) ∈ R.carrier",
				By(factorCoefficients, coefficients, polynomial.SeriesMulIn.Read(ring)))
			numerator := arg.Have(
				"(1 − r·T)·b is eventually C, so 1 − T times it is a polynomial with value C at one",
				"polynomial_over(R.carrier, "+
					"    polynomial_mul(«1−T», polynomial_mul(basis_vector(0) - r • basis_vector(1), b))) ∧ "+
					"polynomial_eval( "+
					"    polynomial_mul(«1−T», polynomial_mul(basis_vector(0) - r • basis_vector(1), b)), R.one) = "+
					"C",
				By(
					tail,
					productIn,
					EventuallyConstantDifference.Read(ring).At(
						arg.TermAs[Fun[Nat, A]]("polynomial_mul(basis_vector(0) - r • basis_vector(1), b)"), C, M)))
			regroup := arg.Have(
				"which is (1 − T)(1 − r·T)·b",
				"polynomial_mul(polynomial_mul(«1−T», basis_vector(0) - r • basis_vector(1)), b) = "+
					"polynomial_mul(«1−T», polynomial_mul(basis_vector(0) - r • basis_vector(1), b))",
				By(
					factorCoefficients,
					coefficients,
					polynomial.PolynomialMulAssoc.Read(ring).At(oneMinusT, linear, b)))
			value := arg.Have(
				"1 − r·T takes at one the value 1 − r, which is not zero",
				"polynomial_eval(basis_vector(0) - r • basis_vector(1), R.one) ≠ R.zero",
				ByArith(ring, r, notOne, polynomial_evaluation.BinomialValue.Read(ring).At(r, one, first)))
			arg.Show(
				"(1 − T)(1 − r·T)·b is a polynomial, and with 1 − r·T it witnesses the simple pole",
				SplitConj(
					Case(
						"the cleared series is the polynomial (1 − T)·(1 − r·T)·b",
						By(numerator, regroup)),
					Case(
						"(1 − T)·(1 − r·T)·b and 1 − r·T witness the simple pole",
						Derive(func(arg *Argument) {
							arg.Do(Simp(Fwd(SeriesSimplePoleDef)))
							arg.Take(arg.TermAs[Fun[Nat, A]](
								"polynomial_mul(«1−T», polynomial_mul(basis_vector(0) - r • basis_vector(1), b))"))
							arg.Take(linear)
							arg.Show(
								"the witnesses are polynomials with the required values",
								By(nonzero, numerator, regroup, factors, value, integral_domain.OneNotZero.Read(domain)))
						}))))
		})

		return ctx.Theorem(headline, func(
			arg *Argument,
			domain integral_domain.IntegralDomainFact[on.R],
			c, h *Member[A, on.R],
			g, d *Expr[Nat],
			a *Arrow[Nat, A],
			characteristicZero, coefficients, hNonzero, ratioNotOne, positive, sparse, eventually Fact,
		) {
			ring := integral_domain.Ring.Read(domain)
			multiplicative := comm_ring.MulMonoidOn.Read(ring)
			R := arg.TermAs[RingOps[A]]("R")
			one := arg.MemberOf[on.R](arg.TermAs[A]("R.one"), comm_ring.OneIn.Read(ring))
			first := arg.TermAs[Nat]("1")
			ratio := comm_monoid.PowIn.Read(multiplicative).At(c, d)
			_, tail := arg.UnpackAs[Nat](eventually, "N")
			B, Bdef := arg.LetAs[Fun[Nat, A]]("B", "λj:num. a(d * j)")
			_, Udef := arg.LetAs[Fun[Nat, A]](
				"U", "polynomial_mul(basis_vector(0) - «power»(d) • basis_vector(1), B)")
			bound := arg.TermAs[Nat]("suc(N + g)")
			oneMinusT := arg.TermAs[Fun[Nat, A]]("«1−T»")
			linear := arg.TermAs[Fun[Nat, A]]("basis_vector(0) - «power»(d) • basis_vector(1)")
			expanded := arg.Have(
				"a is B with Tᵈ substituted for T",
				"a = series_substitute(R, B, d)",
				Derive(func(arg *Argument) {
					arg.Do(Funext())
					n := arg.FixAs[Nat]("n")
					arg.Cases(arg.TermAs[Bool]("∃j:num. d * j = n"))
					arg.When(
						"at a multiple d·j both are a(d·j)",
						func(arg *Argument, multiple Fact) {
							j, index := arg.UnpackAs[Nat](multiple, "j")
							arg.Show(
								"substitution puts B(j), which is a(d·j), at the index d·j",
								Simp(Rev(index)),
								By(Normalized, positive, Bdef, SeriesSubstituteAtMultiple.At(R, B, d, j)))
						})
					arg.Otherwise(
						"off the multiples of d both vanish",
						func(arg *Argument, absent Fact) {
							arg.Show(
								"n is no multiple of d, where a is zero, and the substituted series is zero there",
								By(absent, sparse.At(n), SeriesSubstituteOffMultiples.At(R, B, d, n)))
						})
				}))
			bIn := arg.Have(
				"the coefficients of B are coefficients of a, so lie in R",
				"∀j:num. B(j) ∈ R.carrier",
				Bdef.Rw(),
				By(coefficients))
			variable := arg.Have(
				"T is a polynomial over R, so every coefficient of it lies there",
				"∀i:num. basis_vector(1, i) ∈ R.carrier",
				By(polynomial.BasisVectorOver.Read(ring).At(first), polynomial.PolynomialOverDef))
			factors := arg.Have(
				"1 − T, the binomial 1 − 1·T, and 1 − cᵈT are polynomials over R",
				"polynomial_over(R.carrier, «1−T») ∧ "+
					"polynomial_over(R.carrier, basis_vector(0) - «power»(d) • basis_vector(1))",
				By(
					one,
					ratio,
					variable,
					vec_space.SmulOneOn.Read(ring).At(arg.TermAs[Fun[Nat, A]]("basis_vector(1)")),
					At(Read(polynomial.BinomialOver, ring), one, first),
					At(Read(polynomial.BinomialOver, ring), ratio, first)))
			factorCoefficients := arg.Have(
				"so their coefficients lie in R",
				"∀i:num. «1−T»(i) ∈ R.carrier ∧ (basis_vector(0) - «power»(d) • basis_vector(1))(i) ∈ R.carrier",
				By(factors, polynomial.PolynomialOverDef))
			uIn := arg.Have(
				"so do those of U",
				"∀n:num. U(n) ∈ R.carrier",
				Udef.Rw(),
				By(factorCoefficients, bIn, polynomial.SeriesMulIn.Read(ring)))
			scaled := arg.Have(
				"past suc(N + g), (c − 1)·U(j) is h·(cᵈ − 1): the "+
					"tail at j and at j − 1, whose exponents differ by d",
				"∀j:num. suc(N + g) ≤ j ⇒ (c - R.one) * U(j) = h * («power»(d) - R.one)",
				Derive(func(arg *Argument) {
					j := arg.FixAs[Nat]("j")
					later := arg.Assume()
					previous := arg.TermAs[Nat]("j - 1")
					indices := arg.Have(
						"d·j is d·(j − 1) + d, j and j − 1 are past N, and g ≤ d·(j − 1): "+
							"the g in the bound suc(N + g) keeps d·(j − 1) + 1 − g exact in ℕ",
						"1 ≤ j ∧ d * j = d * (j - 1) + d ∧ N ≤ j ∧ N ≤ j - 1 ∧ g ≤ d * (j - 1)",
						ByArith(
							positive,
							later,
							nat_order.LessEqSelfMul.At(d, j),
							nat_order.LessEqSelfMul.At(previous, d),
							nat_monus.LeftSubDistrib.At(d, j, first)))
					exponent := arg.Have(
						"so the exponent at j is the exponent at j − 1 plus d",
						"d * j + 1 - g = d * (j - 1) + 1 - g + d",
						ByArith(indices))
					earlierPower := comm_monoid.PowIn.Read(multiplicative).At(c, arg.TermAs[Nat]("d * (j - 1) + 1 - g"))
					current := arg.Have(
						"the tail at j, its power split as c to the exponent at j − 1 times cᵈ",
						"(c - R.one) * B(j) = h * («power»(d * (j - 1) + 1 - g) * «power»(d) - R.one)",
						Bdef.Rw(),
						By(
							indices,
							exponent,
							tail.At(j),
							comm_monoid.PowAddOn.Read(multiplicative).At(
								c, arg.TermAs[Nat]("d * (j - 1) + 1 - g"), d)))
					earlier := arg.Have(
						"the tail at j − 1",
						"(c - R.one) * B(j - 1) = h * («power»(d * (j - 1) + 1 - g) - R.one)",
						Bdef.Rw(),
						By(indices, tail.At(previous)))
					convolution := arg.Have(
						"(1 − cᵈT)·B at j is B(j) less cᵈ·B(j − 1)",
						"U(j) = B(j) + -(«power»(d) * B(j - 1))",
						Udef.Rw(),
						By(indices, bIn, polynomial.BinomialConvolution.Read(ring).At(ratio, first, j, B)))
					arg.Show(
						"the geometric terms cancel in the scaled difference",
						ByArith(
							ring,
							c,
							h,
							ratio,
							earlierPower,
							bIn.At(j),
							bIn.At(previous),
							uIn.At(j),
							convolution,
							Scaled(c, convolution),
							current,
							Scaled(ratio, earlier)))
				}))
			cMinusOne := comm_ring.SubIn.Read(ring).At(c, one)
			notOne := arg.Have(
				"c is not one, for 1ᵈ is one and cᵈ is not",
				"c ≠ R.one",
				By(Normalized, ratioNotOne, comm_monoid.IdentityPowOn.Read(multiplicative).At(d)))
			cMinusOneNonzero := arg.Have(
				"so c − 1 is not zero",
				"c - R.one ≠ R.zero",
				ByArith(ring, c, notOne))
			limit := arg.MemberOf[on.R](arg.TermAs[A]("U(suc(N + g))"), uIn.At(bound))
			atBound := arg.Have(
				"in particular at the bound itself",
				"(c - R.one) * U(suc(N + g)) = h * («power»(d) - R.one)",
				By(nat_order.LessEqRefl.At(bound), scaled.At(bound)))
			constant := arg.Have(
				"so U is constant past suc(N + g): c − 1 cancels from (c − 1)·U(j) = (c − 1)·U(suc(N + g))",
				"∀j:num. suc(N + g) ≤ j ⇒ U(j) = U(suc(N + g))",
				Derive(func(arg *Argument) {
					j := arg.FixAs[Nat]("j")
					later := arg.Assume()
					value := arg.MemberOf[on.R](arg.TermAs[A]("U(j)"), uIn.At(j))
					arg.Show(
						"both products are h·(cᵈ − 1)",
						By(
							later,
							cMinusOneNonzero,
							scaled.At(j),
							atBound,
							integral_domain.MulCancelLeft.Read(domain).At(cMinusOne, value, limit)))
				}))
			ratioMinusOne := comm_ring.SubIn.Read(ring).At(ratio, one)
			nonzero := arg.Have(
				"that constant is not zero: c − 1 times it is h·(cᵈ − 1), a product of nonzero factors in a domain",
				"U(suc(N + g)) ≠ R.zero",
				Derive(func(arg *Argument) {
					vanishing := arg.SupposeNot()
					product := arg.Have(
						"then h·(cᵈ − 1) is (c − 1)·0, which is zero",
						"h * («power»(d) - R.one) = R.zero",
						ByArith(ring, c, h, ratio, limit, vanishing, atBound))
					ratioMinusOneNonzero := arg.Have(
						"cᵈ − 1 is not zero",
						"«power»(d) - R.one ≠ R.zero",
						ByArith(ring, ratio, ratioNotOne))
					arg.Show(
						"but neither h nor cᵈ − 1 is zero",
						By(
							product,
							hNonzero,
							ratioMinusOneNonzero,
							integral_domain.NoZeroDivisors.Read(domain).At(h, ratioMinusOne)))
				}))
			compressedPole := arg.Have(
				"so (1 − T)(1 − cᵈT)·B is a polynomial and B has a simple pole at one",
				"polynomial_over(R.carrier, "+
					"    polynomial_mul(polynomial_mul(«1−T», basis_vector(0) - «power»(d) • basis_vector(1)), B)) ∧ "+
					"series_simple_pole_one(R, B)",
				By(
					domain,
					ratio,
					bIn,
					ratioNotOne,
					nonzero,
					constant,
					Udef,
					At(simplePoleCore, R, ratio, limit, B, bound)))
			substitutedFactors := arg.Have(
				"substituting Tᵈ takes 1 − T to 1 − Tᵈ, and 1 − cᵈT to 1 − cᵈTᵈ",
				"series_substitute(R, «1−T», d) = «1−Tᵈ»(d) ∧ "+
					"series_substitute(R, basis_vector(0) - «power»(d) • basis_vector(1), d) = «1−cᵈTᵈ»",
				By(
					positive,
					SeriesSubstituteLinearFactor.Read(ring).At(d),
					SeriesSubstituteBinomial.Read(ring).At(ratio, d)))
			factorProduct := arg.TermAs[Fun[Nat, A]](
				"polynomial_mul(«1−T», basis_vector(0) - «power»(d) • basis_vector(1))")
			productIn := arg.Have(
				"the coefficients of (1 − T)(1 − cᵈT) lie in R",
				"∀n:num. polynomial_mul(«1−T», basis_vector(0) - «power»(d) • basis_vector(1), n) ∈ R.carrier",
				By(factorCoefficients, polynomial.SeriesMulIn.Read(ring)))
			clearedB := arg.TermAs[Fun[Nat, A]](
				"polynomial_mul(polynomial_mul(«1−T», basis_vector(0) - «power»(d) • basis_vector(1)), B)")
			cleared := arg.Have(
				"substitution is multiplicative, so it carries (1 − T)(1 − cᵈT)·B to (1 − Tᵈ)(1 − cᵈTᵈ)·a",
				"polynomial_mul(polynomial_mul(«1−Tᵈ»(d), «1−cᵈTᵈ»), a) = "+
					"series_substitute(R, "+
					"    polynomial_mul(polynomial_mul(«1−T», basis_vector(0) - «power»(d) • basis_vector(1)), B), "+
					"    d)",
				By(
					positive,
					expanded,
					substitutedFactors,
					factorCoefficients,
					productIn,
					bIn,
					SeriesSubstituteMul.Read(ring).At(factorProduct, B, d),
					SeriesSubstituteMul.Read(ring).At(oneMinusT, linear, d)))
			arg.Show(
				"the cleared series is a polynomial, and a has a simple pole at one",
				SplitConj(
					Case(
						"substituting Tᵈ into a polynomial gives a polynomial",
						By(positive, cleared, compressedPole, SeriesSubstitutePolynomial.Read(ring).At(clearedB, d))),
					Case(
						"and keeps the simple pole at one",
						By(
							Normalized,
							characteristicZero,
							positive,
							bIn,
							expanded,
							compressedPole,
							SimplePoleSubstitute.Read(domain).At(B, d)))))
		})
	}),
})}
