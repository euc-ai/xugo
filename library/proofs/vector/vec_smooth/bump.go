// bump.go — a smooth step on the line and functions that are 1 on one ball
// and 0 outside a larger one, all smooth. They are built from one function
// of one variable, 0 up to 0 and e^(−1/t) after, which has derivatives of
// every order although it is not analytic at 0.

package vec_smooth

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/peano"
	"github.com/euc-ai/xugo/library/proofs/real/real_derivative"
	"github.com/euc-ai/xugo/library/proofs/real/real_exp_log"
	"github.com/euc-ai/xugo/library/proofs/real/real_polynomial"
	"github.com/euc-ai/xugo/library/proofs/real/real_sgn_abs"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean_topology"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
)

// FlatFunctionSmooth — the function 0 for t ≤ 0 and e^(−1/t) for t > 0
// has derivatives of every order on ℝ.
//
// Every derivative has the same shape: «flat»(p) is t ↦ p(1/t)·e^(−1/t) for
// t > 0 and 0 otherwise, p a polynomial, and the flat function itself is
// «flat»(1). Away from 0 the product and chain rules give «flat»(p) the
// derivative «flat»(q) with q(u) = u²·(p(u) − p′(u)), polynomial again. At 0
// the function is flat to second order: e^u outgrows u²·p(u), so
// |«flat»(p)(x)| ≤ K·x², and a function within K·x² of 0 has the derivative 0
// there. Iterating u ↦ u²·(p(u) − p′(u)) from 1 gives the tower.
var FlatFunctionSmooth = flatFunctionSmoothThm{family.Add(registry.ProofEntry{
	Name: "FlatFunctionSmooth",
	Key:  "prop_2158d33a65baffc5",
	Reading: "Only D(0) is fixed: D is any sequence of successive derivatives, which " +
		"derivatives being unique makes D(k) the k-th derivative of the flat function. " +
		"That function is the standard example of one that is smooth and not analytic.",
	Build: family.Sections(Statement{
		Conclusion: "∃D:(num → real → real). " +
			"    D(0) = (λt:real. COND(&0 < t, exp(-(&1 / t)), &0)) ∧ " +
			"    ∀k:num. ∀t:real. real_derivative_at(D(k), t, D(k + 1)(t))",
		Abbrev: Abbrev{
			{Name: "flat", Text: "λp:(real → real). λx:real. COND(&0 < x, p(&1 / x) * exp(-(&1 / x)), &0)"},
		},
	},
		func(ctx *Script, headline string) *GoalStackNode {
			// At t > 0, x ↦ p(1/x)·e^(−1/x) by the quotient, chain and product rules.
			awayFromZero := ctx.Lemma(Statement{
				Binders: "∀p p':(real → real). ∀t:real.",
				Hypotheses: []string{
					"∀x:real. real_derivative_at(p, x, p'(x))",
					"&0 < t",
				},
				Conclusion: "real_derivative_at(λx:real. p(&1 / x) * exp(-(&1 / x)), " +
					"    t, " +
					"    &1 / t * (&1 / t) * (p(&1 / t) - p'(&1 / t)) * exp(-(&1 / t)))",
			},
				func(a *Argument, p, pPrime *Arrow[Real, Real], t *Expr[Real], slope, positive Fact) {
					zero := a.TermAs[Real]("&0")
					one := a.TermAs[Real]("&1")
					reciprocal := a.TermAs[Fun[Real, Real]]("λx:real. &1 / x")
					negReciprocal := a.TermAs[Fun[Real, Real]]("λx:real. -(&1 / x)")
					exponential := a.TermAs[Fun[Real, Real]]("real_exp")
					inverseSquare := a.TermAs[Real]("&1 / t * (&1 / t)")
					negInverseSquare := a.TermAs[Real]("-(&1 / t * (&1 / t))")
					recipSlope := a.Have(
						"x ↦ 1/x has the derivative −1/t² at t, by the quotient rule",
						"real_derivative_at(λx:real. &1 / x, t, -(&1 / t * (&1 / t)))",
						ByArith(
							positive,
							real_derivative.DerivativeDiv.At(
								a.TermAs[Fun[Real, Real]]("λx:real. &1"), a.TermAs[Fun[Real, Real]]("λx:real. x"), t, zero, one),
							real_derivative.DerivativeConst.At(one, t),
							real_derivative.DerivativeId.At(t)))
					inner := a.Have(
						"so x ↦ p(1/x) has the derivative p′(1/t)·(−1/t²), by the chain rule",
						"real_derivative_at(λx:real. p(&1 / x), t, p'(&1 / t) * -(&1 / t * (&1 / t)))",
						By(
							slope.At(a.TermAs[Real]("&1 / t")),
							recipSlope,
							real_derivative.DerivativeChain.At(
								p, reciprocal, t, a.TermAs[Real]("p'(&1 / t)"), negInverseSquare),
							functions.ComposeApply.At(p, reciprocal)))
					negRecipSlope := a.Have(
						"x ↦ −1/x has the derivative 1/t²",
						"real_derivative_at(λx:real. -(&1 / x), t, &1 / t * (&1 / t))",
						ByArith(recipSlope, real_derivative.DerivativeNeg.At(reciprocal, t, negInverseSquare)))
					outer := a.Have(
						"so x ↦ e^(−1/x) has the derivative e^(−1/t)/t², by the chain rule",
						"real_derivative_at(λx:real. exp(-(&1 / x)), t, exp(-(&1 / t)) * (&1 / t * (&1 / t)))",
						By(
							negRecipSlope,
							real_exp_log.ExpDerivative.At(a.TermAs[Real]("-(&1 / t)")),
							real_derivative.DerivativeChain.At(
								exponential, negReciprocal, t, a.TermAs[Real]("exp(-(&1 / t))"), inverseSquare),
							functions.ComposeApply.At(exponential, negReciprocal)))
					a.Show(
						"the product rule joins them, and the value regroups as (1/t)²·(p(1/t) − p′(1/t))·e^(−1/t)",
						ByArith(
							inner,
							outer,
							real_derivative.DerivativeMul.At(
								a.TermAs[Fun[Real, Real]]("λx:real. p(&1 / x)"),
								a.TermAs[Fun[Real, Real]]("λx:real. exp(-(&1 / x))"),
								t,
								a.TermAs[Real]("p'(&1 / t) * -(&1 / t * (&1 / t))"),
								a.TermAs[Real]("exp(-(&1 / t)) * (&1 / t * (&1 / t))"))))
				})

			// At 0: e^u outgrows u²·p(u), so «flat»(p) vanishes to second order.
			flatAtZero := ctx.Lemma(Statement{
				Binders: "∀p:(real → real).",
				Hypotheses: []string{
					"polynomial_function(p)",
				},
				Conclusion: "∃K:real. ∀x:real. |«flat»(p, x)| ≤ K * x ^ 2",
			},
				func(a *Argument, p *Arrow[Real, Real], polynomial Fact) {
					weighted := a.Have(
						"u ↦ u²·p(u) is a polynomial",
						"polynomial_function(λu:real. u * u * p(u))",
						By(polynomial, real_polynomial.Mul, real_polynomial.Id))
					C, bound := a.ObtainAs[Real](
						"e^u outgrows it: |u²·p(u)| ≤ C·e^u for u ≥ 0, for some C",
						"∃C:real. ∀u:real. &0 ≤ u ⇒ |u * u * p(u)| ≤ C * exp(u)",
						ByArith(
							weighted,
							real_exp_log.ExpDominatesPolynomial.At(
								a.TermAs[Fun[Real, Real]]("λu:real. u * u * p(u)"), a.TermAs[Real]("&1"))))
					nonneg := a.Have(
						"C ≥ 0, the bound read at u = 0",
						"&0 ≤ C",
						ByArith(bound.At(a.TermAs[Real]("&0")), real_exp_log.ExpZero))
					a.Take(C)
					x := a.FixAs[Real]("x")
					a.Cases(a.Term("&0 < x"))
					a.Otherwise(
						"for x ≤ 0 the function is 0",
						func(b *Argument, notPositive Fact) {
							b.Show(
								"and 0 ≤ C·x²",
								ByArith(notPositive, nonneg))
						})
					a.When(
						"for x > 0 it is the bound at u = 1/x, multiplied by x²·e^(−1/x)",
						func(b *Argument, positive Fact) {
							reciprocal := b.TermAs[Real]("&1 / x")
							negReciprocal := b.TermAs[Real]("-(&1 / x)")
							split := b.Have(
								"|p(1/x)·e^(−1/x)| is |(1/x)²·p(1/x)| times x²·e^(−1/x)",
								"|p(&1 / x) * exp(-(&1 / x))| = |&1 / x * (&1 / x) * p(&1 / x)| * (x * x * exp(-(&1 / x)))",
								ByArith(
									positive,
									real_exp_log.ExpPositive.At(negReciprocal),
									real_sgn_abs.AbsFixedIffNonneg.At(x),
									real_sgn_abs.AbsFixedIffNonneg.At(b.TermAs[Real]("exp(-(&1 / x))"))))
							scaled := b.Have(
								"the bound at u = 1/x, times the positive x²·e^(−1/x)",
								"|&1 / x * (&1 / x) * p(&1 / x)| * (x * x * exp(-(&1 / x))) ≤ "+
									"C * exp(&1 / x) * (x * x * exp(-(&1 / x)))",
								ByArith(bound.At(reciprocal), positive, real_exp_log.ExpPositive.At(negReciprocal)))
							cancel := b.Have(
								"e^(1/x)·e^(−1/x) = 1",
								"exp(&1 / x) * exp(-(&1 / x)) = &1",
								Simp(Fwd(real_exp_log.ExpNeg)),
								ByArith(real_exp_log.ExpPositive.At(reciprocal)))
							b.Show(
								"so |p(1/x)·e^(−1/x)| ≤ C·x²",
								ByArith(split, scaled, Scaled(b.TermAs[Real]("C * (x * x)"), cancel), positive))
						})
				})

			// The derivative of «flat»(p) is «flat»(q), q(u) = u²·(p(u) − p′(u)): near
			// t ≠ 0 the function is p(1/x)·e^(−1/x) or 0, and at 0 it is flat.
			derivativeFormula := ctx.Lemma(Statement{
				Binders: "∀p p':(real → real). ∀t:real.",
				Hypotheses: []string{
					"polynomial_function(p)",
					"∀x:real. real_derivative_at(p, x, p'(x))",
				},
				Conclusion: "real_derivative_at(«flat»(p), t, «flat»(λu:real. u * u * (p(u) - p'(u)), t))",
			},
				func(a *Argument, p, pPrime *Arrow[Real, Real], t *Expr[Real], polynomial, slope Fact) {
					zero := a.TermAs[Real]("&0")
					flatP := a.TermAs[Fun[Real, Real]]("«flat»(p)")
					a.Cases(a.Term("&0 < t"))
					a.When(
						"for t > 0, near t the function is x ↦ p(1/x)·e^(−1/x)",
						func(b *Argument, positive Fact) {
							near := b.Have(
								"the ball of radius t about t lies in the positive reals",
								"∀x:real. |x - t| < t ⇒ «flat»(p, x) = p(&1 / x) * exp(-(&1 / x))",
								ByArith())
							b.Show(
								"a derivative sees the function only near the point",
								By(
									near,
									slope,
									positive,
									At(awayFromZero, p, pPrime, t),
									real_derivative.DerivativeLocal.At(
										flatP,
										b.TermAs[Fun[Real, Real]]("λx:real. p(&1 / x) * exp(-(&1 / x))"),
										t,
										t,
										b.TermAs[Real]("&1 / t * (&1 / t) * (p(&1 / t) - p'(&1 / t)) * exp(-(&1 / t))"))))
						})
					a.Otherwise(
						"for t ≤ 0",
						func(b *Argument, notPositive Fact) {
							b.Cases(b.Term("t < &0"))
							b.When(
								"for t < 0, near t the function is 0",
								func(c *Argument, negative Fact) {
									vanish := c.Have(
										"the ball of radius −t about t lies in the negative reals",
										"∀x:real. |x - t| < -t ⇒ «flat»(p, x) = &0",
										ByArith())
									c.Show(
										"so it has the derivative 0 at t, as the constant 0 does",
										ByArith(
											vanish,
											negative,
											real_derivative.DerivativeConst.At(zero, t),
											real_derivative.DerivativeLocal.At(
												flatP, c.TermAs[Fun[Real, Real]]("λx:real. &0"), t, c.TermAs[Real]("-t"), zero)))
								})
							b.Otherwise(
								"at t = 0 the function is flat to second order",
								func(c *Argument, notNegative Fact) {
									K, bound := c.UnpackAs[Real](GroupPremises(polynomial, At(flatAtZero, p)), "K")
									remainder := c.Have(
										"so the remainder at 0 is at most K·h²",
										"∀h:real. |h| < &1 ⇒ |«flat»(p, t + h) - «flat»(p, t) - &0 * h| ≤ K * h ^ 2",
										c.ForEach(func(h *Expr[Real]) Action {
											return ByArith(bound.At(h), notPositive, notNegative)
										}))
									c.Show(
										"a remainder within K·h² makes 0 the derivative",
										By(
											notPositive,
											remainder,
											real_derivative.DerivativeFromQuadraticRemainder.At(
												flatP, t, zero, K, c.TermAs[Real]("&1"))))
								})
						})
				})

			return ctx.Theorem(headline, func(a *Argument) {
				_, derivative := a.ObtainAs[Fun[Fun[Real, Real], Fun[Real, Real]]](
					"choose for every polynomial p a polynomial derivative d(p)",
					"∃d:(real → real) → real → real. ∀p:(real → real). "+
						"    polynomial_function(p) ⇒ "+
						"    polynomial_function(d(p)) ∧ ∀x:real. real_derivative_at(p, x, d(p, x))",
					By(real_derivative.DerivativePolynomial))
				_, recursion := a.ObtainAs[Fun[Nat, Fun[Real, Real]]](
					"define the polynomials P(0) = 1 and P(n + 1)(u) = u²·(P(n)(u) − d(P(n))(u))",
					"∃P:num → real → real. "+
						"    P(0) = (λu:real. &1) ∧ ∀n:num. P(suc(n)) = (λu:real. u * u * (P(n, u) - d(P(n), u)))",
					By(peano.Recursion.At(
						a.TermAs[Fun2[Fun[Real, Real], Nat, Fun[Real, Real]]](
							"λQ:real → real. λn:num. λu:real. u * u * (Q(u) - d(Q, u))"),
						a.TermAs[Fun[Real, Real]]("λu:real. &1"))))
				steps := a.Conjuncts(
					recursion,
					"P(0) is the constant 1",
					"each P(n + 1) is built from P(n)")
				start, step := steps[0], steps[1]
				polynomials := a.Have(
					"every P(k) is a polynomial",
					"∀k:num. polynomial_function(P(k))",
					Derive(func(b *Argument) {
						k := b.Binder("k")
						b.Induct(k)
						b.Base(
							"P(0) is a constant",
							start.Rw(),
							Cite(real_polynomial.Const))
						b.Step(
							"u²·(P(k)(u) − d(P(k))(u)) is a polynomial when P(k) is",
							func(c *Argument, ih Fact) {
								c.Do(step.At(k).Rw())
								c.Show(
									"by the closure laws",
									By(
										ih,
										derivative.At(c.TermAs[Fun[Real, Real]]("P(k)")),
										real_polynomial.Mul,
										real_polynomial.Sub,
										real_polynomial.Id))
							})
					}))
				first := a.Have(
					"«flat»(P(0)) is the flat function itself",
					"«flat»(P(0)) = (λt:real. COND(&0 < t, exp(-(&1 / t)), &0))",
					start.Rw(),
					ByArith())
				tower := a.Have(
					"each «flat»(P(k)) has the derivative «flat»(P(k + 1))",
					"∀k:num. ∀t:real. real_derivative_at(«flat»(P(k)), t, «flat»(P(k + 1), t))",
					Derive(func(b *Argument) {
						k := b.FixAs[Nat]("k")
						t := b.FixAs[Real]("t")
						next := b.Have(
							"P(k + 1) is u²·(P(k)(u) − d(P(k))(u))",
							"P(k + 1) = (λu:real. u * u * (P(k, u) - d(P(k), u)))",
							ByArith(step.At(k)))
						b.Do(next.Rw())
						Pk := b.TermAs[Fun[Real, Real]]("P(k)")
						b.Show(
							"by the derivative formula at P(k)",
							By(
								polynomials.At(k),
								derivative.At(Pk),
								At(derivativeFormula, Pk, b.TermAs[Fun[Real, Real]]("d(P(k))"), t)))
					}))
				a.Take(a.TermAs[Fun[Nat, Fun[Real, Real]]]("λk:num. «flat»(P(k))"))
				a.Show(
					"so D(k) = «flat»(P(k)) is the tower",
					By(first, tower))
			})
		}),
})}

// SmoothStep — a smooth step on the line: a function of one real variable
// that is 1 up to a, 0 from b and between 0 and 1, whose composite with
// every smooth function on an open set of ℝⁿ is smooth.
//
// With e = D(0) the flat function and D its tower of derivatives, ρ(t) =
// e(b − t)/(e(b − t) + e(t − a)). The denominator has no zero: e(b − t) is
// positive where t < b, and e(t − a) where t ≥ b, b being above a. So for g
// smooth on U, ρ ∘ g is e(b − g) times the reciprocal of e(b − g) + e(g − a),
// each factor smooth by the one-variable composite, the sum and the
// reciprocal. Up to a the second term vanishes and ρ is 1; from b the
// first does and ρ is 0.
var SmoothStep = smoothStepThm{family.Add(registry.ProofEntry{
	Name: "SmoothStep",
	Key:  "prop_742ff317e025e939",
	Reading: "Smoothness on the line is stated by what composing does: ρ ∘ g is smooth " +
		"wherever g is, on an open set of any ℝⁿ; at n = 1 with g the coordinate it is ρ's " +
		"own smoothness. a < b is load-bearing, the two constant pieces meeting otherwise.",
	Build: family.Theorem(Statement{
		Binders: "∀a b:real.",
		Hypotheses: []string{
			"a < b",
		},
		Conclusion: "∃ρ:(real → real). " +
			"    (∀n:num. ∀U:set(num → real). ∀g:((num → real) → real). " +
			"        U ∈ euclidean_topology(n) ∧ vec_smooth_on⟨n⟩(U, g) ⇒ " +
			"        vec_smooth_on⟨n⟩(U, λx:(num → real). ρ(g(x)))) ∧ " +
			"    (∀t:real. &0 ≤ ρ(t) ∧ ρ(t) ≤ &1) ∧ " +
			"    (∀t:real. t ≤ a ⇒ ρ(t) = &1) ∧ " +
			"    ∀t:real. b ≤ t ⇒ ρ(t) = &0",
	},
		func(arg *Argument, a, b *Expr[Real], below Fact) {
			D, flat := arg.UnpackAs[Fun2[Nat, Real, Real]](FlatFunctionSmooth, "D")
			_, eDef := arg.LetAs[Fun[Real, Real]]("e", "D(0)")
			parts := arg.Conjuncts(
				flat,
				"e is the flat function",
				"each D(k + 1) is the derivative of D(k)")
			flatFunction, tower := parts[0], parts[1]
			signs := arg.Have(
				"e is nonnegative, positive after 0 and 0 up to 0",
				"∀u:real. &0 ≤ e(u) ∧ (&0 < u ⇒ &0 < e(u)) ∧ (u ≤ &0 ⇒ e(u) = &0)",
				Derive(func(c *Argument) {
					c.FixAs[Real]("u")
					c.Show(
						"e(u) is e^(−1/u) after 0, a positive number, and 0 up to 0",
						ByArith(flatFunction, real_exp_log.ExpPositive.At(c.TermAs[Real]("-(&1 / u)"))))
				}))
			nonzero := arg.Have(
				"the denominator has no zero: e(b − t) is positive where t < b, e(t − a) where t ≥ b > a",
				"∀t:real. e(b - t) + e(t - a) ≠ &0",
				Derive(func(c *Argument) {
					c.FixAs[Real]("t")
					c.Show(
						"both terms are nonnegative and one of them is positive",
						ByArith(signs.At(c.TermAs[Real]("b - t")), signs.At(c.TermAs[Real]("t - a")), below))
				}))
			rho, rhoDef := arg.LetAs[Fun[Real, Real]]("ρ", "λt:real. e(b - t) / (e(b - t) + e(t - a))")
			bounds := arg.Have(
				"ρ lies between 0 and 1, its numerator lying between 0 and its denominator",
				"∀t:real. &0 ≤ ρ(t) ∧ ρ(t) ≤ &1",
				Derive(func(c *Argument) {
					t := c.FixAs[Real]("t")
					c.Show(
						"both terms of the denominator are nonnegative",
						ByArith(
							rhoDef,
							nonzero.At(t),
							signs.At(c.TermAs[Real]("b - t")),
							signs.At(c.TermAs[Real]("t - a"))))
				}))
			one := arg.Have(
				"up to a the second term vanishes, so ρ is 1",
				"∀t:real. t ≤ a ⇒ ρ(t) = &1",
				Derive(func(c *Argument) {
					c.FixAs[Real]("t")
					low := c.Assume()
					c.Show(
						"e(t − a) = 0, and e(b − t) is positive",
						ByArith(rhoDef, signs.At(c.TermAs[Real]("b - t")), signs.At(c.TermAs[Real]("t - a")), low, below))
				}))
			zero := arg.Have(
				"from b the first term vanishes, so ρ is 0",
				"∀t:real. b ≤ t ⇒ ρ(t) = &0",
				Derive(func(c *Argument) {
					c.FixAs[Real]("t")
					high := c.Assume()
					c.Show(
						"e(b − t) = 0",
						ByArith(rhoDef, signs.At(c.TermAs[Real]("b - t")), high))
				}))
			smooth := arg.Have(
				"ρ composed with a smooth function on an open set of ℝⁿ is smooth",
				Statement{
					Binders: "∀n:num. ∀U:set(num → real). ∀g:((num → real) → real).",
					Hypotheses: []string{
						"U ∈ euclidean_topology(n)",
						"vec_smooth_on⟨n⟩(U, g)",
					},
					Conclusion: "vec_smooth_on⟨n⟩(U, λx:(num → real). ρ(g(x)))",
				},
				Derive(func(c *Argument) {
					n := c.FixAs[Nat]("n")
					U := c.FixAs[Set[Fun[Nat, Real]]]("U")
					g := c.FixAs[Fun[Fun[Nat, Real], Real]]("g")
					given := c.Conjuncts(
						c.Assume(),
						"U is open",
						"g is smooth on U")
					open, smoothG := given[0], given[1]
					lowArgument := c.TermAs[Fun[Fun[Nat, Real], Real]]("λx:(num → real). b - g(x)")
					highArgument := c.TermAs[Fun[Fun[Nat, Real], Real]]("λx:(num → real). g(x) - a")
					arguments := c.Have(
						"x ↦ b − g(x) and x ↦ g(x) − a are smooth, a constant less g and g less a constant",
						"vec_smooth_on⟨n⟩(U, λx:(num → real). b - g(x)) ∧ vec_smooth_on⟨n⟩(U, λx:(num → real). g(x) - a)",
						By(
							open,
							euclidean_topology.OpenSubsetSpace.At(n, U),
							smoothG,
							SmoothConst.At(n, U, b),
							SmoothConst.At(n, U, a),
							SmoothSub.At(n, U, c.TermAs[Fun[Fun[Nat, Real], Real]]("λx:(num → real). b"), g),
							SmoothSub.At(n, U, g, c.TermAs[Fun[Fun[Nat, Real], Real]]("λx:(num → real). a"))))
					everywhere := c.TermAs[Set[Real]]("𝕌")
					terms := c.Have(
						"so are their images under e, which has derivatives of every order on the line",
						"vec_smooth_on⟨n⟩(U, λx:(num → real). e(b - g(x))) ∧ "+
							"vec_smooth_on⟨n⟩(U, λx:(num → real). e(g(x) - a))",
						eDef.Rw(),
						By(
							tower,
							open,
							arguments,
							set_basic.InUniv,
							SmoothComposeReal.At(n, U, everywhere, D, lowArgument),
							SmoothComposeReal.At(n, U, everywhere, D, highArgument)))
					lowTerm := c.TermAs[Fun[Fun[Nat, Real], Real]]("λx:(num → real). e(b - g(x))")
					reciprocalTerm := c.TermAs[Fun[Fun[Nat, Real], Real]](
						"λx:(num → real). &1 / (e(b - g(x)) + e(g(x) - a))")
					reciprocal := c.Have(
						"their sum has no zero, so its reciprocal is smooth",
						"vec_smooth_on⟨n⟩(U, λx:(num → real). &1 / (e(b - g(x)) + e(g(x) - a)))",
						By(
							nonzero,
							open,
							terms,
							SmoothAdd.At(n, U, lowTerm, c.TermAs[Fun[Fun[Nat, Real], Real]]("λx:(num → real). e(g(x) - a)")),
							SmoothReciprocal.At(
								n, U, c.TermAs[Fun[Fun[Nat, Real], Real]]("λx:(num → real). e(b - g(x)) + e(g(x) - a)"))))
					product := c.Have(
						"ρ ∘ g is e(b − g) times that reciprocal",
						"(λx:(num → real). ρ(g(x))) = (λx:(num → real). e(b - g(x)) * (&1 / (e(b - g(x)) + e(g(x) - a))))",
						ByArith(rhoDef))
					c.Show(
						"a product of smooth functions is smooth",
						By(product, open, terms, reciprocal, SmoothMul.At(n, U, lowTerm, reciprocalTerm)))
				}))
			arg.Take(rho)
			arg.Show(
				"ρ is the step",
				By(smooth, bounds, one, zero))
		}),
})}

// BumpFunction — a smooth function on ℝⁿ that is 1 on the closed ball of
// radius r about c, 0 at distance R or more from c, and between 0 and 1:
// the smooth step from r² to R² (SmoothStep) read at q(x) = ‖x − c‖², the
// sum of the squares (x(i) − c(i))², a polynomial in the coordinates and so
// smooth on ℝⁿ.
var BumpFunction = bumpFunctionThm{family.Add(registry.ProofEntry{
	Name: "BumpFunction",
	Key:  "prop_3ab0e4fde453c003",
	Reading: "r < R is load-bearing: a function equal to 1 and to 0 at the same distance is no " +
		"function, and the gap is what the smooth transition fills. At n = 0, ℝ⁰ is {0} and the " +
		"constant 1 serves. c need not be an n-vector: ‖x − c‖_n reads its coordinates below n alone.",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. ∀c:(num → real). ∀r R:real.",
		Hypotheses: []string{
			"&0 < r",
			"r < R",
		},
		Conclusion: "∃φ:((num → real) → real). " +
			"    vec_smooth_on⟨n⟩({u:num → real | vec⟨n⟩(u)}, φ) ∧ " +
			"    (∀x:(num → real). &0 ≤ φ(x) ∧ φ(x) ≤ &1) ∧ " +
			"    (∀x:(num → real). vec⟨n⟩(x) ∧ ‖x - c‖_n ≤ r ⇒ φ(x) = &1) ∧ " +
			"    ∀x:(num → real). vec⟨n⟩(x) ∧ R ≤ ‖x - c‖_n ⇒ φ(x) = &0",
		Abbrev: Abbrev{
			{Name: "q", Text: "λx:(num → real). Σ_{i<n} (x(i) - c(i)) * (x(i) - c(i))"},
		},
	},
		func(a *Argument, n *Expr[Nat], c *Vec[Real, DimN], r, R *Expr[Real], positive, below Fact) {
			radii := a.Have(
				"r² < R², the two radii being positive",
				"r * r < R * R",
				ByArith(positive, below))
			_, step := a.UnpackAs[Fun[Real, Real]](
				GroupPremises(radii, SmoothStep.At(a.TermAs[Real]("r * r"), a.TermAs[Real]("R * R"))),
				"ρ")
			parts := a.Conjuncts(
				step,
				"ρ composed with a smooth function is smooth",
				"ρ lies between 0 and 1",
				"ρ is 1 up to r²",
				"ρ is 0 from R²")
			composite, bounds, one, zero := parts[0], parts[1], parts[2], parts[3]
			space := a.TermAs[Set[Fun[Nat, Real]]]("{u:num → real | vec⟨n⟩(u)}")
			whole := euclidean_topology.EuclideanSpaceOpen.At(n)
			squares := a.Have(
				"each (x(i) − c(i))² is smooth on ℝⁿ",
				"∀i:num. "+
					"    vec_smooth_on⟨n⟩({u:num → real | vec⟨n⟩(u)}, λx:(num → real). (x(i) - c(i)) * (x(i) - c(i)))",
				Derive(func(b *Argument) {
					i := b.FixAs[Nat]("i")
					difference := b.TermAs[Fun[Fun[Nat, Real], Real]]("λx:(num → real). x(i) - c(i)")
					differenceSmooth := b.Have(
						"x ↦ x(i) − c(i) is a coordinate less a constant",
						"vec_smooth_on⟨n⟩({u:num → real | vec⟨n⟩(u)}, λx:(num → real). x(i) - c(i))",
						By(
							whole,
							SmoothCoordinate.At(n, space, i),
							SmoothConst.At(n, space, b.TermAs[Real]("c(i)")),
							SmoothSub.At(
								n,
								space,
								b.TermAs[Fun[Fun[Nat, Real], Real]]("λx:(num → real). x(i)"),
								b.TermAs[Fun[Fun[Nat, Real], Real]]("λx:(num → real). c(i)")),
							set_order.SubsetRefl.At(space)))
					b.Show(
						"and so is its square",
						By(whole, differenceSmooth, SmoothMul.At(n, space, difference, difference)))
				}))
			qSmooth := a.Have(
				"q, their sum over i < n, is smooth on ℝⁿ",
				"vec_smooth_on⟨n⟩({u:num → real | vec⟨n⟩(u)}, «q»)",
				By(
					whole,
					squares,
					SmoothSum.At(
						n,
						space,
						n,
						a.TermAs[Fun2[Nat, Fun[Nat, Real], Real]](
							"λi:num. λx:(num → real). (x(i) - c(i)) * (x(i) - c(i))"))))
			normSquared := a.Have(
				"‖x − c‖² is q(x), the form at x − c being the sum of its squared coordinates",
				"∀x:(num → real). ‖x - c‖_n ^ 2 = «q»(x)",
				Simp(Fwd(euclidean.NormPow2), Fwd(euclidean.DotIsSum), Fwd(vec_space.VecSubDef)),
				Basic())
			inside := a.Have(
				"within r of c, q(x) ≤ r², so ρ(q(x)) = 1",
				"∀x:(num → real). vec⟨n⟩(x) ∧ ‖x - c‖_n ≤ r ⇒ ρ(«q»(x)) = &1",
				Derive(func(b *Argument) {
					x := b.VecFixAs[Real, DimN]("x")
					near := b.Assume()
					b.Show(
						"q(x) is ‖x − c‖², the square of a norm between 0 and r",
						ByArith(
							normSquared.At(x),
							one.At(b.TermAs[Real]("«q»(x)")),
							euclidean.NormNonneg.At(b.VecAs[Real, DimN]("x - c")),
							near))
				}))
			outside := a.Have(
				"from R on, q(x) ≥ R², so ρ(q(x)) = 0",
				"∀x:(num → real). vec⟨n⟩(x) ∧ R ≤ ‖x - c‖_n ⇒ ρ(«q»(x)) = &0",
				Derive(func(b *Argument) {
					x := b.VecFixAs[Real, DimN]("x")
					far := b.Assume()
					b.Show(
						"q(x) is ‖x − c‖², the square of a norm at least R > 0",
						ByArith(normSquared.At(x), zero.At(b.TermAs[Real]("«q»(x)")), positive, below, far))
				}))
			a.Take(a.TermAs[Fun[Fun[Nat, Real], Real]]("λx:(num → real). ρ(«q»(x))"))
			a.Show(
				"φ = ρ ∘ q is the bump",
				By(
					composite.At(n, space, a.TermAs[Fun[Fun[Nat, Real], Real]]("«q»")),
					whole,
					qSmooth,
					bounds,
					inside,
					outside))
		}),
})}
