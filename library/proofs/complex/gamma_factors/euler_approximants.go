// euler_approximants.go — Euler's approximants Γₙ(s) = n!·nˢ/(s(s + 1)…(s + n)):
// the cut-off Euler integral they equal, their bounds, and their limit, the
// gamma integral.

package gamma_factors

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_abs"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_cpow"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_derivative"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_field"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_topology"
	"github.com/euc-ai/xugo/library/proofs/complex/path_integral"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/real/real_derivative"
	"github.com/euc-ai/xugo/library/proofs/real/real_exp_log"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_pow"
	"github.com/euc-ai/xugo/library/proofs/real/real_rpow"
	"github.com/euc-ai/xugo/library/proofs/real/real_topology"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/registry"
)

// CpowWeightIntegrable — on an interval ⟦a, b⟧ to the right of zero, a power
// t^w times a differentiable real weight g is integrable, with its integral
// as value: by complex_derivative.PathDerivativeTimesReal the integrand has a derivative at
// every point of the interval, so its real and imaginary parts are
// continuous there.
var CpowWeightIntegrable = cpowWeightIntegrableThm{family.Add(registry.ProofEntry{
	Name: "CpowWeightIntegrable",
	Key:  "prop_11b6307fe0f38ae5",
	Build: family.Theorem(Statement{
		Binders: "∀w:complex. ∀g g':(real → real). ∀a b:real.",
		Hypotheses: []string{
			"&0 < a",
			"a ≤ b",
			"∀t:real. a ≤ t ∧ t ≤ b ⇒ real_derivative_at(g, t, g'(t))",
		},
		Conclusion: "complex_has_integral(«weighted», a, b, complex_integral(«weighted», a, b))",
		Abbrev: Abbrev{
			{Name: "weighted", Text: "λt:real. complex_cpow(&t, w) * &g(t)"},
			{Name: "rate", Text: "λt:real. " +
				"    w * complex_cpow(&t, w - &1) * &g(t) + complex_cpow(&t, w) * &g'(t)"},
		},
	}, func(arg *Argument, w *Expr[Complex], g, gPrime *Arrow[Real, Real], a, b *Expr[Real],
		positive, ordered, differentiable Fact) {
		weighted := arg.TermAs[Fun[Real, Complex]]("«weighted»")
		rates := arg.Have(
			"at each point of the interval the base is positive, so the integrand has its derivative there",
			"∀t:real. t ∈ ⟦a, b⟧ ⇒ path_derivative_at(«weighted», t, «rate»(t))",
			Derive(func(c *Argument) {
				t := c.FixAs[Real]()
				inside := c.Assume()
				c.Show(
					"the power's derivative times the weight, plus the power times the weight's derivative",
					ByArith(
						inside,
						positive,
						differentiable,
						real_topology.ClosedIntervalMembership.At(t, a, b),
						complex_cpow.CpowPathDerivative.At(t, w),
						complex_derivative.PathDerivativeTimesReal.At(
							c.TermAs[Fun[Real, Complex]]("λu:real. complex_cpow(&u, w)"),
							g,
							t,
							c.TermAs[Complex]("w * complex_cpow(&t, w - &1)"),
							c.TermAs[Real]("g'(t)"))))
			}))
		continuous := arg.Have(
			"a differentiable integrand has continuous real and imaginary parts",
			"real_continuous_on(⟦a, b⟧, λt:real. re(«weighted»(t))) ∧ "+
				"real_continuous_on(⟦a, b⟧, λt:real. im(«weighted»(t)))",
			By(
				rates,
				path_integral.PathDerivativeContinuousOn.At(
					weighted,
					arg.TermAs[Fun[Real, Complex]]("«rate»"),
					arg.TermAs[Set[Real]]("⟦a, b⟧"))))
		I, integral := arg.ObtainAs[Complex](
			"a continuous integrand has an integral",
			"∃I:complex. complex_has_integral(«weighted», a, b, I)",
			By(ordered, continuous, path_integral.ComplexContinuousIntegrable.At(weighted, a, b)))
		arg.Show(
			"and that integral is the value of complex_integral",
			By(integral, path_integral.ComplexHasIntegralValue.At(weighted, a, b, I)))
	}),
})}

// CpowWeightAdditive — the integral of t^w times a differentiable real weight
// is additive over adjacent intervals to the right of zero: the integrand is
// integrable on each piece, and the pieces join.
var CpowWeightAdditive = cpowWeightAdditiveThm{family.Add(registry.ProofEntry{
	Name: "CpowWeightAdditive",
	Key:  "prop_82e24ff3bdece402",
	Build: family.Theorem(Statement{
		Binders: "∀w:complex. ∀g g':(real → real). ∀a b c:real.",
		Hypotheses: []string{
			"&0 < a",
			"a ≤ b",
			"b ≤ c",
			"∀t:real. a ≤ t ∧ t ≤ c ⇒ real_derivative_at(g, t, g'(t))",
		},
		Conclusion: "complex_integral(«weighted», a, b) + complex_integral(«weighted», b, c) = " +
			"complex_integral(«weighted», a, c)",
		Abbrev: Abbrev{
			{Name: "weighted", Text: "λt:real. complex_cpow(&t, w) * &g(t)"},
		},
	}, func(
		arg *Argument,
		w *Expr[Complex],
		g, gPrime *Arrow[Real, Real],
		a, b, c *Expr[Real],
		positive, first, second, differentiable Fact,
	) {
		weighted := arg.TermAs[Fun[Real, Complex]]("«weighted»")
		lower := arg.Have(
			"the weight is differentiable on ⟦a, b⟧, which lies inside ⟦a, c⟧",
			"∀t:real. a ≤ t ∧ t ≤ b ⇒ real_derivative_at(g, t, g'(t))",
			Derive(func(d *Argument) {
				t := d.FixAs[Real]()
				inside := d.Assume()
				d.Show(
					"b ≤ c",
					ByArith(differentiable.At(t), inside, second))
			}))
		upper := arg.Have(
			"and on ⟦b, c⟧, which lies inside ⟦a, c⟧",
			"∀t:real. b ≤ t ∧ t ≤ c ⇒ real_derivative_at(g, t, g'(t))",
			Derive(func(d *Argument) {
				t := d.FixAs[Real]()
				inside := d.Assume()
				d.Show(
					"a ≤ b",
					ByArith(differentiable.At(t), inside, first))
			}))
		integrable := arg.Have(
			"so the integrand is integrable on each piece",
			"complex_has_integral(«weighted», a, b, complex_integral(«weighted», a, b)) ∧ "+
				"complex_has_integral(«weighted», b, c, complex_integral(«weighted», b, c))",
			ByArith(
				positive,
				first,
				second,
				lower,
				upper,
				CpowWeightIntegrable.At(w, g, gPrime, a, b),
				CpowWeightIntegrable.At(w, g, gPrime, b, c)))
		left := arg.TermAs[Complex]("complex_integral(«weighted», a, b)")
		right := arg.TermAs[Complex]("complex_integral(«weighted», b, c)")
		arg.Show(
			"the pieces join, and the joined integral is the value of complex_integral",
			By(
				first,
				second,
				integrable,
				path_integral.ComplexHasIntegralSplit.At(weighted, a, c, b, left, right),
				path_integral.ComplexHasIntegralValue.At(
					weighted,
					a,
					c,
					arg.TermAs[Complex]("complex_integral(«weighted», a, b) + complex_integral(«weighted», b, c)"))))
	}),
})}

// WeightPowerDerivative — the weight (1 − t/N)^k has derivative
// −k(1 − t/N)^(k−1)/N: the chain rule for the power x^k at the affine
// 1 − t/N, whose slope is −1/N.
var WeightPowerDerivative = weightPowerDerivativeThm{family.Add(registry.ProofEntry{
	Name: "WeightPowerDerivative",
	Key:  "prop_f0c1cdc170351dec",
	Build: family.Theorem(Statement{
		Binders:    "∀N t:real. ∀k:num.",
		Hypotheses: []string{"&0 < N"},
		Conclusion: "real_derivative_at(λu:real. (&1 - u / N) ^ k, t, -(&k * (&1 - t / N) ^ (k - 1) / N))",
	}, func(a *Argument, N, t *Expr[Real], k *Expr[Nat], positive Fact) {
		power := a.TermAs[Fun[Real, Real]]("λx:real. x ^ k")
		affine := a.TermAs[Fun[Real, Real]]("λx:real. &1 - real_inv(N) * x")
		a.Show(
			"the chain rule: the power x^k at the affine 1 − t/N, whose slope is −1/N",
			ByArith(
				positive,
				real_derivative.DerivativeConst.At(a.TermAs[Real]("&1"), t),
				real_derivative.DerivativeId.At(t),
				real_derivative.DerivativeScale.At(
					a.TermAs[Fun[Real, Real]]("λx:real. x"),
					t,
					a.TermAs[Real]("&1"),
					a.TermAs[Real]("real_inv(N)")),
				real_derivative.DerivativeSub.At(
					a.TermAs[Fun[Real, Real]]("λx:real. &1"),
					a.TermAs[Fun[Real, Real]]("λx:real. real_inv(N) * x"),
					t,
					a.TermAs[Real]("&0"),
					a.TermAs[Real]("real_inv(N) * &1")),
				real_derivative.DerivativePow.At(k, a.TermAs[Real]("&1 - t / N")),
				real_derivative.DerivativeChain.At(
					power,
					affine,
					t,
					a.TermAs[Real]("&k * (&1 - t / N) ^ (k - 1)"),
					a.TermAs[Real]("&0 - real_inv(N) * &1")),
				functions.ComposeApply.At(power, affine)))
	}),
})}

// EulerIntegralRecursion — one integration by parts in Euler's integral:
// for 0 < c ≤ N, with the weight (1 − t/N)^(k+1),
// s·∫_c^N t^(s−1)(1 − t/N)^(k+1) dt = ((k + 1)/N)·∫_c^N t^s(1 − t/N)^k dt
// − c^s(1 − c/N)^(k+1). The primitive t^s(1 − t/N)^(k+1) has, by
// complex_derivative.PathDerivativeTimesReal, the derivative s·t^(s−1)(1 − t/N)^(k+1) −
// ((k + 1)/N)·t^s(1 − t/N)^k; Newton–Leibniz integrates it over ⟦c, N⟧,
// where the primitive vanishes at N.
var EulerIntegralRecursion = eulerIntegralRecursionThm{family.Add(registry.ProofEntry{
	Name: "EulerIntegralRecursion",
	Key:  "prop_a3f45fdae7c245b2",
	Build: family.Sections(Statement{
		Binders:    "∀s:complex. ∀N c:real. ∀k:num.",
		Hypotheses: []string{"&0 < c", "c ≤ N"},
		Conclusion: "s * complex_integral(«lower», c, N) = " +
			"&(&(k + 1) / N) * complex_integral(«upper», c, N) - " +
			"complex_cpow(&c, s) * &((&1 - c / N) ^ (k + 1))",
		Abbrev: Abbrev{
			{Name: "lower", Text: "λt:real. complex_cpow(&t, s - &1) * &((&1 - t / N) ^ (k + 1))"},
			{Name: "upper", Text: "λt:real. complex_cpow(&t, s) * &((&1 - t / N) ^ k)"},
			{Name: "primitive", Text: "λt:real. complex_cpow(&t, s) * &((&1 - t / N) ^ (k + 1))"},
			{Name: "rate", Text: "λt:real. s * «lower»(t) + -&(&(k + 1) / N) * «upper»(t)"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		return ctx.Theorem(headline, func(
			arg *Argument,
			s *Expr[Complex],
			N, c *Expr[Real],
			k *Expr[Nat],
			positive, below Fact,
		) {
			lower := arg.TermAs[Fun[Real, Complex]]("«lower»")
			upper := arg.TermAs[Fun[Real, Complex]]("«upper»")
			primitive := arg.TermAs[Fun[Real, Complex]]("«primitive»")
			rate := arg.TermAs[Fun[Real, Complex]]("«rate»")
			next := arg.TermAs[Nat]("k + 1")
			lowerValue := arg.TermAs[Complex]("complex_integral(«lower», c, N)")
			upperValue := arg.TermAs[Complex]("complex_integral(«upper», c, N)")
			factor := arg.TermAs[Complex]("-&(&(k + 1) / N)")
			weights := arg.Have(
				"each power of the weight 1 − t/N is differentiable on ⟦c, N⟧",
				Statement{
					Binders:    "∀j:num. ∀t:real.",
					Hypotheses: []string{"c ≤ t", "t ≤ N"},
					Conclusion: "real_derivative_at(λu:real. (&1 - u / N) ^ j, t, -(&j * (&1 - t / N) ^ (j - 1) / N))",
				},
				Derive(func(b *Argument) {
					j := b.FixAs[Nat]()
					t := b.FixAs[Real]()
					b.Show(
						"N is positive",
						ByArith(positive, below, WeightPowerDerivative.At(N, t, j)))
				}))
			lowerIntegral := arg.Have(
				"t^(s−1)(1 − t/N)^(k+1) is integrable on ⟦c, N⟧",
				"complex_has_integral(«lower», c, N, complex_integral(«lower», c, N))",
				By(
					weights.At(next),
					positive,
					below,
					CpowWeightIntegrable.At(
						arg.TermAs[Complex]("s - &1"),
						arg.TermAs[Fun[Real, Real]]("λu:real. (&1 - u / N) ^ (k + 1)"),
						arg.TermAs[Fun[Real, Real]]("λt:real. -(&(k + 1) * (&1 - t / N) ^ (k + 1 - 1) / N)"),
						c,
						N)))
			upperIntegral := arg.Have(
				"t^s(1 − t/N)^k is integrable on ⟦c, N⟧",
				"complex_has_integral(«upper», c, N, complex_integral(«upper», c, N))",
				By(
					weights.At(k),
					positive,
					below,
					CpowWeightIntegrable.At(
						s,
						arg.TermAs[Fun[Real, Real]]("λu:real. (&1 - u / N) ^ k"),
						arg.TermAs[Fun[Real, Real]]("λt:real. -(&k * (&1 - t / N) ^ (k - 1) / N)"),
						c,
						N)))
			combined := arg.Have(
				"so is the combination s·t^(s−1)(1 − t/N)^(k+1) − ((k + 1)/N)·t^s(1 − t/N)^k",
				"complex_has_integral(«rate», "+
					"    c, "+
					"    N, "+
					"    s * complex_integral(«lower», c, N) + -&(&(k + 1) / N) * complex_integral(«upper», c, N))",
				By(
					lowerIntegral,
					upperIntegral,
					path_integral.ComplexHasIntegralScale.At(lower, c, N, s, lowerValue),
					path_integral.ComplexHasIntegralScale.At(upper, c, N, factor, upperValue),
					path_integral.ComplexHasIntegralAdd.At(
						arg.TermAs[Fun[Real, Complex]]("λt:real. s * «lower»(t)"),
						arg.TermAs[Fun[Real, Complex]]("λt:real. -&(&(k + 1) / N) * «upper»(t)"),
						c,
						N,
						arg.TermAs[Complex]("s * complex_integral(«lower», c, N)"),
						arg.TermAs[Complex]("-&(&(k + 1) / N) * complex_integral(«upper», c, N)"))))
			rates := arg.Have(
				"the combination is the derivative of the primitive t^s(1 − t/N)^(k+1)",
				"∀t:real. c ≤ t ∧ t ≤ N ⇒ path_derivative_at(«primitive», t, «rate»(t))",
				Derive(func(b *Argument) {
					t := b.FixAs[Real]()
					inside := b.Assume()
					tPositive := b.Have(
						"t is positive",
						"&0 < t",
						ByArith(inside, positive))
					product := b.Have(
						"the product rule for t^s times the real weight",
						"path_derivative_at(«primitive», "+
							"    t, "+
							"    s * complex_cpow(&t, s - &1) * &((&1 - t / N) ^ (k + 1)) + "+
							"    complex_cpow(&t, s) * &(-(&(k + 1) * (&1 - t / N) ^ (k + 1 - 1) / N)))",
						By(
							weights.At(next, t),
							tPositive,
							inside,
							complex_cpow.CpowPathDerivative.At(t, s),
							complex_derivative.PathDerivativeTimesReal.At(
								b.TermAs[Fun[Real, Complex]]("λu:real. complex_cpow(&u, s)"),
								b.TermAs[Fun[Real, Real]]("λu:real. (&1 - u / N) ^ (k + 1)"),
								t,
								b.TermAs[Complex]("s * complex_cpow(&t, s - &1)"),
								b.TermAs[Real]("-(&(k + 1) * (&1 - t / N) ^ (k + 1 - 1) / N)"))))
					exponent := b.Have(
						"the weight's derivative is −((k + 1)/N)·(1 − t/N)^k",
						"-(&(k + 1) * (&1 - t / N) ^ (k + 1 - 1) / N) = -(&(k + 1) / N) * (&1 - t / N) ^ k",
						ByArith())
					b.Do(exponent.Rw())
					value := b.Have(
						"the two spellings of the derivative agree",
						"s * complex_cpow(&t, s - &1) * &((&1 - t / N) ^ (k + 1)) + "+
							"complex_cpow(&t, s) * &(-(&(k + 1) / N) * (&1 - t / N) ^ k) = "+
							"«rate»(t)",
						Simp(Fwd(complex_field.OfRealMul), Fwd(complex_field.OfRealNeg)),
						ByArith())
					b.Show(
						"so the primitive has the combination as derivative",
						By(value, product))
				}))
			continuous := arg.Have(
				"the primitive has continuous real and imaginary parts on ⟦c, N⟧",
				"real_continuous_on(⟦c, N⟧, λt:real. re(«primitive»(t))) ∧ "+
					"real_continuous_on(⟦c, N⟧, λt:real. im(«primitive»(t)))",
				By(
					rates,
					real_topology.ClosedIntervalMembership,
					path_integral.PathDerivativeContinuousOn.At(primitive, rate, arg.TermAs[Set[Real]]("⟦c, N⟧"))))
			increment := arg.Have(
				"Newton–Leibniz: the integral of the derivative is the increment of the primitive",
				"s * complex_integral(«lower», c, N) + -&(&(k + 1) / N) * complex_integral(«upper», c, N) = "+
					"«primitive»(N) - «primitive»(c)",
				ByArith(
					rates,
					continuous,
					positive,
					below,
					combined,
					path_integral.ComplexNewtonLeibniz.At(
						primitive,
						rate,
						c,
						N,
						arg.TermAs[Complex](
							"s * complex_integral(«lower», c, N) + -&(&(k + 1) / N) * complex_integral(«upper», c, N)"))))
			endpoint := arg.Have(
				"the weight vanishes at N",
				"&1 - N / N = &0",
				ByArith(positive, below))
			vanishing := arg.Have(
				"so does its (k + 1)-st power",
				"(&1 - N / N) ^ (k + 1) = &0",
				endpoint.Rw(),
				ByArith(real_pow.ZeroPow.At(next)))
			top := arg.Have(
				"the primitive vanishes at N",
				"complex_cpow(&N, s) * &((&1 - N / N) ^ (k + 1)) = &0",
				ByArith(vanishing))
			arg.Show(
				"rearrange",
				ByArith(increment, top))
		})
	}),
})}

// EulerCutoffBound — the cut-off Euler integral ∫_c^N t^(s−1)(1 − t/N)^k dt is
// within B·c^σ of k!·N^s/(s(s + 1)…(s + k)), for some B and every c in
// (0, N]. Induction on k for every s with Re s > 0: at k = 0 the integral is
// (N^s − c^s)/s; from k to k + 1, EulerIntegralRecursion writes s times the
// error at k + 1 as (k + 1)/N times the error at k and s + 1, less the
// boundary term c^s(1 − c/N)^(k+1), whose modulus is at most c^σ.
var EulerCutoffBound = eulerCutoffBoundThm{family.Add(registry.ProofEntry{
	Name: "EulerCutoffBound",
	Key:  "prop_f960130adf5f16f5",
	Build: family.Sections(Statement{
		Binders:    "∀k:num. ∀s:complex. ∀N:real.",
		Hypotheses: []string{"&0 < re(s)", "&0 < N"},
		Conclusion: "∃B:real. ∀c:real. " +
			"    &0 < c ∧ c ≤ N ⇒ |«cutoff»(s, N, k, c) - «target»(s, N, k)| ≤ B * real_rpow(c, re(s))",
		Abbrev: Abbrev{
			{Name: "cutoff", Text: "λs:complex. λN:real. λk:num. λc:real. " +
				"    complex_integral(λt:real. complex_cpow(&t, s - &1) * &((&1 - t / N) ^ k), c, N)"},
			{Name: "target", Text: "λs:complex. λN:real. λk:num. " +
				"    &factorial(k) * complex_cpow(&N, s) / complex_rising(s, k + 1)"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		targets := ctx.Lemma(Statement{
			Binders:    "∀s:complex. ∀N:real. ∀k:num.",
			Hypotheses: []string{"&0 < re(s)", "&0 < N"},
			Conclusion: "s * «target»(s, N, k + 1) = &(&(k + 1) / N) * «target»(s + &1, N, k)",
		}, func(a *Argument, s *Expr[Complex], N *Expr[Real], k *Expr[Nat], rePositive, nPositive Fact) {
			shifted := a.TermAs[Complex]("s + &1")
			shiftedPositive := a.Have(
				"re(s + 1) is positive",
				"&0 < re(s + &1)",
				ByArith(
					rePositive,
					complex_field.PartsAdd.At(s, a.TermAs[Complex]("complex_of_real(&1)")),
					complex_field.PartsOfReal.At(a.TermAs[Real]("&1"))))
			shift := a.Have(
				"s(s + 1)…(s + k + 1) = s·(s + 1 + 0)…(s + 1 + k)",
				"s * complex_rising(s + &1, k + 1) = complex_rising(s, k + 1 + 1)",
				By(complex_field.ComplexRisingShift.At(s, a.TermAs[Nat]("k + 1"))))
			nonzero := a.Have(
				"the shifted product is not zero",
				"complex_rising(s + &1, k + 1) ≠ &0",
				By(shiftedPositive, RisingNonzero.At(shifted, a.TermAs[Nat]("k + 1"))))
			factorial := a.Have(
				"(k + 1)! = (k + 1)·k!",
				"complex_of_real(&factorial(k + 1)) = complex_of_real(&(k + 1)) * &factorial(k)",
				ByArith(
					nat_arith.Factorial,
					complex_field.OfRealMul.At(a.TermAs[Real]("&(k + 1)"), a.TermAs[Real]("&factorial(k)"))))
			power := a.Have(
				"N^(s + 1) = N^s·N",
				"complex_cpow(&N, s + &1) = complex_cpow(&N, s) * &N",
				ByArith(
					nPositive,
					complex_cpow.CpowAdd.At(N, s, a.TermAs[Complex]("complex_of_real(&1)")),
					complex_cpow.CpowRealExponent.At(N, a.TermAs[Real]("&1")),
					real_rpow.RpowOneExponent.At(N)))
			sNonzero := a.Have(
				"s is not zero",
				"s ≠ &0",
				ByArith(rePositive, complex_field.PartsOfReal.At(a.TermAs[Real]("&0"))))
			a.Show(
				"cancel s and N",
				shift.RwRev(),
				factorial.Rw(),
				power.Rw(),
				Simp(Fwd(complex_field.OfRealDiv)),
				ByArith(sNonzero, nonzero, nPositive, complex_field.OfRealInjective.At(N, a.TermAs[Real]("&0"))))
		})
		return ctx.Theorem(headline, func(a *Argument) {
			a.Induct("k")
			a.Base(
				"at k = 0 the error is −c^s/s, of modulus c^σ/|s|",
				func(b *Argument) {
					s := b.FixAs[Complex]("s")
					N := b.FixAs[Real]("N")
					rePositive := b.Conjuncts(
						b.Assume(),
						"re(s) is positive",
						"N is positive")[0]
					b.Take(b.TermAs[Real]("real_inv(|s|)"))
					b.Do(Simp(
						Fwd(real_pow.PowExpZeroClause),
						Fwd(comm_monoid.RightIdentity.Read(complex_field.MulMonoid))))
					c := b.FixAs[Real]("c")
					inside := b.Assume()
					integral := b.Have(
						"s·∫_c^N t^(s−1) dt = N^s − c^s",
						"s * complex_integral(λt:real. complex_cpow(&t, s - &1), c, N) = "+
							"complex_cpow(&N, s) - complex_cpow(&c, s)",
						By(inside, complex_cpow.CpowIntegral.At(s, c, N)))
					single := b.Have(
						"the rising factorial of length 1 is s",
						"complex_rising(s, 0 + 1) = s",
						ByArith(b.Simplified(
							complex_field.ComplexRisingSucc.At(s, b.TermAs[Nat]("0")),
							Fwd(complex_field.ComplexRisingZero))))
					moduli := b.Have(
						"s is not zero, and |c^s| = c^σ",
						"s ≠ &0 ∧ |complex_cpow(&c, s)| = real_rpow(c, re(s))",
						ByArith(
							rePositive,
							inside,
							complex_field.PartsOfReal.At(b.TermAs[Real]("&0")),
							complex_cpow.AbsCpow.At(c, s)))
					unit := b.Have(
						"0! = 1",
						"complex_of_real(&factorial(0)) = &1",
						ByArith(nat_arith.Factorial))
					b.Do(unit.Rw(), single.Rw())
					scaled := b.Have(
						"s times the error is −c^s",
						"s * "+
							"(complex_integral(λt:real. complex_cpow(&t, s - &1), c, N) - &1 * complex_cpow(&N, s) / s) = "+
							"-complex_cpow(&c, s)",
						ByArith(integral, moduli))
					modulus := b.Have(
						"so |s|·|error| = c^σ",
						"|s * "+
							"    (complex_integral(λt:real. complex_cpow(&t, s - &1), c, N) - "+
							"        &1 * complex_cpow(&N, s) / s)| = "+
							"real_rpow(c, re(s))",
						scaled.Rw(),
						ByArith(moduli))
					b.Show(
						"divide by |s| > 0",
						ByArith(modulus, moduli))
				})
			a.Step(
				"the error at k + 1 is (k + 1)/(sN) times the error at k and s + 1, less c^s(1 − c/N)^(k+1)/s",
				func(b *Argument, ih Fact) {
					k := b.TermAs[Nat]("k")
					b.Do(Simp(Fwd(nat_arith.Add1)))
					s := b.FixAs[Complex]("s")
					N := b.FixAs[Real]("N")
					assumed := b.Conjuncts(
						b.Assume(),
						"re(s) is positive",
						"N is positive")
					rePositive, nPositive := assumed[0], assumed[1]
					shifted := b.TermAs[Complex]("s + &1")
					shiftedPart := b.Have(
						"re(s + 1) = re(s) + 1",
						"re(s + &1) = re(s) + &1",
						ByArith(
							complex_field.PartsAdd.At(s, b.TermAs[Complex]("complex_of_real(&1)")),
							complex_field.PartsOfReal.At(b.TermAs[Real]("&1"))))
					_, previous := b.ObtainAs[Real](
						"the error at k and s + 1 is within B₀·c^(σ+1)",
						"∃B:real. ∀c:real. "+
							"    &0 < c ∧ c ≤ N ⇒ "+
							"    |«cutoff»(s + &1, N, k, c) - «target»(s + &1, N, k)| ≤ B * real_rpow(c, re(s + &1))",
						ByArith(ih.At(shifted, N), rePositive, nPositive, shiftedPart),
						Named("B₀"))
					exponent := b.Have(
						"s + 1 − 1 = s",
						"s + &1 - &1 = s",
						ByArith())
					b.Do(exponent.Rw())
					b.Take(b.TermAs[Real]("(&(k + 1) * |B₀| + &1) / |s|"))
					c := b.FixAs[Real]("c")
					inside := b.Assume()
					recursion := b.Have(
						"one integration by parts",
						"s * «cutoff»(s, N, k + 1, c) = "+
							"&(&(k + 1) / N) * complex_integral(λt:real. complex_cpow(&t, s) * &((&1 - t / N) ^ k), c, N) - "+
							"complex_cpow(&c, s) * &((&1 - c / N) ^ (k + 1))",
						By(inside, EulerIntegralRecursion.At(s, N, c, k)))
					target := b.Have(
						"the targets satisfy the same recursion",
						"s * «target»(s, N, k + 1) = &(&(k + 1) / N) * «target»(s + &1, N, k)",
						By(rePositive, nPositive, At(targets, s, N, k)))
					errors := b.Have(
						"so the errors do, with the boundary term",
						"s * («cutoff»(s, N, k + 1, c) - «target»(s, N, k + 1)) = "+
							"&(&(k + 1) / N) * "+
							"(complex_integral(λt:real. complex_cpow(&t, s) * &((&1 - t / N) ^ k), c, N) - "+
							"    «target»(s + &1, N, k)) + "+
							"-(complex_cpow(&c, s) * &((&1 - c / N) ^ (k + 1)))",
						ByArith(target, recursion))
					raised := b.Have(
						"c^(σ+1) = c·c^σ",
						"real_rpow(c, re(s + &1)) = c * real_rpow(c, re(s))",
						shiftedPart.Rw(),
						ByArith(
							inside,
							real_rpow.RpowAdd.At(c, b.TermAs[Real]("re(s)"), b.TermAs[Real]("&1")),
							real_rpow.RpowOneExponent.At(c)))
					atC := b.Have(
						"the error at k and s + 1, at c",
						"|complex_integral(λt:real. complex_cpow(&t, s) * &((&1 - t / N) ^ k), c, N) - "+
							"    «target»(s + &1, N, k)| ≤ "+
							"B₀ * (c * real_rpow(c, re(s)))",
						By(previous.At(c), raised, inside))
					wide := b.Have(
						"is at most |B₀|·N·c^σ, as c ≤ N",
						"|complex_integral(λt:real. complex_cpow(&t, s) * &((&1 - t / N) ^ k), c, N) - "+
							"    «target»(s + &1, N, k)| ≤ "+
							"|B₀| * N * real_rpow(c, re(s))",
						ByArith(atC, inside, real_rpow.RpowPositive.At(c, b.TermAs[Real]("re(s)"))))
					weight := b.Have(
						"0 ≤ (1 − c/N)^(k+1) ≤ 1, and |c^s| = c^σ",
						"&0 ≤ (&1 - c / N) ^ (k + 1) ∧ "+
							"(&1 - c / N) ^ (k + 1) ≤ &1 ∧ "+
							"|complex_cpow(&c, s)| = real_rpow(c, re(s))",
						ByArith(
							nPositive,
							inside,
							real_pow.PowNonneg.At(b.TermAs[Real]("&1 - c / N"), b.TermAs[Nat]("k + 1")),
							real_pow.PowMonoBase.At(b.TermAs[Real]("&1 - c / N"), b.TermAs[Real]("&1"), b.TermAs[Nat]("k + 1")),
							real_pow.OnePow.At(b.TermAs[Nat]("k + 1")),
							complex_cpow.AbsCpow.At(c, s)))
					base := b.Have(
						"1 − c/N is nonnegative",
						"&0 ≤ &1 - c / N",
						ByArith(inside))
					boundary := b.Have(
						"the boundary term has modulus c^σ(1 − c/N)^(k+1) ≤ c^σ",
						"|-(complex_cpow(&c, s) * &((&1 - c / N) ^ (k + 1)))| ≤ real_rpow(c, re(s))",
						ByArith(weight, base, real_rpow.RpowNonneg.At(c, b.TermAs[Real]("re(s)"))))
					middle := b.TermAs[Real](
						"|complex_integral(λt:real. complex_cpow(&t, s) * &((&1 - t / N) ^ k), c, N) - " +
							"    «target»(s + &1, N, k)|")
					scaledError := b.Have(
						"(k + 1)/N times the error at k is at most (k + 1)·|B₀|·c^σ",
						"|&(&(k + 1) / N) * "+
							"    (complex_integral(λt:real. complex_cpow(&t, s) * &((&1 - t / N) ^ k), c, N) - "+
							"        «target»(s + &1, N, k))| ≤ "+
							"&(k + 1) * |B₀| * real_rpow(c, re(s))",
						ByArith(
							wide,
							nPositive,
							real_order_ring.LessEqMulLeft.At(
								b.TermAs[Real]("&(k + 1) / N"), middle, b.TermAs[Real]("|B₀| * N * real_rpow(c, re(s))"))))
					triangle := b.Have(
						"so |s|·|error at k + 1| ≤ ((k + 1)|B₀| + 1)·c^σ",
						"|s * («cutoff»(s, N, k + 1, c) - «target»(s, N, k + 1))| ≤ "+
							"&(k + 1) * |B₀| * real_rpow(c, re(s)) + real_rpow(c, re(s))",
						errors.Rw(),
						ByArith(
							scaledError,
							boundary,
							complex_abs.AbsTriangle.At(
								b.TermAs[Complex]("&(&(k + 1) / N) * "+
									"(complex_integral(λt:real. complex_cpow(&t, s) * &((&1 - t / N) ^ k), c, N) - "+
									"    «target»(s + &1, N, k))"),
								b.TermAs[Complex]("-(complex_cpow(&c, s) * &((&1 - c / N) ^ (k + 1)))"))))
					sNonzero := b.Have(
						"s is not zero",
						"s ≠ &0",
						ByArith(rePositive, complex_field.PartsOfReal.At(b.TermAs[Real]("&0"))))
					b.Show(
						"divide by |s| > 0",
						ByArith(sNonzero, triangle))
				})
		})
	}),
})}

// EulerCutoffError — the Euler approximant Γₙ(s) differs from the cut-off
// integral ∫_c^n t^(s−1)(1 − t/n)^n dt by at most c^σ/σ, uniformly in n.
// EulerCutoffBound gives Γₙ(s) as the limit of the integral from u as u → 0,
// at a rate B·u^σ; the integral from u to c is at most (c^σ − u^σ)/σ, the
// weight lying in [0, 1]; and real_rpow.NonposFromPowerBound lets u go to 0.
var EulerCutoffError = eulerCutoffErrorThm{family.Add(registry.ProofEntry{
	Name: "EulerCutoffError",
	Key:  "prop_255403bb9bec5955",
	Build: family.Theorem(Statement{
		Binders:    "∀s:complex. ∀n:num. ∀c:real.",
		Hypotheses: []string{"&0 < re(s)", "0 < n", "&0 < c", "c ≤ &n"},
		Conclusion: "|gamma_partial(s, n) - complex_integral(«weighted», c, &n)| ≤ " +
			"real_rpow(c, re(s)) / re(s)",
		Abbrev: Abbrev{
			{Name: "weighted", Text: "λt:real. complex_cpow(&t, s - &1) * &((&1 - t / &n) ^ n)"},
		},
	}, func(
		arg *Argument,
		s *Expr[Complex],
		n *Expr[Nat],
		c *Expr[Real],
		rePositive, nPositive, cPositive, below Fact,
	) {
		σ := arg.TermAs[Real]("re(s)")
		N := arg.TermAs[Real]("&n")
		weight := arg.TermAs[Fun[Real, Real]]("λx:real. (&1 - x / &n) ^ n")
		rate := arg.TermAs[Fun[Real, Real]]("λt:real. -(&n * (&1 - t / &n) ^ (n - 1) / &n)")
		_, cutoff := arg.ObtainAs[Real](
			"the cut-off integrals from u tend to Γₙ(s) at the rate B·u^σ",
			"∃B:real. ∀u:real. "+
				"    &0 < u ∧ u ≤ &n ⇒ "+
				"    |complex_integral(«weighted», u, &n) - gamma_partial(s, n)| ≤ B * real_rpow(u, re(s))",
			ByArith(nPositive, rePositive, EulerCutoffBound.At(n, s, N), GammaPartialDef.At(s, n)),
			Named("B₀"))
		gap := arg.TermAs[Real](
			"|gamma_partial(s, n) - complex_integral(«weighted», c, &n)| - real_rpow(c, re(s)) / re(s)")
		pushed := arg.Have(
			"for every u in (0, c] the excess over c^σ/σ is at most B₀·u^σ",
			Statement{
				Binders:    "∀u:real.",
				Hypotheses: []string{"&0 < u", "u ≤ c"},
				Conclusion: "|gamma_partial(s, n) - complex_integral(«weighted», c, &n)| - " +
					"real_rpow(c, re(s)) / re(s) ≤ " +
					"B₀ * real_rpow(u, re(s))",
			},
			Derive(func(b *Argument) {
				u := b.FixAs[Real]("u")
				inside := b.Assume()
				long := b.Have(
					"the weight is differentiable on ⟦u, n⟧",
					Statement{
						Binders:    "∀t:real.",
						Hypotheses: []string{"u ≤ t", "t ≤ &n"},
						Conclusion: "real_derivative_at(λx:real. (&1 - x / &n) ^ n, " +
							"    t, " +
							"    -(&n * (&1 - t / &n) ^ (n - 1) / &n))",
					},
					Derive(func(d *Argument) {
						t := d.FixAs[Real]()
						d.Assume()
						d.Show(
							"n is positive",
							ByArith(nPositive, WeightPowerDerivative.At(N, t, n)))
					}))
				short := b.Have(
					"so it is on ⟦u, c⟧",
					Statement{
						Binders:    "∀t:real.",
						Hypotheses: []string{"u ≤ t", "t ≤ c"},
						Conclusion: "real_derivative_at(λx:real. (&1 - x / &n) ^ n, " +
							"    t, " +
							"    -(&n * (&1 - t / &n) ^ (n - 1) / &n))",
					},
					Derive(func(d *Argument) {
						t := d.FixAs[Real]()
						between := d.Assume()
						d.Show(
							"c ≤ n",
							ByArith(long.At(t), below, between))
					}))
				pieces := b.Have(
					"the integral from u is the integral from u to c plus the "+
						"integral from c, and the first is the value of an integral",
					"complex_integral(«weighted», u, c) + complex_integral(«weighted», c, &n) = "+
						"complex_integral(«weighted», u, &n) ∧ "+
						"complex_has_integral(«weighted», u, c, complex_integral(«weighted», u, c))",
					ByArith(
						short,
						long,
						below,
						inside,
						CpowWeightAdditive.At(b.TermAs[Complex]("s - &1"), weight, rate, u, c, N),
						CpowWeightIntegrable.At(b.TermAs[Complex]("s - &1"), weight, rate, u, c)))
				dominated := b.Have(
					"on ⟦u, c⟧ the integrand is at most t^(σ−1), the weight lying in [0, 1]",
					"∀t:real. u ≤ t ∧ t ≤ c ⇒ |«weighted»(t)| ≤ real_rpow(t, re(s) - &1)",
					Derive(func(d *Argument) {
						t := d.FixAs[Real]()
						between := d.Assume()
						base := d.Have(
							"t is positive and 0 ≤ 1 − t/n ≤ 1",
							"&0 < t ∧ &0 ≤ &1 - t / &n ∧ &1 - t / &n ≤ &1",
							ByArith(nPositive, below, between, inside))
						d.Show(
							"|t^(s−1)| = t^(σ−1) and (1 − t/n)^n ∈ [0, 1]",
							ByArith(
								base,
								complex_cpow.AbsCpow.At(t, d.TermAs[Complex]("s - &1")),
								complex_field.PartsSub.At(s, d.TermAs[Complex]("complex_of_real(&1)")),
								complex_field.PartsOfReal.At(d.TermAs[Real]("&1")),
								real_pow.PowNonneg.At(d.TermAs[Real]("&1 - t / &n"), n),
								real_pow.PowMonoBase.At(d.TermAs[Real]("&1 - t / &n"), d.TermAs[Real]("&1"), n),
								real_pow.OnePow.At(n),
								real_rpow.RpowNonneg.At(t, d.TermAs[Real]("re(s) - &1"))))
					}))
				lower := b.TermAs[Complex]("complex_integral(«weighted», u, c)")
				small := b.Have(
					"so the integral from u to c is at most (c^σ − u^σ)/σ",
					"|complex_integral(«weighted», u, c)| ≤ (real_rpow(c, re(s)) - real_rpow(u, re(s))) / re(s)",
					By(
						dominated,
						rePositive,
						pieces,
						inside,
						path_integral.IntegralBoundByRpow.At(b.TermAs[Fun[Real, Complex]]("«weighted»"), σ, u, c, lower)))
				difference := b.Have(
					"the integral from u less the integral from c is the integral from u to c",
					"complex_integral(«weighted», u, &n) - complex_integral(«weighted», c, &n) = "+
						"complex_integral(«weighted», u, c)",
					ByArith(pieces))
				gamma := b.TermAs[Complex]("gamma_partial(s, n)")
				fromU := b.TermAs[Complex]("complex_integral(«weighted», u, &n)")
				b.Show(
					"|Γₙ(s) − J(c)| ≤ |Γₙ(s) − J(u)| + |J(u) − J(c)| ≤ B₀·u^σ + c^σ/σ",
					ByArith(
						cutoff.At(u),
						difference,
						below,
						small,
						rePositive,
						inside,
						complex_abs.AbsSubTriangle.At(
							gamma, fromU, b.TermAs[Complex]("complex_integral(«weighted», c, &n)")),
						complex_abs.AbsSubComm.At(gamma, fromU),
						real_rpow.RpowNonneg.At(u, σ)))
			}))
		arg.Show(
			"the excess is at most zero",
			ByArith(
				pushed,
				cPositive,
				rePositive,
				real_rpow.NonposFromPowerBound.At(gap, arg.TermAs[Real]("B₀"), σ, c)))
	}),
})}

// EulerApproximantBound — for Re s = σ > 0 and n ≥ 1 the Euler approximant
// Γₙ(s) = n!·n^s / (s(s + 1)…(s + n)) is bounded below:
// 1 ≤ |Γₙ(s)|·|s|·e^(σ + |s|²). Its modulus is n!·n^σ divided by the modulus
// of the product, which no factor makes zero (Re(s + k) > 0), and
// RisingBound bounds that modulus by |s|·n!·n^σ·e^(σ + |s|²).
var EulerApproximantBound = eulerApproximantBoundThm{family.Add(registry.ProofEntry{
	Name: "EulerApproximantBound",
	Key:  "prop_e51ea667e1803f73",
	Build: family.Theorem(Statement{
		Binders:    "∀s:complex. ∀n:num.",
		Hypotheses: []string{"&0 < re(s)", "0 < n"},
		Conclusion: "&1 ≤ |gamma_partial(s, n)| * |s| * exp(re(s) + |s| ^ 2)",
	}, func(
		a *Argument,
		s *Expr[Complex],
		n *Expr[Nat],
		rePositive, nPositive Fact,
	) {
		product := a.TermAs[Complex]("complex_rising(s, n + 1)")
		scale := a.TermAs[Complex]("complex_of_real(&factorial(n))")
		power := a.TermAs[Complex]("complex_cpow(&n, s)")
		modulus := a.Have(
			"|Γₙ(s)| = n!·n^σ / |s(s + 1)…(s + n)|",
			"|gamma_partial(s, n)| = &factorial(n) * real_rpow(&n, re(s)) / |complex_rising(s, n + 1)|",
			ByArith(
				nPositive,
				GammaPartialDef.At(s, n),
				complex_abs.AbsDiv.At(
					a.TermAs[Complex]("complex_of_real(&factorial(n)) * complex_cpow(&n, s)"), product),
				complex_abs.AbsMul.At(scale, power),
				complex_abs.AbsOfNonnegReal.At(a.TermAs[Real]("&factorial(n)")),
				complex_cpow.AbsCpow.At(a.TermAs[Real]("&n"), s)))
		positive := a.Have(
			"the product has positive modulus",
			"&0 < |complex_rising(s, n + 1)|",
			By(
				rePositive,
				RisingNonzero.At(s, a.TermAs[Nat]("n + 1")),
				complex_abs.AbsPosIffNonzero.At(product)))
		a.Do(modulus.Rw())
		a.Show(
			"the product bound, divided through by the positive modulus of the product",
			ByArith(positive, rePositive, nPositive, RisingBound.At(s, n)))
	}),
})}

// EulerApproximantShift — for Re s > 0 the Euler approximants at s + 1 and at
// s differ by the factor n/(s + n + 1)·s: the power n^(s+1) is n·n^s, and the
// product s(s + 1)…(s + n + 1) read from either end gives
// s·(s + 1)(s + 2)…(s + 1 + n) = (s + n + 1)·s(s + 1)…(s + n).
var EulerApproximantShift = eulerApproximantShiftThm{family.Add(registry.ProofEntry{
	Name: "EulerApproximantShift",
	Key:  "prop_36453a41349c08cb",
	Build: family.Theorem(Statement{
		Binders:    "∀s:complex. ∀n:num.",
		Hypotheses: []string{"&0 < re(s)"},
		Conclusion: "gamma_partial(s + &1, n) = &n / (s + &(n + 1)) * (s * gamma_partial(s, n))",
	}, func(a *Argument, s *Expr[Complex], n *Expr[Nat], rePositive Fact) {
		one := a.TermAs[Complex]("&1")
		top := a.TermAs[Complex]("&(n + 1)")
		nonzero := a.Have(
			"s and s + n + 1 are not zero, their real parts being positive",
			"s ≠ &0 ∧ s + &(n + 1) ≠ &0",
			ByArith(
				rePositive,
				complex_field.PartsAdd.At(s, top),
				complex_field.PartsOfReal.At(a.TermAs[Real]("&(n + 1)")),
				complex_field.PartsOfReal.At(a.TermAs[Real]("&0"))))
		shifted := a.Have(
			"s + 1 lies in the right half-plane too",
			"&0 < re(s + &1)",
			ByArith(
				rePositive,
				complex_field.PartsAdd.At(s, one),
				complex_field.PartsOfReal.At(a.TermAs[Real]("&1"))))
		power := a.Have(
			"n^(s+1) = n·n^s",
			"complex_cpow(&n, s + &1) = &n * complex_cpow(&n, s)",
			Derive(func(b *Argument) {
				b.Cases(b.TermAs[Bool]("0 < n"))
				b.When(
					"for n > 0 the exponents add",
					func(c *Argument, positive Fact) {
						base := c.Have(
							"n is a positive real",
							"&0 < &n",
							ByArith(positive))
						c.Show(
							"n^(s+1) = n^s·n^1",
							ByArith(
								base,
								complex_cpow.CpowAdd.At(c.TermAs[Real]("&n"), s, one),
								complex_cpow.CpowNat.At(c.TermAs[Real]("&n"), c.TermAs[Nat]("1"))))
					})
				b.Otherwise(
					"at n = 0 both sides vanish, the exponent s + 1 not being zero",
					func(c *Argument, notPositive Fact) {
						zero := c.Have(
							"n is 0",
							"n = 0",
							ByArith(notPositive))
						exponent := c.Have(
							"s + 1 is not zero",
							"s + &1 ≠ &0",
							ByArith(
								rePositive,
								complex_field.PartsAdd.At(s, one),
								complex_field.PartsOfReal.At(c.TermAs[Real]("&1")),
								complex_field.PartsOfReal.At(c.TermAs[Real]("&0"))))
						c.Show(
							"a nonzero power of 0 is 0",
							ByArith(
								zero,
								exponent,
								complex_cpow.ComplexCpowDef.At(c.TermAs[Complex]("&n"), c.TermAs[Complex]("s + &1"))))
					})
			}))
		relation := a.Have(
			"s·(s + 1)(s + 2)…(s + 1 + n) and (s + n + 1)·s(s + 1)…(s + n) are both the product up to n + 1",
			"s * complex_rising(s + &1, n + 1) = (s + &(n + 1)) * complex_rising(s, n + 1)",
			ByArith(
				complex_field.ComplexRisingShift.At(s, a.TermAs[Nat]("n + 1")),
				complex_field.ComplexRisingSucc.At(s, a.TermAs[Nat]("n + 1"))))
		a.Do(Simp(Fwd(GammaPartialDef)), power.Rw())
		a.Show(
			"clear the two products by their relation",
			ByArith(
				nonzero,
				GroupPremises(rePositive, RisingNonzero.At(s, a.TermAs[Nat]("n + 1"))),
				GroupPremises(shifted, RisingNonzero.At(a.TermAs[Complex]("s + &1"), a.TermAs[Nat]("n + 1"))),
				Scaled(
					a.TermAs[Complex]("complex_of_real(&n) * "+
						"complex_of_real(&factorial(n)) * "+
						"complex_cpow(&n, s) / "+
						"(complex_rising(s + &1, n + 1) * (s + &(n + 1)) * complex_rising(s, n + 1))"),
					relation)))
	}),
})}

// EulerWeightGap — on (0, n] the integrands t^(s−1)(1 − t/n)^n and
// t^(s−1)e^(−t) differ by at most (2(σ + 1))^(σ+1)·e^(−t/2)/n: the weights
// differ by at most t²e^(−t)/n (real_exp_log.ExpPowerApproximation), t^(σ−1)·t² = t^(σ+1),
// and t^(σ+1) ≤ (2(σ + 1))^(σ+1)·e^(t/2) (real_rpow.RpowExpDomination).
var EulerWeightGap = eulerWeightGapThm{family.Add(registry.ProofEntry{
	Name: "EulerWeightGap",
	Key:  "prop_588aef898536513c",
	Build: family.Theorem(Statement{
		Binders:    "∀s:complex. ∀n:num. ∀t:real.",
		Hypotheses: []string{"&0 < re(s)", "0 < n", "&0 < t", "t ≤ &n"},
		Conclusion: "|complex_cpow(&t, s - &1) * &((&1 - t / &n) ^ n) - " +
			"    complex_cpow(&t, s - &1) * &exp(-t)| ≤ " +
			"«bound» * real_rpow(&n, -&1) * exp(-t / &2)",
		Abbrev: Abbrev{
			{Name: "bound", Text: "real_rpow(&2 * (re(s) + &1), re(s) + &1)"},
		},
	}, func(
		a *Argument,
		s *Expr[Complex],
		n *Expr[Nat],
		t *Expr[Real],
		rePositive, nPositive, tPositive, below Fact,
	) {
		factored := a.Have(
			"the difference is t^(s−1) times the difference of the weights",
			"complex_cpow(&t, s - &1) * &((&1 - t / &n) ^ n) - complex_cpow(&t, s - &1) * &exp(-t) = "+
				"complex_cpow(&t, s - &1) * &((&1 - t / &n) ^ n - exp(-t))",
			Simp(Fwd(complex_field.OfRealSub)),
			ByArith())
		weights := a.Have(
			"the weights differ by at most t²e^(−t)/n",
			"&0 ≤ exp(-t) - (&1 - t / &n) ^ n ∧ exp(-t) - (&1 - t / &n) ^ n ≤ t ^ 2 * exp(-t) / &n",
			ByArith(below, tPositive, nPositive, real_exp_log.ExpPowerApproximation.At(n, t)))
		modulus := a.Have(
			"|t^(s−1)| = t^(σ−1), and t^(σ−1)·t² = t^(σ+1)",
			"|complex_cpow(&t, s - &1)| = real_rpow(t, re(s) - &1) ∧ "+
				"real_rpow(t, re(s) - &1) * t ^ 2 = real_rpow(t, re(s) + &1)",
			ByArith(
				tPositive,
				rePositive,
				complex_cpow.AbsCpow.At(t, a.TermAs[Complex]("s - &1")),
				complex_field.PartsSub.At(s, a.TermAs[Complex]("complex_of_real(&1)")),
				complex_field.PartsOfReal.At(a.TermAs[Real]("&1")),
				real_rpow.RpowAdd.At(t, a.TermAs[Real]("re(s) - &1"), a.TermAs[Real]("&2")),
				real_rpow.RpowNat.At(t, a.TermAs[Nat]("2"))))
		parts := a.Conjuncts(
			modulus,
			"|t^(s−1)| = t^(σ−1)",
			"t^(σ−1)·t² = t^(σ+1)")
		halves := a.Have(
			"e^(t/2)·e^(−t) = e^(−t/2)",
			"exp(t / &2) * exp(-t) = exp(-t / &2)",
			ByArith(real_exp_log.ExpAdd.At(a.TermAs[Real]("t / &2"), a.TermAs[Real]("-t"))))
		dominated := a.Have(
			"t^(σ+1)e^(−t) ≤ (2(σ + 1))^(σ+1)·e^(−t/2)",
			"real_rpow(t, re(s) + &1) * exp(-t) ≤ «bound» * exp(-t / &2)",
			halves.RwRev(),
			ByArith(
				tPositive,
				rePositive,
				real_rpow.RpowExpDomination.At(a.TermAs[Real]("re(s) + &1"), t),
				real_exp_log.ExpPositive.At(a.TermAs[Real]("-t"))))
		scaled := a.Have(
			"multiply the weight bound by t^(σ−1) ≥ 0",
			"real_rpow(t, re(s) - &1) * (exp(-t) - (&1 - t / &n) ^ n) ≤ "+
				"real_rpow(t, re(s) + &1) * (exp(-t) / &n)",
			parts[1].RwRev(),
			ByArith(weights, real_rpow.RpowNonneg.At(t, a.TermAs[Real]("re(s) - &1"))))
		divided := a.Have(
			"divide the domination by n",
			"real_rpow(t, re(s) + &1) * (exp(-t) / &n) ≤ «bound» * real_rpow(&n, -&1) * exp(-t / &2)",
			ByArith(
				nPositive,
				dominated,
				real_rpow.RpowNeg.At(a.TermAs[Real]("&n"), a.TermAs[Real]("&1")),
				real_rpow.RpowOneExponent.At(a.TermAs[Real]("&n"))))
		a.Show(
			"the modulus of the difference is t^(σ−1) times the weight gap; chain the bounds",
			factored.Rw(),
			ByArith(parts[0], weights, scaled, divided))
	}),
})}

// EulerMellinGap — the approximant Γₙ₊₁(s) is within
// (n + 1)^(−σ)/σ + 2(2(σ + 1))^(σ+1)/(n + 1) of the gamma integral cut off at
// 1/(n + 1) and n + 1. With N = n + 1 and c = 1/N, EulerCutoffError puts Γ_N(s)
// within c^σ/σ = N^(−σ)/σ of ∫_c^N t^(s−1)(1 − t/N)^N dt, and EulerWeightGap
// bounds that integral's distance to ∫_c^N t^(s−1)e^(−t) dt by the integral
// of (2(σ + 1))^(σ+1)e^(−t/2)/N.
var EulerMellinGap = eulerMellinGapThm{family.Add(registry.ProofEntry{
	Name: "EulerMellinGap",
	Key:  "prop_bd08aaeb02f62f92",
	Build: family.Theorem(Statement{
		Binders:    "∀s:complex. ∀n:num.",
		Hypotheses: []string{"&0 < re(s)"},
		Conclusion: "|gamma_partial(s, n + 1) - gamma_cutoff(s, n)| ≤ " +
			"real_inv(re(s)) * real_rpow(&(n + 1), -re(s)) + &2 * «bound» * real_rpow(&(n + 1), -&1)",
		Abbrev: Abbrev{
			{Name: "mellin", Text: "λt:real. complex_cpow(&t, s - &1) * &exp(-t)"},
			{Name: "bound", Text: "real_rpow(&2 * (re(s) + &1), re(s) + &1)"},
			{Name: "cutoff", Text: "λt:real. complex_cpow(&t, s - &1) * &((&1 - t / &suc(n)) ^ suc(n))"},
		},
	}, func(arg *Argument, s *Expr[Complex], n *Expr[Nat], rePositive Fact) {
		arg.Do(Simp(Fwd(GammaCutoffDef)), Simp(Rev(nat_arith.Add1)))
		N := arg.TermAs[Real]("&suc(n)")
		c := arg.TermAs[Real]("&1 / &suc(n)")
		cutoff := arg.TermAs[Fun[Real, Complex]]("«cutoff»")
		mellin := arg.TermAs[Fun[Real, Complex]]("«mellin»")
		positions := arg.Have(
			"0 < 1/N ≤ 1 ≤ N",
			"0 < suc(n) ∧ &0 < &1 / &suc(n) ∧ &1 / &suc(n) ≤ &1 ∧ &1 ≤ &suc(n) ∧ &1 / &suc(n) ≤ &suc(n)",
			ByArith())
		approximant := arg.Have(
			"Γ_N(s) is within N^(−σ)/σ of the polynomially weighted integral",
			"|gamma_partial(s, suc(n)) - complex_integral(«cutoff», &1 / &suc(n), &suc(n))| ≤ "+
				"real_rpow(&suc(n), -re(s)) / re(s)",
			ByArith(
				rePositive,
				positions,
				EulerCutoffError.At(s, arg.TermAs[Nat]("suc(n)"), c),
				real_rpow.RpowInvBase.At(N, arg.TermAs[Real]("re(s)")),
				real_rpow.RpowNeg.At(N, arg.TermAs[Real]("re(s)"))))
		rates := arg.Have(
			"both weights are differentiable on ⟦1/N, N⟧",
			Statement{
				Binders:    "∀t:real.",
				Hypotheses: []string{"&1 / &suc(n) ≤ t", "t ≤ &suc(n)"},
				Conclusion: "real_derivative_at(λx:real. (&1 - x / &suc(n)) ^ suc(n), " +
					"    t, " +
					"    -(&suc(n) * (&1 - t / &suc(n)) ^ (suc(n) - 1) / &suc(n))) ∧ " +
					"real_derivative_at(λu:real. exp(-u), t, -exp(-t))",
			},
			Derive(func(b *Argument) {
				t := b.FixAs[Real]()
				b.Assume()
				b.Show(
					"the weight derivatives hold everywhere",
					ByArith(
						positions,
						WeightPowerDerivative.At(N, t, b.TermAs[Nat]("suc(n)")),
						real_exp_log.ExpNegDerivative.At(t)))
			}))
		integrals := arg.Have(
			"both integrals exist",
			"complex_has_integral(«cutoff», "+
				"    &1 / &suc(n), "+
				"    &suc(n), "+
				"    complex_integral(«cutoff», &1 / &suc(n), &suc(n))) ∧ "+
				"complex_has_integral(«mellin», "+
				"    &1 / &suc(n), "+
				"    &suc(n), "+
				"    complex_integral(«mellin», &1 / &suc(n), &suc(n)))",
			By(
				rates,
				positions,
				CpowWeightIntegrable.At(
					arg.TermAs[Complex]("s - &1"),
					arg.TermAs[Fun[Real, Real]]("λx:real. (&1 - x / &suc(n)) ^ suc(n)"),
					arg.TermAs[Fun[Real, Real]]("λt:real. -(&suc(n) * (&1 - t / &suc(n)) ^ (suc(n) - 1) / &suc(n))"),
					c,
					N),
				CpowWeightIntegrable.At(
					arg.TermAs[Complex]("s - &1"),
					arg.TermAs[Fun[Real, Real]]("λu:real. exp(-u)"),
					arg.TermAs[Fun[Real, Real]]("λt:real. -exp(-t)"),
					c,
					N)))
		dominated := arg.Have(
			"the integrands differ by at most (2(σ + 1))^(σ+1)·e^(−t/2)/N",
			Statement{
				Binders:    "∀t:real.",
				Hypotheses: []string{"&1 / &suc(n) ≤ t", "t ≤ &suc(n)"},
				Conclusion: "|«cutoff»(t) - «mellin»(t)| ≤ «bound» * real_rpow(&suc(n), -&1) * exp(-t / &2)",
			},
			Derive(func(b *Argument) {
				t := b.FixAs[Real]()
				inside := b.Assume()
				b.Show(
					"t^(s−1)(1 − t/N)^N and t^(s−1)e^(−t) differ by at most (2(σ + 1))^(σ+1)·e^(−t/2)/N",
					ByArith(rePositive, inside, positions, EulerWeightGap.At(s, b.TermAs[Nat]("suc(n)"), t)))
			}))
		polynomial := arg.TermAs[Complex]("complex_integral(«cutoff», &1 / &suc(n), &suc(n))")
		exponential := arg.TermAs[Complex]("complex_integral(«mellin», &1 / &suc(n), &suc(n))")
		weightGap := arg.Have(
			"so the two integrals differ by at most 2(2(σ + 1))^(σ+1)/N·(e^(−c/2) − e^(−N/2))",
			"|complex_integral(«cutoff», &1 / &suc(n), &suc(n)) - "+
				"    complex_integral(«mellin», &1 / &suc(n), &suc(n))| ≤ "+
				"&2 * («bound» * real_rpow(&suc(n), -&1)) * (exp(-(&1 / &suc(n)) / &2) - exp(-&suc(n) / &2))",
			By(
				dominated,
				positions,
				integrals,
				path_integral.ComplexHasIntegralSub.At(cutoff, mellin, c, N, polynomial, exponential),
				path_integral.IntegralBoundByHalfExp.At(
					arg.TermAs[Fun[Real, Complex]]("λt:real. «cutoff»(t) - «mellin»(t)"),
					arg.TermAs[Real]("«bound» * real_rpow(&suc(n), -&1)"),
					c,
					N,
					arg.TermAs[Complex](
						"complex_integral(«cutoff», &1 / &suc(n), &suc(n)) - "+
							"complex_integral(«mellin», &1 / &suc(n), &suc(n))"))))
		bracket := arg.Have(
			"e^(−c/2) − e^(−N/2) ≤ 1, and the constant is nonnegative",
			"exp(-(&1 / &suc(n)) / &2) - exp(-&suc(n) / &2) ≤ &1 ∧ &0 ≤ «bound» * real_rpow(&suc(n), -&1)",
			ByArith(
				positions,
				real_exp_log.ExpLessIff.At(arg.TermAs[Real]("-(&1 / &suc(n)) / &2"), arg.TermAs[Real]("&0")),
				real_exp_log.ExpZero,
				real_exp_log.ExpPositive.At(arg.TermAs[Real]("-&suc(n) / &2")),
				real_rpow.RpowNonneg.At(arg.TermAs[Real]("&2 * (re(s) + &1)"), arg.TermAs[Real]("re(s) + &1")),
				real_rpow.RpowNonneg.At(N, arg.TermAs[Real]("-&1"))))
		arg.Show(
			"the triangle inequality through the polynomially weighted integral",
			ByArith(
				approximant,
				weightGap,
				rePositive,
				bracket,
				complex_abs.AbsSubTriangle.At(
					arg.TermAs[Complex]("gamma_partial(s, suc(n))"), polynomial, exponential)))
	}),
})}

// EulerGammaBound — for σ = Re s > 0 the Euler approximants Γₙ(s) tend to the
// gamma integral, and |Γₙ(s)|·|s|·e^(σ + |s|²) ≥ 1. The cut-off gamma
// integrals converge (MellinIntegralConverges), so their limit is the value
// gamma_mellin(s) chooses; Γₙ₊₁(s) lies within a rate tending to 0 of the n-th
// of them (EulerMellinGap), so the approximants share that limit; the lower
// bound is EulerApproximantBound.
var EulerGammaBound = eulerGammaBoundThm{family.Add(registry.ProofEntry{
	Name: "EulerGammaBound",
	Key:  "prop_4921f2cd94705332",
	Reading: "For σ = Re s > 0 the Euler approximants tend to the gamma " +
		"integral and their reciprocal moduli are bounded by ∣s∣ exp(σ + ∣s∣²).",
	Build: family.Theorem(Statement{
		Binders: "∀s:complex.",
		Hypotheses: []string{
			"&0 < re(s)",
		},
		Conclusion: "(λn:num. gamma_partial(s, n)) ⟶ gamma_mellin(s) ∧ " +
			"(∀n:num. 0 < n ⇒ &1 ≤ |gamma_partial(s, n)| * |s| * exp(re(s) + |s| ^ 2))",
	}, func(a *Argument, s *Expr[Complex], rePositive Fact) {
		σ := a.TermAs[Real]("re(s)")
		integrals := a.TermAs[Fun[Nat, Complex]]("λn:num. gamma_cutoff(s, n)")
		converges := a.Have(
			"the cut-off gamma integrals converge",
			"∃L:complex. (λn:num. gamma_cutoff(s, n)) ⟶ L",
			By(rePositive, MellinIntegralConverges.At(s)))
		chosen := a.Have(
			"so they tend to gamma_mellin(s), the limit its definition chooses",
			"(λn:num. gamma_cutoff(s, n)) ⟶ gamma_mellin(s)",
			By(converges, GammaMellinDef.At(s)))
		gap := a.TermAs[Fun[Nat, Real]](
			"λn:num. " +
				"    real_inv(re(s)) * real_rpow(&(n + 1), -re(s)) + " +
				"    &2 * real_rpow(&2 * (re(s) + &1), re(s) + &1) * real_rpow(&(n + 1), -&1)")
		limit := a.Have(
			"Γₙ₊₁(s) lies within a vanishing rate of the n-th "+
				"integral, so the approximants tend to gamma_mellin(s)",
			"(λn:num. gamma_partial(s, n)) ⟶ gamma_mellin(s)",
			By(
				rePositive,
				chosen,
				real_rpow.PowerRateTendsToZero.At(
					σ, a.TermAs[Real]("&2 * real_rpow(&2 * (re(s) + &1), re(s) + &1)")),
				At(EulerMellinGap, s),
				complex_topology.LimitShiftedSqueeze.At(
					a.TermAs[Fun[Nat, Complex]]("λn:num. gamma_partial(s, n)"),
					integrals,
					gap,
					a.TermAs[Complex]("gamma_mellin(s)"))))
		a.Show(
			"and 1 ≤ |Γₙ(s)|·|s|·e^(σ+|s|²) bounds the reciprocal moduli",
			By(limit, rePositive, At(EulerApproximantBound, s)))
	}),
})}
