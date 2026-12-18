// calculus.go — the power x^w of a positive x as a function of its exponent,
// close to its tangent, and the integral of t^(s−1) over an interval to the
// right of zero.

package complex_cpow

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/complex/cauchy_integral"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_abs"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_derivative"
	"github.com/euc-ai/xugo/library/proofs/complex/path_integral"
	"github.com/euc-ai/xugo/library/proofs/real/real_exp_log"
	"github.com/euc-ai/xugo/library/proofs/real/real_rpow"
	"github.com/euc-ai/xugo/library/proofs/real/real_sgn_abs"
	"github.com/euc-ai/xugo/library/proofs/real/real_topology"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/registry"
)

// CpowExponentRemainder — the power x^w of a positive x, as a function of its
// exponent, is within 2e^(Re w·log x + |log x|)·|h|² of its tangent
// x^w + x^w·log x·h at w + h, for |h| ≤ 1/2: on the disc |z − w| < 1 the
// entire function z ↦ x^z has modulus x^(Re z) ≤ e^(Re w·log x + |log x|), and
// the Cauchy estimate bounds its tangent remainder.
var CpowExponentRemainder = cpowExponentRemainderThm{family.Add(registry.ProofEntry{
	Name: "CpowExponentRemainder",
	Key:  "prop_923a77d4dbdc042d",
	Build: family.Theorem(Statement{
		Binders:    "∀x:real. ∀w h:complex.",
		Hypotheses: []string{"&0 < x", "|h| ≤ &1 / &2"},
		Conclusion: "|complex_cpow(&x, w + h) - " +
			"    complex_cpow(&x, w) - " +
			"    complex_cpow(&x, w) * &log(x) * h| ≤ " +
			"&2 * exp(re(w) * log(x) + |log(x)|) * |h| ^ 2",
	}, func(a *Argument, x *Expr[Real], w, h *Expr[Complex], positive, small Fact) {
		power := a.TermAs[Fun[Complex, Complex]]("λv:complex. complex_cpow(&x, v)")
		disc := a.TermAs[Set[Complex]]("{z:complex | |z - w| < &1}")
		bound := a.TermAs[Real]("exp(re(w) * log(x) + |log(x)|)")
		bounded := a.Have(
			"on the disc |z − w| < 1, |x^z| = e^(Re z·log x) is at most e^(Re w·log x + |log x|)",
			"∀z:complex. |z - w| < &1 ⇒ |complex_cpow(&x, z)| ≤ exp(re(w) * log(x) + |log(x)|)",
			Derive(func(b *Argument) {
				z := b.FixAs[Complex]("z")
				near := b.Assume()
				exponent := b.Have(
					"Re z·log x exceeds Re w·log x by at most |Re z − Re w|·|log x| ≤ |log x|",
					"re(z) * log(x) ≤ re(w) * log(x) + |log(x)|",
					ByArith(
						near,
						complex_abs.PartsNonexpanding.At(z, w),
						real_sgn_abs.AbsMul.At(b.TermAs[Real]("re(z) - re(w)"), b.TermAs[Real]("log(x)"))))
				b.Show(
					"the exponential is increasing",
					ByArith(
						exponent,
						positive,
						AbsCpow.At(x, z),
						real_rpow.RpowExp.At(x, b.TermAs[Real]("re(z)")),
						real_exp_log.ExpLessIff.At(
							b.TermAs[Real]("re(w) * log(x) + |log(x)|"), b.TermAs[Real]("re(z) * log(x)"))))
			}))
		holomorphic := a.Have(
			"z ↦ x^z is holomorphic on the disc, being entire",
			"holomorphic_on({z:complex | |z - w| < &1}, λv:complex. complex_cpow(&x, v))",
			By(
				positive,
				CpowHolomorphicExponent.At(x),
				set_order.SubsetUniv.At(disc),
				complex_derivative.HolomorphicOnSubset.At(a.TermAs[Set[Complex]]("𝕌"), disc, power)))
		remainder := a.Have(
			"the Cauchy estimate on the unit disc, the derivative at w being x^w·log x",
			"|complex_cpow(&x, w + h) - complex_cpow(&x, w) - complex_cpow(&x, w) * &log(x) * h| ≤ "+
				"&2 * exp(re(w) * log(x) + |log(x)|) * (|h| * |h|) / (&1 * &1)",
			By(
				holomorphic,
				bounded,
				small,
				positive,
				CpowDerivativeExponent.At(x, w),
				cauchy_integral.TangentRemainderBound.At(
					power, w, a.TermAs[Complex]("complex_cpow(&x, w) * &log(x)"), h, a.TermAs[Real]("&1"), bound)))
		a.Show(
			"over the unit radius that is 2e^(Re w·log x + |log x|)·|h|²",
			ByArith(remainder))
	}),
})}

// CpowIntegral — for 0 < c ≤ N, s·∫_c^N t^(s−1) dt = N^s − c^s: t^(s−1) is
// continuous on ⟦c, N⟧, so integrable, and t^s is a primitive of s·t^(s−1)
// there, so Newton–Leibniz evaluates the scaled integral.
var CpowIntegral = cpowIntegralThm{family.Add(registry.ProofEntry{
	Name: "CpowIntegral",
	Key:  "prop_69b6064dd6009b37",
	Build: family.Theorem(Statement{
		Binders:    "∀s:complex. ∀c N:real.",
		Hypotheses: []string{"&0 < c", "c ≤ N"},
		Conclusion: "s * complex_integral(λt:real. complex_cpow(&t, s - &1), c, N) = " +
			"complex_cpow(&N, s) - complex_cpow(&c, s)",
	}, func(arg *Argument, s *Expr[Complex], c, N *Expr[Real], positive, ordered Fact) {
		power := arg.TermAs[Fun[Real, Complex]]("λt:real. complex_cpow(&t, s - &1)")
		primitive := arg.TermAs[Fun[Real, Complex]]("λu:real. complex_cpow(&u, s)")
		interval := arg.TermAs[Set[Real]]("⟦c, N⟧")
		rates := arg.Have(
			"on ⟦c, N⟧ the base is positive, so t^s and t^(s−1) are differentiable",
			Statement{
				Binders:    "∀t:real.",
				Hypotheses: []string{"t ∈ ⟦c, N⟧"},
				Conclusion: "path_derivative_at(λu:real. complex_cpow(&u, s), t, s * complex_cpow(&t, s - &1)) ∧ " +
					"path_derivative_at(λu:real. complex_cpow(&u, s - &1), " +
					"    t, " +
					"    (s - &1) * complex_cpow(&t, s - &1 - &1))",
			},
			Derive(func(b *Argument) {
				t := b.FixAs[Real]()
				inside := b.Assume()
				b.Show(
					"the power rule at t > 0",
					ByArith(
						positive,
						inside,
						real_topology.ClosedIntervalMembership.At(t, c, N),
						CpowPathDerivative.At(t, s),
						CpowPathDerivative.At(t, arg.TermAs[Complex]("s - &1"))))
			}))
		continuous := arg.Have(
			"so both have continuous real and imaginary parts on ⟦c, N⟧",
			"(real_continuous_on(⟦c, N⟧, λt:real. re(complex_cpow(&t, s))) ∧ "+
				"    real_continuous_on(⟦c, N⟧, λt:real. im(complex_cpow(&t, s)))) ∧ "+
				"real_continuous_on(⟦c, N⟧, λt:real. re(complex_cpow(&t, s - &1))) ∧ "+
				"real_continuous_on(⟦c, N⟧, λt:real. im(complex_cpow(&t, s - &1)))",
			By(
				rates,
				path_integral.PathDerivativeContinuousOn.At(
					primitive, arg.TermAs[Fun[Real, Complex]]("λt:real. s * complex_cpow(&t, s - &1)"), interval),
				path_integral.PathDerivativeContinuousOn.At(
					power,
					arg.TermAs[Fun[Real, Complex]]("λt:real. (s - &1) * complex_cpow(&t, s - &1 - &1)"),
					interval)))
		I, integral := arg.ObtainAs[Complex](
			"t^(s−1), being continuous, has an integral over ⟦c, N⟧",
			"∃I:complex. complex_has_integral(λt:real. complex_cpow(&t, s - &1), c, N, I)",
			By(ordered, continuous, path_integral.ComplexContinuousIntegrable.At(power, c, N)),
			Named("I"))
		inside := arg.Have(
			"inside ⟦c, N⟧, t^s has derivative s·t^(s−1)",
			Statement{
				Binders:    "∀t:real.",
				Hypotheses: []string{"c < t ∧ t < N"},
				Conclusion: "path_derivative_at(λu:real. complex_cpow(&u, s), t, s * complex_cpow(&t, s - &1))",
			},
			Derive(func(b *Argument) {
				t := b.FixAs[Real]()
				between := b.Assume()
				b.Show(
					"t lies in ⟦c, N⟧",
					ByArith(rates.At(t), between, real_topology.ClosedIntervalMembership.At(t, c, N)))
			}))
		scaled := arg.TermAs[Complex]("s * I")
		arg.Show(
			"Newton–Leibniz for the primitive t^s, and the integral is the value of complex_integral",
			By(
				inside,
				continuous,
				integral,
				path_integral.ComplexHasIntegralScale.At(power, c, N, s, I),
				path_integral.ComplexNewtonLeibniz.At(
					primitive, arg.TermAs[Fun[Real, Complex]]("λt:real. s * complex_cpow(&t, s - &1)"), c, N, scaled),
				path_integral.ComplexHasIntegralValue.At(power, c, N, I)))
	}),
})}
