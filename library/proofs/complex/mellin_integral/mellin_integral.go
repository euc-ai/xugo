package mellin_integral

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_abs"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_cpow"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_derivative"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_exp"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_field"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_topology"
	"github.com/euc-ai/xugo/library/proofs/complex/holomorphic_integral"
	"github.com/euc-ai/xugo/library/proofs/measure/complex_measure_integral"
	"github.com/euc-ai/xugo/library/proofs/measure/euclidean_integral"
	"github.com/euc-ai/xugo/library/proofs/measure/measure_space"
	"github.com/euc-ai/xugo/library/proofs/real/real_exp_log"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_rpow"
	"github.com/euc-ai/xugo/library/proofs/real/real_sgn_abs"
	"github.com/euc-ai/xugo/library/proofs/sets/sigma_algebra"
	"github.com/euc-ai/xugo/library/proofs/topology/topological_space"
	"github.com/euc-ai/xugo/library/registry"
)

// MellinKernelDerivative — for q > 0 the Mellin kernel s ↦ a·q^s has
// derivative a·q^s·log q, and the moduli of the kernel and of its derivative
// add up to |a|·exp(Re s·log q)·(1 + |log q|).
var MellinKernelDerivative = mellinKernelDerivativeThm{family.Add(registry.ProofEntry{
	Name: "MellinKernelDerivative",
	Key:  "prop_e088bfbb147a5e0d",
	Build: family.Theorem(Statement{
		Binders:    "∀q:real. ∀a s:complex.",
		Hypotheses: []string{"&0 < q"},
		Conclusion: "complex_derivative_at(λz:complex. a * «power»(z), " +
			"    s, " +
			"    a * («power»(s) * complex_of_real(log(q)))) ∧ " +
			"|a * «power»(s)| + |a * («power»(s) * complex_of_real(log(q)))| = " +
			"|a| * exp(re(s) * log(q)) * (&1 + |log(q)|)",
		Abbrev: Abbrev{
			{Name: "power", Text: "λz:complex. complex_cpow(complex_of_real(q), z)"},
		},
	}, func(arg *Argument, q *Expr[Real], a, s *Expr[Complex], qPositive Fact) {
		derivative := arg.Have(
			"so a·q^s has derivative a·q^s·log q",
			"complex_derivative_at(λz:complex. a * «power»(z), s, a * («power»(s) * complex_of_real(log(q))))",
			By(
				qPositive,
				At(complex_cpow.CpowDerivativeExponent, q, s),
				At(
					complex_derivative.DerivativeScale,
					arg.TermAs[Fun[Complex, Complex]]("«power»"),
					s,
					arg.TermAs[Complex]("«power»(s) * complex_of_real(log(q))"),
					a)))
		modulus := arg.Have(
			"|q^s| = exp(Re s·log q)",
			"|«power»(s)| = exp(re(s) * log(q))",
			By(
				Normalized,
				qPositive,
				At(complex_cpow.AbsCpow, q, s),
				At(real_rpow.RealRpowDef, q, arg.TermAs[Real]("re(s)"))))
		derivativeModulus := arg.Have(
			"|a·q^s·log q| = |a|·|q^s|·|log q|",
			"|a * («power»(s) * complex_of_real(log(q)))| = |a| * (|«power»(s)| * |log(q)|)",
			By(
				At(complex_abs.AbsMul, a, arg.TermAs[Complex]("«power»(s) * complex_of_real(log(q))")),
				At(
					complex_abs.AbsMul,
					arg.TermAs[Complex]("«power»(s)"),
					arg.TermAs[Complex]("complex_of_real(log(q))")),
				At(complex_abs.AbsOfReal, arg.TermAs[Real]("log(q)"))))
		arg.Show(
			"and with |a·q^s| = |a|·|q^s| the two moduli add up as stated",
			ByArith(
				derivative,
				modulus,
				derivativeModulus,
				At(complex_abs.AbsMul, a, arg.TermAs[Complex]("«power»(s)"))))
	}),
})}

// HolomorphicMellinIntegral — the Mellin integral s ↦ ∫ a(x)·q(x)^s dμ is
// entire when q > 0 on Ω, log q ≥ 0 wherever a ≠ 0, the kernel and its
// s-derivative are measurable, and for every real M the bound
// |a|·exp(M·log q)·(1 + |log q|) has an integrable majorant. On the disc of
// radius 1 about z the kernel and its derivative are dominated by the majorant
// at Re z + 1, so the integral is differentiable under the integral sign.
var HolomorphicMellinIntegral = holomorphicMellinIntegralThm{family.Add(registry.ProofEntry{
	Name: "HolomorphicMellinIntegral",
	Key:  "prop_8c78af2698456dc0",
	Build: family.Theorem(Statement{
		Binders: "∀Ω:set(A). " +
			"∀S:set(set(A)). " +
			"∀μ:(set(A) → extended_nonneg_real). " +
			"∀a:(A → complex). " +
			"∀q:(A → real).",
		Hypotheses: []string{
			"measure_on(Ω, S, μ)",
			"∀x:A. x ∈ Ω ⇒ &0 < q(x) ∧ (a(x) ≠ &0 ⇒ &0 ≤ log(q(x)))",
			"∀s:complex. " +
				"    complex_measurable(Ω, S, λx:A. «kernel»(s, x)) ∧ " +
				"    complex_measurable(Ω, S, λx:A. «derivative»(s, x))",
			"∀M:real. ∃g:(A → real). real_integrable(Ω, S, μ, g) ∧ (∀x:A. x ∈ Ω ⇒ «bound»(M, x) ≤ g(x))",
		},
		Conclusion: "holomorphic_on(𝕌, " +
			"    λs:complex. complex_measure_integral(Ω, S, μ, λx:A. «kernel»(s, x)))",
		Abbrev: Abbrev{
			{Name: "kernel", Text: "λs:complex. λx:A. a(x) * complex_cpow(complex_of_real(q(x)), s)"},
			{Name: "derivative", Text: "λs:complex. λx:A. " +
				"    a(x) * (complex_cpow(complex_of_real(q(x)), s) * complex_of_real(log(q(x))))"},
			{Name: "bound", Text: "λM:real. λx:A. |a(x)| * exp(M * log(q(x))) * (&1 + |log(q(x))|)"},
		},
	}, func(
		arg *Argument,
		Ω *Expr[Set[A]],
		S *Expr[Set[Set[A]]],
		μ Term,
		a *Arrow[A, Complex],
		q *Arrow[A, Real],
		measure, positive, measurable, bounds Fact,
	) {
		open := arg.Have(
			"ℂ is open in itself",
			"𝕌 ∈ complex_topology",
			By(
				complex_topology.ComplexTopologySpace,
				topological_space.SpaceOpen.Read(complex_topology.ComplexTopology)))
		null := arg.Have(
			"the empty set is a measurable null set",
			"∅⟨A:A⟩ ∈ S ∧ μ(∅⟨A:A⟩) = extended_of_real(&0)",
			By(measure, measure_space.MeasureOn, sigma_algebra.SigmaFiniteOperations))
		differentiable := arg.Have(
			"at each point of Ω the kernel is differentiable in s",
			Statement{
				Binders:    "∀x:A. ∀z:complex.",
				Hypotheses: []string{"x ∈ Ω ∖ ∅", "z ∈ 𝕌"},
				Conclusion: "complex_derivative_at(λs:complex. «kernel»(s, x), z, «derivative»(z, x))",
			},
			Derive(func(b *Argument) {
				b.FixAs[A]("x")
				z := b.FixAs[Complex]("z")
				where := b.Assume()
				xIn := b.Have(
					"x lies in Ω",
					"x ∈ Ω",
					BySets(where))
				b.Show(
					"where q(x) > 0, the Mellin kernel has its derivative",
					By(positive, xIn, At(MellinKernelDerivative, b.TermAs[Real]("q(x)"), b.TermAs[Complex]("a(x)"), z)))
			}))
		dominated := arg.Have(
			"on a disc about each z the kernel and its derivative have an integrable majorant",
			Statement{
				Binders:    "∀z:complex.",
				Hypotheses: []string{"z ∈ 𝕌"},
				Conclusion: "∃r:real. ∃g:(A → real). " +
					"    &0 < r ∧ " +
					"    real_integrable(Ω, S, μ, g) ∧ " +
					"    (∀s:complex. ∀x:A. |s - z| ≤ r ∧ x ∈ Ω ∖ ∅ ⇒ |«kernel»(s, x)| + |«derivative»(s, x)| ≤ g(x))",
			},
			Derive(func(b *Argument) {
				z := b.FixAs[Complex]("z")
				b.Assume()
				g, majorant := b.ObtainAs[Fun[A, Real]](
					"choose an integrable majorant of the bound at Re z + 1",
					"∃g:(A → real). real_integrable(Ω, S, μ, g) ∧ (∀x:A. x ∈ Ω ⇒ «bound»(re(z) + &1, x) ≤ g(x))",
					By(bounds),
					Named("g"))
				disc := b.Have(
					"on the disc |s − z| ≤ 1 the kernel and its derivative are dominated by g",
					"∀s:complex. ∀x:A. |s - z| ≤ &1 ∧ x ∈ Ω ∖ ∅ ⇒ |«kernel»(s, x)| + |«derivative»(s, x)| ≤ g(x)",
					Derive(func(c *Argument) {
						s := c.FixAs[Complex]("s")
						c.FixAs[A]("x")
						near := c.Assume()
						xIn := c.Have(
							"x lies in Ω",
							"x ∈ Ω",
							BySets(near))
						exact := c.Have(
							"the two moduli add up to the bound at Re s",
							"|«kernel»(s, x)| + |«derivative»(s, x)| = «bound»(re(s), x)",
							By(positive, xIn, At(MellinKernelDerivative, c.TermAs[Real]("q(x)"), c.TermAs[Complex]("a(x)"), s)))
						majorized := c.Have(
							"the bound at Re z + 1 is at most g(x)",
							"«bound»(re(z) + &1, x) ≤ g(x)",
							By(majorant, xIn))
						c.Cases(c.TermAs[Bool]("a(x) = complex_of_real(&0)"))
						c.When(
							"where a(x) = 0 the bound vanishes",
							func(e *Argument, zero Fact) {
								e.Show(
									"so it is at most g(x)",
									ByArith(zero, exact, majorized, complex_abs.AbsOfReal, real_sgn_abs.AbsOfZero))
							})
						c.Otherwise(
							"where a(x) ≠ 0, log q(x) ≥ 0 and the bound grows with the exponent",
							func(e *Argument, nonzero Fact) {
								logNonnegative := e.Have(
									"log q(x) is nonnegative",
									"&0 ≤ log(q(x))",
									By(positive, xIn, nonzero))
								realPart := e.Have(
									"Re s ≤ Re z + 1",
									"re(s) ≤ re(z) + &1",
									ByArith(
										near,
										At(complex_abs.ReLessEqAbs, e.TermAs[Complex]("s - z")),
										At(complex_field.PartsSub, s, z),
										At(real_sgn_abs.AbsDominates, e.TermAs[Real]("re(s - z)"))))
								exponent := e.Have(
									"so Re s·log q(x) ≤ (Re z + 1)·log q(x)",
									"re(s) * log(q(x)) ≤ (re(z) + &1) * log(q(x))",
									By(realPart, logNonnegative, real_order_ring.LessEqMulRight))
								exponential := e.Have(
									"so exp(Re s·log q(x)) ≤ exp((Re z + 1)·log q(x))",
									"exp(re(s) * log(q(x))) ≤ exp((re(z) + &1) * log(q(x)))",
									ByArith(
										exponent,
										At(
											real_exp_log.ExpLessIff,
											e.TermAs[Real]("(re(z) + &1) * log(q(x))"),
											e.TermAs[Real]("re(s) * log(q(x))"))))
								scaled := e.Have(
									"and so after the factor |a(x)|",
									"|a(x)| * exp(re(s) * log(q(x))) ≤ |a(x)| * exp((re(z) + &1) * log(q(x)))",
									By(exponential, complex_abs.AbsNonneg, real_order_ring.LessEqMulLeft))
								factorNonnegative := e.Have(
									"1 + |log q(x)| is nonnegative",
									"&0 ≤ &1 + |log(q(x))|",
									ByArith(real_sgn_abs.AbsNonneg))
								grown := e.Have(
									"so the bound at Re s is at most the bound at Re z + 1",
									"«bound»(re(s), x) ≤ «bound»(re(z) + &1, x)",
									By(scaled, factorNonnegative, real_order_ring.LessEqMulRight))
								e.Show(
									"which is at most g(x)",
									ByArith(grown, exact, majorized))
							})
					}))
				b.Take(b.TermAs[Real]("&1"))
				b.Take(g)
				b.Show(
					"radius 1 and the majorant g serve",
					By(majorant, disc))
			}))
		arg.Show(
			"so the integral is differentiable under the integral sign at every point of ℂ",
			By(
				measure,
				open,
				null,
				differentiable,
				dominated,
				measurable,
				At(
					holomorphic_integral.HolomorphicIntegral.Inst[A](),
					Ω,
					S,
					μ,
					arg.TermAs[Set[Complex]]("𝕌"),
					arg.TermAs[Fun2[Complex, A, Complex]]("«kernel»"),
					arg.TermAs[Fun2[Complex, A, Complex]]("«derivative»"),
					arg.TermAs[Set[A]]("∅⟨A:A⟩"))))
	}),
})}

// EntireExponentialMellinIntegral — the integral of a(x)·exp(r(x)·s) over a
// measure space, where r ≥ 0 wherever a ≠ 0 and every bound
// |a(x)|·exp(M r(x))·(1 + |r(x)|) has an integrable majorant, is defined for
// every s and is an entire function of s. It is the Mellin integral of a at
// q = exp(r), since q^s = exp(r·s) and log q = r, so HolomorphicMellinIntegral
// makes it entire; the majorant at M = Re s dominates the kernel.
var EntireExponentialMellinIntegral = entireExponentialMellinIntegralThm{family.Add(registry.ProofEntry{
	Name: "EntireExponentialMellinIntegral",
	Key:  "prop_6b8e73482948c668",
	Build: family.Theorem(Statement{
		Binders: "∀Ω:set(A). " +
			"∀S:set(set(A)). " +
			"∀μ:(set(A) → extended_nonneg_real). " +
			"∀a:(A → complex). " +
			"∀r:(A → real).",
		Hypotheses: []string{
			"measure_on(Ω, S, μ)",
			"complex_measurable(Ω, S, a)",
			"real_measurable(Ω, S, r)",
			"∀x:A. x ∈ Ω ∧ a(x) ≠ &0 ⇒ &0 ≤ r(x)",
			"∀M:real. ∃g:(A → real). real_integrable(Ω, S, μ, g) ∧ (∀x:A. x ∈ Ω ⇒ «bound»(M, x) ≤ g(x))",
		},
		Conclusion: "holomorphic_on(𝕌, " +
			"    λs:complex. complex_measure_integral(Ω, S, μ, λx:A. «kernel»(s, x))) ∧ " +
			"(∀s:complex. complex_integrable(Ω, S, μ, λx:A. «kernel»(s, x)))",
		Abbrev: Abbrev{
			{Name: "kernel", Text: "λs:complex. λx:A. a(x) * exp(complex_of_real(r(x)) * s)"},
			{Name: "derivative", Text: "λs:complex. λx:A. " +
				"    a(x) * (exp(complex_of_real(r(x)) * s) * complex_of_real(r(x)))"},
			{Name: "bound", Text: "λM:real. λx:A. |a(x)| * exp(M * r(x)) * (&1 + |r(x)|)"},
			{Name: "powerKernel", Text: "λs:complex. λx:A. a(x) * complex_cpow(complex_of_real(exp(r(x))), s)"},
			{Name: "powerDerivative", Text: "λs:complex. λx:A. " +
				"    a(x) * (complex_cpow(complex_of_real(exp(r(x))), s) * complex_of_real(log(exp(r(x)))))"},
		},
	}, func(
		arg *Argument,
		Ω *Expr[Set[A]],
		S *Expr[Set[Set[A]]],
		μ *Expr[Fun[Set[A], ExtendedNonnegReal]],
		a *Arrow[A, Complex],
		r *Arrow[A, Real],
		measure, measurableA, measurableR, nonnegative, dominated Fact,
	) {
		sigma := arg.Have(
			"the measurable sets form a σ-algebra",
			"sigma_algebra_on(Ω, S)",
			By(measure, At(measure_space.MeasureSigmaAlgebra.Inst[A](), Ω, S, μ)))
		radial := arg.Have(
			"r as a complex function and its exponentials are measurable",
			"complex_measurable(Ω, S, λx:A. &r(x)) ∧ "+
				"(∀s:complex. complex_measurable(Ω, S, λx:A. exp(&r(x) * s)))",
			By(sigma, measurableR, At(euclidean_integral.ComplexMeasurableExponentialOfReal, Ω, S, r)))
		kernelsMeasurable := arg.Have(
			"so the kernel and its derivative are measurable for every s",
			"∀s:complex. "+
				"    complex_measurable(Ω, S, λx:A. «kernel»(s, x)) ∧ "+
				"    complex_measurable(Ω, S, λx:A. «derivative»(s, x))",
			Derive(func(b *Argument) {
				b.FixAs[Complex]("s")
				exponential := b.TermAs[Fun[A, Complex]]("λx:A. exp(complex_of_real(r(x)) * s)")
				factors := b.Have(
					"exp(r·s) and r are measurable",
					"complex_measurable(Ω, S, λx:A. exp(complex_of_real(r(x)) * s)) ∧ "+
						"complex_measurable(Ω, S, λx:A. &r(x))",
					By(radial))
				weighted := b.Have(
					"so is exp(r·s)·r",
					"complex_measurable(Ω, S, λx:A. exp(complex_of_real(r(x)) * s) * complex_of_real(r(x)))",
					By(
						sigma,
						factors,
						complex_measure_integral.ComplexMeasurableMul.At(
							Ω,
							S,
							exponential,
							b.TermAs[Fun[A, Complex]]("λx:A. complex_of_real(r(x))"))))
				b.Show(
					"and their products with a",
					By(
						sigma,
						measurableA,
						factors,
						weighted,
						complex_measure_integral.ComplexMeasurableMul.At(Ω, S, a, exponential),
						complex_measure_integral.ComplexMeasurableMul.At(
							Ω,
							S,
							a,
							b.TermAs[Fun[A, Complex]]("λx:A. exp(complex_of_real(r(x)) * s) * complex_of_real(r(x))"))))
			}))
		logExp := arg.Have(
			"q = exp(r) is positive and log q = r",
			"∀x:A. &0 < exp(r(x)) ∧ log(exp(r(x))) = r(x)",
			arg.ForEach(func(x *Expr[A]) Action {
				return By(real_exp_log.ExpPositive.At(r.Apply(x)), real_exp_log.LogExp.At(r.Apply(x)))
			}))
		power := arg.Have(
			"so q^s = exp(r·s)",
			"∀x:A. ∀s:complex. complex_cpow(&exp(r(x)), s) = exp(&r(x) * s)",
			Derive(func(b *Argument) {
				b.FixAs[A]("x")
				s := b.FixAs[Complex]("s")
				positivePower := b.Have(
					"a power of a positive real is the exponential of the exponent times its logarithm",
					"complex_cpow(&exp(r(x)), s) = exp(s * complex_of_real(r(x)))",
					By(Normalized, logExp, complex_cpow.CpowPositiveReal.At(b.TermAs[Real]("exp(r(x))"), s)))
				b.Show(
					"the factors of the exponent commute",
					ByArith(positivePower))
			}))
		kernelForm := arg.Have(
			"the Mellin kernel at q = exp(r) is the exponential kernel",
			"∀s:complex. (λx:A. «powerKernel»(s, x)) = λx:A. «kernel»(s, x)",
			Derive(func(b *Argument) {
				b.FixAs[Complex]("s")
				b.Show(
					"pointwise, q^s = exp(r·s)",
					Funext(),
					b.ForEach(func(x *Expr[A]) Action { return By(Normalized, power, logExp) }))
			}))
		derivativeForm := arg.Have(
			"and its derivative is the exponential kernel's",
			"∀s:complex. (λx:A. «powerDerivative»(s, x)) = λx:A. «derivative»(s, x)",
			Derive(func(b *Argument) {
				b.FixAs[Complex]("s")
				b.Show(
					"pointwise, q^s = exp(r·s) and log q = r",
					Funext(),
					b.ForEach(func(x *Expr[A]) Action { return By(Normalized, power, logExp) }))
			}))
		powersMeasurable := arg.Have(
			"so the Mellin kernel at q and its derivative are measurable",
			"∀s:complex. "+
				"    complex_measurable(Ω, S, λx:A. «powerKernel»(s, x)) ∧ "+
				"    complex_measurable(Ω, S, λx:A. «powerDerivative»(s, x))",
			arg.ForEach(func(s *Expr[Complex]) Action {
				return By(kernelForm, derivativeForm, kernelsMeasurable)
			}))
		positive := arg.Have(
			"q is positive on Ω, with log q ≥ 0 where a ≠ 0",
			"∀x:A. x ∈ Ω ⇒ &0 < exp(r(x)) ∧ (a(x) ≠ complex_of_real(&0) ⇒ &0 ≤ log(exp(r(x))))",
			Derive(func(b *Argument) {
				b.FixAs[A]("x")
				xIn := b.Assume()
				b.Show(
					"log q = r, and r ≥ 0 where a ≠ 0",
					By(Normalized, logExp, xIn, nonnegative))
			}))
		powerBounds := arg.Have(
			"every bound read through q has an integrable majorant",
			"∀M:real. ∃g:(A → real). "+
				"    real_integrable(Ω, S, μ, g) ∧ "+
				"    (∀x:A. x ∈ Ω ⇒ |a(x)| * exp(M * log(exp(r(x)))) * (&1 + |log(exp(r(x)))|) ≤ g(x))",
			Derive(func(b *Argument) {
				b.FixAs[Real]("M")
				g, majorant := b.ObtainAs[Fun[A, Real]](
					"an integrable majorant of the bound at M",
					"∃g:(A → real). "+
						"    real_integrable(Ω, S, μ, g) ∧ (∀x:A. x ∈ Ω ⇒ |a(x)| * exp(M * r(x)) * (&1 + |r(x)|) ≤ g(x))",
					By(dominated),
					Named("g"))
				b.Take(g)
				b.Show(
					"log q = r, so g serves",
					By(Normalized, logExp, majorant))
			}))
		powerHolomorphic := arg.Have(
			"the Mellin integral at q is entire",
			"holomorphic_on(𝕌, λs:complex. complex_measure_integral(Ω, S, μ, λx:A. «powerKernel»(s, x)))",
			By(
				positive,
				powersMeasurable,
				powerBounds,
				measure,
				HolomorphicMellinIntegral.At(Ω, S, μ, a, arg.TermAs[Fun[A, Real]]("λx:A. exp(r(x))"))))
		integralsAgree := arg.Have(
			"and it is the integral of the exponential kernel",
			"(λs:complex. complex_measure_integral(Ω, S, μ, λx:A. «powerKernel»(s, x))) = "+
				"λs:complex. complex_measure_integral(Ω, S, μ, λx:A. «kernel»(s, x))",
			Funext(),
			arg.ForEach(func(s *Expr[Complex]) Action { return By(Normalized, kernelForm) }))
		holomorphic := arg.Have(
			"so the integral of the exponential kernel is entire",
			"holomorphic_on(𝕌, λs:complex. complex_measure_integral(Ω, S, μ, λx:A. «kernel»(s, x)))",
			By(integralsAgree, powerHolomorphic))
		integrable := arg.Have(
			"the kernel is integrable for every s",
			"∀s:complex. complex_integrable(Ω, S, μ, λx:A. «kernel»(s, x))",
			Derive(func(b *Argument) {
				s := b.FixAs[Complex]("s")
				g, majorant := b.ObtainAs[Fun[A, Real]](
					"an integrable majorant of the bound at Re s",
					"∃g:(A → real). "+
						"    real_integrable(Ω, S, μ, g) ∧ "+
						"    (∀x:A. x ∈ Ω ⇒ |a(x)| * exp(re(s) * r(x)) * (&1 + |r(x)|) ≤ g(x))",
					By(dominated),
					Named("g"))
				pointwise := b.Have(
					"it dominates the kernel on Ω",
					"∀x:A. x ∈ Ω ⇒ |«kernel»(s, x)| ≤ g(x)",
					Derive(func(c *Argument) {
						x := c.FixAs[A]("x")
						xIn := c.Assume()
						moduli := c.Have(
							"the moduli of the kernel and of its derivative add up to the bound at Re s",
							"|«kernel»(s, x)| + |«derivative»(s, x)| = |a(x)| * exp(re(s) * r(x)) * (&1 + |r(x)|)",
							By(
								power,
								logExp,
								kernelForm,
								derivativeForm,
								MellinKernelDerivative.At(c.TermAs[Real]("exp(r(x))"), a.Apply(x), s)))
						c.Show(
							"so the kernel's modulus is at most g(x)",
							ByArith(moduli, xIn, majorant, complex_abs.AbsNonneg))
					}))
				almostEverywhere := b.Have(
					"so the kernel is dominated by g almost everywhere",
					"measure_ae(Ω, S, μ, λx:A. |«kernel»(s, x)| ≤ g(x))",
					By(
						pointwise,
						measure,
						At(
							measure_space.AEOfEverywhere.Inst[A](),
							Ω,
							S,
							μ,
							b.TermAs[Set[A]]("λx:A. |«kernel»(s, x)| ≤ g(x)"))))
				b.Show(
					"a measurable function dominated by an integrable one is integrable",
					By(
						kernelsMeasurable,
						measure,
						majorant,
						almostEverywhere,
						complex_measure_integral.ComplexIntegrableDominated.At(
							Ω,
							S,
							μ,
							b.TermAs[Fun[A, Complex]]("λx:A. «kernel»(s, x)"),
							g)))
			}))
		arg.Show(
			"so the integral is entire and its integrand integrable at every s",
			By(holomorphic, integrable))
	}),
})}

// HalfWeightedTailEntire — weighting the radial tail a(x)·exp(r(x)·s) by 1
// where r > 0 and by 1/2 where r = 0 keeps it integrable with an entire
// integral, once the unweighted tail over r ≥ 0 is so: on Ω the weighted tail
// is the unweighted one less half its slice at r = 0, a slice that does not
// depend on s, so the weighted integral is a constant plus the unweighted one.
var HalfWeightedTailEntire = halfWeightedTailEntireThm{family.Add(registry.ProofEntry{
	Name: "HalfWeightedTailEntire",
	Key:  "prop_826a3b422168453c",
	Build: family.Theorem(Statement{
		Binders: "∀Ω:set(A). " +
			"∀S:set(set(A)). " +
			"∀μ:(set(A) → extended_nonneg_real). " +
			"∀a:(A → complex). " +
			"∀r:(A → real).",
		Hypotheses: []string{
			"measure_on(Ω, S, μ)",
			"«radiusZeroSet» ∈ S",
			"∀s:complex. complex_integrable(Ω, S, μ, λx:A. «unweightedUpperTail»(s, x))",
			"holomorphic_on(𝕌, " +
				"    λs:complex. complex_measure_integral(Ω, S, μ, λx:A. «unweightedUpperTail»(s, x)))",
		},
		Conclusion: "(∀s:complex. complex_integrable(Ω, S, μ, λx:A. «halfWeightedTail»(s, x))) ∧ " +
			"holomorphic_on(𝕌, λs:complex. complex_measure_integral(Ω, S, μ, λx:A. «halfWeightedTail»(s, x)))",
		Abbrev: Abbrev{
			{Name: "upperRadialWeight", Text: "λr:real. " +
				"    complex_of_real(COND(&0 < r, &1, COND(r = &0, &1 / &2, &0)))"},
			{Name: "halfWeightedTail", Text: "λs:complex. λx:A. " +
				"    «upperRadialWeight»(r(x)) * (a(x) * exp(complex_of_real(r(x)) * s))"},
			{Name: "unweightedUpperTail", Text: "λs:complex. λx:A. " +
				"    COND(&0 ≤ r(x), a(x) * exp(complex_of_real(r(x)) * s), complex_of_real(&0))"},
			{Name: "radiusZeroSet", Text: "{x:A | x ∈ Ω ∧ r(x) = &0}"},
			{Name: "zeroSlice", Text: "λx:A. " +
				"    COND(x ∈ «radiusZeroSet», " +
				"        «unweightedUpperTail»(complex_of_real(&0), x), " +
				"        complex_of_real(&0))"},
		},
	}, func(
		arg *Argument,
		Ω *Expr[Set[A]],
		S *Expr[Set[Set[A]]],
		μ *Expr[Fun[Set[A], ExtendedNonnegReal]],
		a *Arrow[A, Complex],
		r *Arrow[A, Real],
		measure, zeroSetMeasurable, integrable, entire Fact,
	) {
		line := arg.TermAs[Set[Complex]]("𝕌")
		slice := arg.TermAs[Fun[A, Complex]]("«zeroSlice»")
		sigma := arg.Have(
			"the measurable sets form a σ-algebra",
			"sigma_algebra_on(Ω, S)",
			By(measure, At(measure_space.MeasureSigmaAlgebra.Inst[A](), Ω, S, μ)))
		sliceIntegrable := arg.Have(
			"the tail at s = 0, cut to the slice r = 0, is integrable",
			"complex_integrable(Ω, S, μ, «zeroSlice»)",
			By(
				sigma,
				zeroSetMeasurable,
				integrable,
				At(
					complex_measure_integral.ComplexIntegrableOnEvent.Inst[A](),
					Ω,
					S,
					μ,
					arg.TermAs[Set[A]]("«radiusZeroSet»"),
					arg.TermAs[Fun[A, Complex]]("λx:A. «unweightedUpperTail»(complex_of_real(&0), x)"))))
		pointwise := arg.Have(
			"on Ω the weighted tail is the unweighted one less half the slice",
			Statement{
				Binders:    "∀s:complex. ∀x:A.",
				Hypotheses: []string{"x ∈ Ω"},
				Conclusion: "(λx:A. -complex_of_real(&1 / &2) * «zeroSlice»(x) + «unweightedUpperTail»(s, x))( " +
					"    x) = " +
					"«halfWeightedTail»(s, x)",
			},
			Derive(func(b *Argument) {
				b.FixAs[Complex]("s")
				b.FixAs[A]("x")
				xIn := b.Assume()
				onSlice := b.Have(
					"x lies on the slice exactly when r(x) = 0",
					"x ∈ «radiusZeroSet» ⇔ r(x) = &0",
					BySets(Normalized, Broadcast, xIn))
				b.Cases(b.Term("&0 < r(x)"))
				b.When(
					"where r(x) > 0 the weight is 1 and x is off the slice",
					func(c *Argument, positive Fact) {
						c.Show(
							"so both sides are the unweighted tail",
							ByArith(Normalized, onSlice, positive))
					})
				b.Otherwise(
					"where r(x) ≤ 0, by cases on r(x) = 0",
					func(c *Argument, notPositive Fact) {
						c.Cases(c.Term("r(x) = &0"))
						c.When(
							"at r(x) = 0 the weight is 1/2 and the slice takes off half the tail",
							func(d *Argument, zero Fact) {
								exponentials := d.Have(
									"both exponentials are 1 there",
									"exp(complex_of_real(r(x)) * s) = complex_of_real(&1) ∧ "+
										"exp(complex_of_real(r(x)) * &0) = complex_of_real(&1)",
									ByArith(Normalized, notPositive, onSlice, zero, complex_exp.ExpZero))
								realHalves := d.Have(
									"two halves make one",
									"&1 / &2 + &1 / &2 = &1",
									ByArith(Normalized))
								halves := d.Have(
									"and so do their complex embeddings",
									"complex_of_real(&1 / &2) + &(&1 / &2) = &1",
									By(realHalves, complex_field.OfRealAdd.At(d.TermAs[Real]("&1 / &2"), d.TermAs[Real]("&1 / &2"))))
								halfTail := d.Have(
									"half a(x) and half a(x) make a(x)",
									"(complex_of_real(&1 / &2) + &(&1 / &2)) * a(x) = a(x)",
									ByArith(Normalized, halves))
								weightedHalf := d.Have(
									"so a(x) less half of it is half of it",
									"-complex_of_real(&1 / &2) * a(x) + a(x) = complex_of_real(&1 / &2) * a(x)",
									ByArith(Normalized, halfTail))
								d.Show(
									"hence both sides are half the tail",
									ByArith(Normalized, onSlice, weightedHalf, zero, exponentials))
							})
						c.Otherwise(
							"where r(x) < 0 the weight is 0, x is off the slice and the unweighted tail vanishes",
							func(d *Argument, nonzero Fact) {
								d.Show(
									"so both sides are 0",
									ByArith(Normalized, nonzero, notPositive, onSlice))
							})
					})
			}))
		split := arg.Have(
			"so the weighted tail is integrable, its integral the unweighted one less half the slice's",
			"∀s:complex. "+
				"    complex_integrable(Ω, S, μ, λx:A. «halfWeightedTail»(s, x)) ∧ "+
				"    complex_measure_integral(Ω, S, μ, λx:A. «halfWeightedTail»(s, x)) = "+
				"    -&(&1 / &2) * complex_measure_integral(Ω, S, μ, «zeroSlice») + "+
				"    complex_measure_integral(Ω, S, μ, λx:A. «unweightedUpperTail»(s, x))",
			Derive(func(b *Argument) {
				b.FixAs[Complex]("s")
				combination := b.TermAs[Fun[A, Complex]](
					"λx:A. -complex_of_real(&1 / &2) * «zeroSlice»(x) + «unweightedUpperTail»(s, x)")
				linear := b.Have(
					"the unweighted tail less half the slice is integrable, with the integral taken term by term",
					"complex_integrable(Ω, S, μ, λx:A. -&(&1 / &2) * «zeroSlice»(x) + «unweightedUpperTail»(s, x)) ∧ "+
						"complex_measure_integral(Ω, "+
						"    S, "+
						"    μ, "+
						"    λx:A. -&(&1 / &2) * «zeroSlice»(x) + «unweightedUpperTail»(s, x)) = "+
						"-&(&1 / &2) * complex_measure_integral(Ω, S, μ, «zeroSlice») + "+
						"complex_measure_integral(Ω, S, μ, λx:A. «unweightedUpperTail»(s, x))",
					By(
						measure,
						integrable,
						sliceIntegrable,
						At(
							complex_measure_integral.ComplexIntegralLinear.Inst[A](),
							Ω,
							S,
							μ,
							slice,
							b.TermAs[Fun[A, Complex]]("λx:A. «unweightedUpperTail»(s, x)"),
							b.TermAs[Complex]("-complex_of_real(&1 / &2)"))))
				b.Show(
					"and the weighted tail agrees with it on Ω",
					By(
						pointwise,
						measure,
						linear,
						sliceIntegrable,
						At(
							complex_measure_integral.ComplexIntegrableEqOn.Inst[A](),
							Ω,
							S,
							μ,
							combination,
							b.TermAs[Fun[A, Complex]]("λx:A. «halfWeightedTail»(s, x)"))))
			}))
		asFunction := arg.Have(
			"as functions of s, the weighted integral is a constant plus the unweighted one",
			"(λs:complex. complex_measure_integral(Ω, S, μ, λx:A. «halfWeightedTail»(s, x))) = "+
				"λs:complex. "+
				"    (λs:complex. -&(&1 / &2) * complex_measure_integral(Ω, S, μ, «zeroSlice»))(s) + "+
				"    (λs:complex. complex_measure_integral(Ω, S, μ, λx:A. «unweightedUpperTail»(s, x)))(s)",
			Funext(),
			arg.ForEach(func(s *Expr[Complex]) Action { return By(split) }))
		constant := arg.Have(
			"a constant is entire",
			"holomorphic_on(𝕌, λs:complex. -&(&1 / &2) * complex_measure_integral(Ω, S, μ, «zeroSlice»))",
			By(
				At(
					complex_derivative.HolomorphicOnConst,
					line,
					arg.TermAs[Complex]("-&(&1 / &2) * complex_measure_integral(Ω, S, μ, «zeroSlice»)"))))
		arg.Show(
			"so the weighted tail is integrable at every s and "+
				"its integral, a sum of two entire functions, is entire",
			By(
				split,
				asFunction,
				constant,
				entire,
				At(
					complex_derivative.HolomorphicOnAdd,
					line,
					arg.TermAs[Fun[Complex, Complex]](
						"λs:complex. -&(&1 / &2) * complex_measure_integral(Ω, S, μ, «zeroSlice»)"),
					arg.TermAs[Fun[Complex, Complex]](
						"λs:complex. complex_measure_integral(Ω, S, μ, λx:A. «unweightedUpperTail»(s, x))"))))
	}),
})}
