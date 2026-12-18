// integrability.go — the three ways a complex function is shown integrable or
// measurable without computing anything: domination by an integrable bound,
// integrable real and imaginary parts, and continuous parts on the line.

package complex_measure_integral

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_abs"
	"github.com/euc-ai/xugo/library/proofs/measure/borel_function"
	"github.com/euc-ai/xugo/library/proofs/measure/measure_integral"
	"github.com/euc-ai/xugo/library/proofs/measure/measure_space"
	"github.com/euc-ai/xugo/library/proofs/real/lebesgue_integral"
	"github.com/euc-ai/xugo/library/proofs/real/real_sgn_abs"
	"github.com/euc-ai/xugo/library/registry"
)

// ComplexIntegrableDominated — a measurable complex function whose modulus an
// integrable function bounds almost everywhere is integrable: the modulus is
// measurable and, being nonnegative, its own absolute value, so the real
// almost-everywhere domination makes it integrable.
var ComplexIntegrableDominated = complexIntegrableDominatedThm{family.Add(registry.ProofEntry{
	Name: "ComplexIntegrableDominated",
	Key:  "prop_9c1a7fc5210960bf",
	Build: family.Theorem(Statement{
		Binders: "∀Ω:set(A). " +
			"∀S:set(set(A)). " +
			"∀μ:(set(A) → extended_nonneg_real). " +
			"∀f:(A → complex). " +
			"∀g:(A → real).",
		Hypotheses: []string{
			"measure_on(Ω, S, μ)",
			"complex_measurable(Ω, S, f)",
			"real_integrable(Ω, S, μ, g)",
			"measure_ae(Ω, S, μ, λx:A. |f(x)| ≤ g(x))",
		},
		Conclusion: "complex_integrable(Ω, S, μ, f)",
	}, func(a *Argument, Ω *Expr[Set[A]], S *Expr[Set[Set[A]]], μ *Arrow[Set[A], ExtendedNonnegReal],
		f *Arrow[A, Complex], g *Arrow[A, Real], measure, measurable, majorant, bound Fact) {
		modulus := a.TermAs[Fun[A, Real]]("λx:A. |f(x)|")
		modulusBound := a.Have(
			"the modulus of f is nonnegative, so it is its own absolute value below g",
			"measure_ae(Ω, S, μ, λx:A. real_abs(|f(x)|) ≤ g(x))",
			By(
				bound,
				real_sgn_abs.AbsFixedIffNonneg,
				complex_abs.AbsNonneg,
				measure_space.AEMono.At(Ω, S, μ,
					a.TermAs[Set[A]]("λx:A. |f(x)| ≤ g(x)"),
					a.TermAs[Set[A]]("λx:A. real_abs(|f(x)|) ≤ g(x)"))))
		a.Show(
			"the measurable modulus is integrable under the majorant, and so f is integrable",
			By(
				measure,
				measurable,
				majorant,
				modulusBound,
				measure_space.MeasureSigmaAlgebra.At(Ω, S, μ),
				ComplexMeasurableAbs.At(Ω, S, f),
				measure_integral.AEBoundedIntegral.At(Ω, S, μ, modulus, g),
				ComplexIntegrableDef.At(Ω, S, μ, f)))
	}),
})}

// ComplexIntegrableOfParts — a complex function whose real and imaginary parts
// are integrable is integrable: the parts are measurable, so f is, and its
// modulus lies below |re f| + |im f|, an integrable function.
var ComplexIntegrableOfParts = complexIntegrableOfPartsThm{family.Add(registry.ProofEntry{
	Name: "ComplexIntegrableOfParts",
	Key:  "prop_9fd5e21525f7245c",
	Build: family.Theorem(Statement{
		Binders: "∀Ω:set(A). ∀S:set(set(A)). ∀μ:(set(A) → extended_nonneg_real). ∀f:(A → complex).",
		Hypotheses: []string{
			"measure_on(Ω, S, μ)",
			"real_integrable(Ω, S, μ, λx:A. re(f(x)))",
			"real_integrable(Ω, S, μ, λx:A. im(f(x)))",
		},
		Conclusion: "complex_integrable(Ω, S, μ, f)",
	}, func(a *Argument, Ω *Expr[Set[A]], S *Expr[Set[Set[A]]], μ *Arrow[Set[A], ExtendedNonnegReal],
		f *Arrow[A, Complex], measure, realIntegrable, imaginaryIntegrable Fact) {
		realPart := a.TermAs[Fun[A, Real]]("λx:A. re(f(x))")
		imaginaryPart := a.TermAs[Fun[A, Real]]("λx:A. im(f(x))")
		sigma := measure_space.MeasureSigmaAlgebra.Read(measure)
		measurable := a.Have(
			"integrable parts are measurable, so f is measurable",
			"complex_measurable(Ω, S, f)",
			By(
				realIntegrable,
				imaginaryIntegrable,
				measure_integral.RealIntegrableDef.At(Ω, S, μ, realPart),
				measure_integral.RealIntegrableDef.At(Ω, S, μ, imaginaryPart),
				ComplexMeasurableDef.At(Ω, S, f)))
		majorant := a.Have(
			"|re f| + |im f| is integrable",
			"real_integrable(Ω, S, μ, λx:A. |re(f(x))| + |im(f(x))|)",
			By(
				measure,
				sigma,
				realIntegrable,
				imaginaryIntegrable,
				measure_integral.IntegrableAbs.At(Ω, S, μ, realPart),
				measure_integral.IntegrableAbs.At(Ω, S, μ, imaginaryPart),
				measure_integral.IntegrableAdd.At(
					Ω,
					S,
					μ,
					a.TermAs[Fun[A, Real]]("λx:A. |re(f(x))|"),
					a.TermAs[Fun[A, Real]]("λx:A. |im(f(x))|"))))
		a.Show(
			"and it bounds the modulus of f everywhere",
			By(
				measure,
				measurable,
				majorant,
				complex_abs.AbsLeParts,
				measure_space.AEOfEverywhere.At(
					Ω, S, μ, a.TermAs[Set[A]]("λx:A. |f(x)| ≤ |re(f(x))| + |im(f(x))|")),
				At(
					ComplexIntegrableDominated, Ω, S, μ, f, a.TermAs[Fun[A, Real]]("λx:A. |re(f(x))| + |im(f(x))|"))))
	}),
})}

// ComplexContinuousMeasurable — a complex function on the line whose real and
// imaginary parts are continuous is Borel and Lebesgue measurable: each
// continuous part is.
var ComplexContinuousMeasurable = complexContinuousMeasurableThm{family.Add(registry.ProofEntry{
	Name: "ComplexContinuousMeasurable",
	Key:  "prop_738a86fe7cbf4648",
	Build: family.Theorem(Statement{
		Binders: "∀f:(real → complex).",
		Hypotheses: []string{
			"real_continuous_on(𝕌, λt:real. re(f(t)))",
			"real_continuous_on(𝕌, λt:real. im(f(t)))",
		},
		Conclusion: "complex_measurable(𝕌, borel_sets(real_topology), f) ∧ " +
			"complex_measurable(𝕌, {s:set(real) | lebesgue_measurable(s)}, f)",
	}, func(a *Argument, f *Arrow[Real, Complex], realContinuous, imaginaryContinuous Fact) {
		realPart := a.TermAs[Fun[Real, Real]]("λt:real. re(f(t))")
		imaginaryPart := a.TermAs[Fun[Real, Real]]("λt:real. im(f(t))")
		carrier := a.TermAs[Set[Real]]("𝕌")
		a.Show(
			"each continuous part is Borel and Lebesgue measurable",
			By(
				realContinuous,
				imaginaryContinuous,
				borel_function.ContinuousBorelMeasurable.At(realPart),
				borel_function.ContinuousBorelMeasurable.At(imaginaryPart),
				lebesgue_integral.ContinuousLebesgueMeasurable.At(realPart),
				lebesgue_integral.ContinuousLebesgueMeasurable.At(imaginaryPart),
				ComplexMeasurableDef.At(carrier, a.TermAs[Set[Set[Real]]]("borel_sets(real_topology)"), f),
				ComplexMeasurableDef.At(
					carrier, a.TermAs[Set[Set[Real]]]("{s:set(real) | lebesgue_measurable(s)}"), f)))
	}),
})}
