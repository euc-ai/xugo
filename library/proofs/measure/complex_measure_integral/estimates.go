// estimates.go — the modulus of the complex integral is at most the integral
// of the modulus, and the product of a square-integrable function with the
// conjugate of another is integrable.

package complex_measure_integral

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_abs"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_field"
	"github.com/euc-ai/xugo/library/proofs/measure/measure_integral"
	"github.com/euc-ai/xugo/library/proofs/measure/measure_space"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/registry"
)

// ComplexIntegralBound bounds the modulus of the integral by the integral of
// the modulus. Scaling by the conjugate of the integral makes its real part
// the squared modulus, which is bounded by real integral monotonicity.
var ComplexIntegralBound = complexIntegralBoundThm{family.Add(registry.ProofEntry{
	Name: "ComplexIntegralBound",
	Key:  "prop_8417c6f23f45819d",
	Build: family.Theorem(Statement{
		Binders:    "∀Ω:set(A). ∀S:set(set(A)). ∀μ:(set(A) → extended_nonneg_real). ∀f:(A → complex).",
		Hypotheses: []string{"measure_on(Ω, S, μ)", "complex_integrable(Ω, S, μ, f)"},
		Conclusion: "|complex_measure_integral(Ω, S, μ, f)| ≤ measure_integral(Ω, S, μ, λx:A. |f(x)|)",
		Abbrev: Abbrev{
			{Name: "modulus", Text: "λx:A. |f(x)|"},
			{Name: "modulusIntegral", Text: "measure_integral(Ω, S, μ, «modulus»)"},
			{Name: "scaled", Text: "λx:A. conj(z) * f(x)"},
			{Name: "realPart", Text: "λx:A. re(«scaled»(x))"},
			{Name: "majorant", Text: "λx:A. |z| * «modulus»(x)"},
		},
	}, func(
		a *Argument,
		Ω *Expr[Set[A]],
		S *Expr[Set[Set[A]]],
		μ *Arrow[Set[A], ExtendedNonnegReal],
		f *Arrow[A, Complex],
		measure, integrable Fact,
	) {
		z, integralDef := a.LetAs[Complex]("z", "complex_measure_integral(Ω, S, μ, f)")
		conjugate := a.TermAs[Complex]("conj(z)")
		modulus := a.TermAs[Fun[A, Real]]("«modulus»")
		radius := a.TermAs[Real]("|z|")
		integrableModulus := a.Have(
			"the modulus of f is integrable",
			"real_integrable(Ω, S, μ, «modulus»)",
			By(integrable, ComplexIntegrableDef.At(Ω, S, μ, f)))
		scaledData := a.Have(
			"scaling by conj(z) keeps f integrable and multiplies its integral z by conj(z)",
			"complex_integrable(Ω, S, μ, «scaled») ∧ complex_measure_integral(Ω, S, μ, «scaled») = conj(z) * z",
			By(measure, integrable, integralDef, ComplexIntegralScale.At(Ω, S, μ, f, conjugate)))
		scaled := a.TermAs[Fun[A, Complex]]("«scaled»")
		integrableRealPart := a.Have(
			"the real part of the scaled function is integrable",
			"real_integrable(Ω, S, μ, «realPart»)",
			By(scaledData, ComplexIntegrableParts.At(Ω, S, μ, scaled)))
		integralRealPart := a.Have(
			"integrating the real part of the scaled function gives the real part of conj(z) times z",
			"measure_integral(Ω, S, μ, «realPart») = re(conj(z) * z)",
			By(scaledData, ComplexIntegralParts.At(Ω, S, μ, scaled)))
		integrableMajorant := a.Have(
			"scaling the integrable modulus of f by the modulus of z preserves integrability",
			"real_integrable(Ω, S, μ, «majorant»)",
			By(measure, integrableModulus, measure_integral.IntegrableScale.At(Ω, S, μ, modulus, radius)))
		pointwise := a.Have(
			"the real part of the scaled function is bounded by its modulus",
			"∀x:A. x ∈ Ω ⇒ «realPart»(x) ≤ «majorant»(x)",
			Derive(func(b *Argument) {
				b.FixAs[A]("x")
				b.Assume()
				b.Show(
					"bound the real part and expand the modulus of the product",
					ByArith(complex_abs.ReLessEqAbs.At(b.TermAs[Complex]("«scaled»(x)"))))
			}))
		squaredModulus := a.Have(
			"the real part of the conjugate product is the squared modulus",
			"re(conj(z) * z) = |z| * |z|",
			By(
				comm_monoid.Comm.Read(comm_ring.MulMonoid.Read(complex_field.CommRing)).At(conjugate, z),
				complex_field.MulConj.At(z),
				complex_field.PartsOfReal.At(a.TermAs[Real]("re(z) * re(z) + im(z) * im(z)")),
				complex_abs.AbsSquare.At(z)))
		integralOrder := a.Have(
			"integrate the pointwise bound",
			"measure_integral(Ω, S, μ, «realPart») ≤ measure_integral(Ω, S, μ, «majorant»)",
			By(
				integrableRealPart,
				integrableMajorant,
				pointwise,
				measure_integral.IntegralMono.At(
					Ω, S, μ, a.TermAs[Fun[A, Real]]("«realPart»"), a.TermAs[Fun[A, Real]]("«majorant»"))))
		productBound := a.Have(
			"the squared modulus is bounded by the modulus times the integral of the modulus of f",
			"|z| * |z| ≤ |z| * «modulusIntegral»",
			By(
				measure,
				integralRealPart,
				squaredModulus,
				integralOrder,
				measure_integral.IntegralScale.At(Ω, S, μ, modulus, radius)))
		a.Cases(a.TermAs[Bool]("&0 < |z|"))
		a.When(
			"the modulus of the integral is positive",
			func(b *Argument, positive Fact) {
				b.Show(
					"cancel the positive modulus",
					By(
						positive,
						productBound,
						real_order_ring.LessEqCancelMulLeft.At(radius, radius, b.TermAs[Real]("«modulusIntegral»"))))
			})
		a.Otherwise(
			"the modulus of the integral vanishes",
			func(b *Argument, nonpositive Fact) {
				nonnegative := b.Have(
					"the integral of the modulus of f is nonnegative",
					"&0 ≤ «modulusIntegral»",
					By(measure_integral.IntegralNonneg.At(Ω, S, μ, modulus), complex_abs.AbsNonneg))
				b.Show(
					"the bound follows from nonnegativity",
					ByArith(nonpositive, nonnegative))
			})
	}),
})}

// SquareProductIntegrable gives integrability of the product of a square-integrable
// function and the conjugate of another by domination by the mean of their squared moduli.
var SquareProductIntegrable = squareProductIntegrableThm{family.Add(registry.ProofEntry{
	Name: "SquareProductIntegrable",
	Key:  "prop_4c8f7b7e02c1bbd2",
	Build: family.Theorem(Statement{
		Binders: "∀Ω:set(A). ∀S:set(set(A)). ∀μ:(set(A) → extended_nonneg_real). ∀f g:(A → complex).",
		Hypotheses: []string{
			"measure_on(Ω, S, μ)",
			"complex_measurable(Ω, S, f)",
			"complex_measurable(Ω, S, g)",
			"real_integrable(Ω, S, μ, «squareF»)",
			"real_integrable(Ω, S, μ, «squareG»)",
		},
		Conclusion: "complex_integrable(Ω, S, μ, «product»)",
		Abbrev: Abbrev{
			{Name: "squareF", Text: "λx:A. |f(x)| * |f(x)|"},
			{Name: "squareG", Text: "λx:A. |g(x)| * |g(x)|"},
			{Name: "sumSquares", Text: "λx:A. «squareF»(x) + «squareG»(x)"},
			{Name: "majorant", Text: "λx:A. (&1 / &2) * «sumSquares»(x)"},
			{Name: "product", Text: "λx:A. f(x) * conj(g(x))"},
			{Name: "modulus", Text: "λx:A. |«product»(x)|"},
		},
	}, func(
		a *Argument,
		Ω *Expr[Set[A]],
		S *Expr[Set[Set[A]]],
		μ *Arrow[Set[A], ExtendedNonnegReal],
		f, g *Arrow[A, Complex],
		measure, measurableF, measurableG, integrableSquareF, integrableSquareG Fact,
	) {
		conjugateG := a.TermAs[Fun[A, Complex]]("λx:A. conj(g(x))")
		product := a.TermAs[Fun[A, Complex]]("«product»")
		modulus := a.TermAs[Fun[A, Real]]("«modulus»")
		majorant := a.TermAs[Fun[A, Real]]("«majorant»")
		sigma := measure_space.MeasureSigmaAlgebra.Read(measure)
		measurableProduct := a.Have(
			"conjugation and multiplication preserve measurability",
			"complex_measurable(Ω, S, «product»)",
			By(
				sigma,
				measurableF,
				measurableG,
				ComplexMeasurableConj.At(Ω, S, g),
				ComplexMeasurableMul.At(Ω, S, f, conjugateG)))
		integrableMajorant := a.Have(
			"the mean of the two squared moduli is integrable",
			"real_integrable(Ω, S, μ, «majorant»)",
			By(
				measure,
				integrableSquareF,
				integrableSquareG,
				measure_integral.IntegrableAdd.At(
					Ω, S, μ, a.TermAs[Fun[A, Real]]("«squareF»"), a.TermAs[Fun[A, Real]]("«squareG»")),
				measure_integral.IntegrableScale.At(
					Ω, S, μ, a.TermAs[Fun[A, Real]]("«sumSquares»"), a.TermAs[Real]("&1 / &2"))))
		bound := a.Have(
			"the mean of the squared moduli bounds the product modulus",
			"∀x:A. x ∈ Ω ⇒ |«modulus»(x)| ≤ «majorant»(x)",
			Derive(func(b *Argument) {
				b.FixAs[A]("x")
				b.Assume()
				square := b.Have(
					"the squared difference of the moduli is nonnegative",
					"&0 ≤ (|f(x)| - |g(x)|) ^ 2",
					ByArith())
				b.Show(
					"expand the squared difference and use the modulus of the product",
					ByArith(square))
			}))
		integrableModulus := a.Have(
			"the measurable modulus is integrable by domination",
			"real_integrable(Ω, S, μ, «modulus»)",
			By(
				bound,
				sigma,
				measurableProduct,
				integrableMajorant,
				ComplexMeasurableAbs.At(Ω, S, product),
				measure_integral.IntegrableDominated.At(Ω, S, μ, modulus, majorant)))
		a.Show(
			"the measurable product has integrable modulus",
			By(measurableProduct, integrableModulus, ComplexIntegrableDef.At(Ω, S, μ, product)))
	}),
})}
