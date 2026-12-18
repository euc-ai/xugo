// integral_laws.go — the laws of the complex integral: its parts are the
// real integrals of the parts, it is linear on integrable functions, it
// carries the integral of a real function to its embedding, it commutes with
// conjugation, it does not see a change on a null set or off Ω, and it keeps
// integrable a function cut down to a measurable set.

package complex_measure_integral

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_abs"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_field"
	"github.com/euc-ai/xugo/library/proofs/measure/measurable_function"
	"github.com/euc-ai/xugo/library/proofs/measure/measure_integral"
	"github.com/euc-ai/xugo/library/proofs/measure/measure_space"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/registry"
)

// ComplexIntegrableParts gives integrability of both parts by domination by the modulus.
var ComplexIntegrableParts = complexIntegrablePartsThm{family.Add(registry.ProofEntry{
	Name: "ComplexIntegrableParts",
	Key:  "prop_a7f19b6d9032a8da",
	Build: family.Theorem(Statement{
		Binders:    "∀Ω:set(A). ∀S:set(set(A)). ∀μ:(set(A) → extended_nonneg_real). ∀f:(A → complex).",
		Hypotheses: []string{"complex_integrable(Ω, S, μ, f)"},
		Conclusion: "real_integrable(Ω, S, μ, λx:A. re(f(x))) ∧ real_integrable(Ω, S, μ, λx:A. im(f(x)))",
	}, func(
		a *Argument,
		Ω *Expr[Set[A]],
		S *Expr[Set[Set[A]]],
		μ *Arrow[Set[A], ExtendedNonnegReal],
		f *Arrow[A, Complex],
		integrable Fact,
	) {
		integrability := a.Conjuncts(
			a.Unfolded(integrable, ComplexIntegrableDef),
			"f is measurable",
			"the modulus is integrable")
		measurability := a.Conjuncts(
			a.Unfolded(integrability[0], ComplexMeasurableDef),
			"the real part is measurable",
			"the imaginary part is measurable")
		modulus := a.TermAs[Fun[A, Real]]("λx:A. |f(x)|")
		a.Show(
			"dominate both parts by the modulus",
			SplitConj(
				Case(
					"the real part is integrable",
					By(
						measurability[0],
						integrability[1],
						measure_integral.IntegrableDominated.At(Ω, S, μ, a.TermAs[Fun[A, Real]]("λx:A. re(f(x))"), modulus),
						complex_abs.ReLessEqAbs)),
				Case(
					"the imaginary part is integrable",
					By(
						measurability[1],
						integrability[1],
						measure_integral.IntegrableDominated.At(Ω, S, μ, a.TermAs[Fun[A, Real]]("λx:A. im(f(x))"), modulus),
						complex_abs.ImLessEqAbs)),
			),
		)
	}),
})}

// ComplexIntegralParts identifies each part of the complex integral with the corresponding real integral.
var ComplexIntegralParts = complexIntegralPartsThm{family.Add(registry.ProofEntry{
	Name: "ComplexIntegralParts",
	Key:  "prop_7f8cda0031226549",
	Build: family.Theorem("∀Ω:set(A). "+
		"∀S:set(set(A)). "+
		"∀μ:(set(A) → extended_nonneg_real). "+
		"∀f:(A → complex). "+
		"    re(complex_measure_integral(Ω, S, μ, f)) = measure_integral(Ω, S, μ, λx:A. re(f(x))) ∧ "+
		"    im(complex_measure_integral(Ω, S, μ, f)) = measure_integral(Ω, S, μ, λx:A. im(f(x)))",
		func(
			a *Argument,
			Ω *Expr[Set[A]],
			S *Expr[Set[Set[A]]],
			μ *Arrow[Set[A], ExtendedNonnegReal],
			f *Arrow[A, Complex],
		) {
			a.Do(
				Simp(
					Fwd(ComplexIntegralDef),
					Rev(complex_field.StandardForm),
					Fwd(complex_field.ComplexReDef),
					Fwd(complex_field.ComplexImDef)),
				SplitConj(
					Case(
						"read out the real coordinate",
						Refl()),
					Case(
						"read out the imaginary coordinate",
						Refl()),
				),
			)
		}),
})}

// ComplexIntegralLinear proves linearity of the complex integral by real linearity in each coordinate.
// The modulus of c·f + g is dominated by the integrable function |c|·|f| + |g|.
var ComplexIntegralLinear = complexIntegralLinearThm{family.Add(registry.ProofEntry{
	Name: "ComplexIntegralLinear",
	Key:  "prop_ed60d09031971aa3",
	Build: family.Sections(Statement{
		Binders: "∀Ω:set(A). " +
			"∀S:set(set(A)). " +
			"∀μ:(set(A) → extended_nonneg_real). " +
			"∀f g:(A → complex). " +
			"∀c:complex.",
		Hypotheses: []string{
			"measure_on(Ω, S, μ)",
			"complex_integrable(Ω, S, μ, f)",
			"complex_integrable(Ω, S, μ, g)",
		},
		Conclusion: "complex_integrable(Ω, S, μ, λx:A. c * f(x) + g(x)) ∧ " +
			"complex_measure_integral(Ω, S, μ, λx:A. c * f(x) + g(x)) = " +
			"c * complex_measure_integral(Ω, S, μ, f) + complex_measure_integral(Ω, S, μ, g)",
	}, func(ctx *Script, headline string) *GoalStackNode {
		realLinearCombination := ctx.Lemma(Statement{
			Binders: "∀Ω:set(A). " +
				"∀S:set(set(A)). " +
				"∀μ:(set(A) → extended_nonneg_real). " +
				"∀u v w:(A → real). " +
				"∀a b:real.",
			Hypotheses: []string{
				"measure_on(Ω, S, μ)",
				"real_integrable(Ω, S, μ, u)",
				"real_integrable(Ω, S, μ, v)",
				"real_integrable(Ω, S, μ, w)",
			},
			Conclusion: "measure_integral(Ω, S, μ, λx:A. a * u(x) + b * v(x) + w(x)) = " +
				"a * measure_integral(Ω, S, μ, u) + " +
				"b * measure_integral(Ω, S, μ, v) + " +
				"measure_integral(Ω, S, μ, w)",
		}, func(
			arg *Argument,
			Ω *Expr[Set[A]],
			S *Expr[Set[Set[A]]],
			μ *Arrow[Set[A], ExtendedNonnegReal],
			u, v, w *Arrow[A, Real],
			a, b *Expr[Real],
			measure, intU, intV, intW Fact,
		) {
			scaledU := arg.TermAs[Fun[A, Real]]("λx:A. a * u(x)")
			scaledV := arg.TermAs[Fun[A, Real]]("λx:A. b * v(x)")
			weightedSum := arg.TermAs[Fun[A, Real]]("λx:A. a * u(x) + b * v(x)")
			intScaledU := arg.Have(
				"a · u is integrable",
				"real_integrable(Ω, S, μ, λx:A. a * u(x))",
				By(measure, intU, measure_integral.IntegrableScale.At(Ω, S, μ, u, a)))
			intScaledV := arg.Have(
				"b · v is integrable",
				"real_integrable(Ω, S, μ, λx:A. b * v(x))",
				By(measure, intV, measure_integral.IntegrableScale.At(Ω, S, μ, v, b)))
			intWeightedSum := arg.Have(
				"a · u + b · v is integrable",
				"real_integrable(Ω, S, μ, λx:A. a * u(x) + b * v(x))",
				By(measure, intScaledU, intScaledV, measure_integral.IntegrableAdd.At(Ω, S, μ, scaledU, scaledV)))
			weightedIntegral := arg.Have(
				"the integral of a · u + b · v is a times that of u plus b times that of v",
				"measure_integral(Ω, S, μ, λx:A. a * u(x) + b * v(x)) = "+
					"a * measure_integral(Ω, S, μ, u) + b * measure_integral(Ω, S, μ, v)",
				By(
					measure,
					intScaledU,
					intScaledV,
					measure_integral.IntegralAdd.At(Ω, S, μ, scaledU, scaledV),
					measure_integral.IntegralScale.At(Ω, S, μ, u, a),
					measure_integral.IntegralScale.At(Ω, S, μ, v, b)))
			arg.Show(
				"adding w adds its integral",
				By(
					weightedIntegral,
					measure,
					intW,
					intWeightedSum,
					measure_integral.IntegralAdd.At(Ω, S, μ, weightedSum, w)))
		})

		return ctx.Theorem(headline,
			func(
				a *Argument,
				Ω *Expr[Set[A]],
				S *Expr[Set[Set[A]]],
				μ *Arrow[Set[A], ExtendedNonnegReal],
				f, g *Arrow[A, Complex],
				c *Expr[Complex],
				measure, intF, intG Fact,
			) {
				a.Show(
					"the affine combination is integrable and its integral is linear",
					SplitConj(
						Case(
							"the modulus of the affine combination has an integrable majorant",
							Derive(func(d *Argument) {
								scaled := d.TermAs[Fun[A, Complex]]("λx:A. c * f(x)")
								affine := d.TermAs[Fun[A, Complex]]("λx:A. c * f(x) + g(x)")
								fModulus := d.TermAs[Fun[A, Real]]("λx:A. |f(x)|")
								gModulus := d.TermAs[Fun[A, Real]]("λx:A. |g(x)|")
								scaledModulus := d.TermAs[Fun[A, Real]]("λx:A. |c| * |f(x)|")
								majorant := d.TermAs[Fun[A, Real]]("λx:A. |c| * |f(x)| + |g(x)|")
								sigma := measure_space.MeasureSigmaAlgebra.Read(measure)
								fData := d.Conjuncts(
									d.Unfolded(intF, ComplexIntegrableDef),
									"f is measurable",
									"the modulus of f is integrable")
								gData := d.Conjuncts(
									d.Unfolded(intG, ComplexIntegrableDef),
									"g is measurable",
									"the modulus of g is integrable")
								measurableScaled := d.Have(
									"c · f is measurable",
									"complex_measurable(Ω, S, λx:A. c * f(x))",
									By(sigma, fData[0], ComplexMeasurableScale.At(Ω, S, f, c)))
								measurableAffine := d.Have(
									"c · f + g is measurable",
									"complex_measurable(Ω, S, λx:A. c * f(x) + g(x))",
									By(sigma, measurableScaled, gData[0], ComplexMeasurableAdd.At(Ω, S, scaled, g)))
								intScaledModulus := d.Have(
									"|c| · |f| is integrable",
									"real_integrable(Ω, S, μ, λx:A. |c| * |f(x)|)",
									By(
										measure,
										fData[1],
										measure_integral.IntegrableScale.At(Ω, S, μ, fModulus, d.TermAs[Real]("|c|"))))
								intMajorant := d.Have(
									"the sum of the two modulus terms is integrable",
									"real_integrable(Ω, S, μ, λx:A. |c| * |f(x)| + |g(x)|)",
									By(
										measure,
										intScaledModulus,
										gData[1],
										measure_integral.IntegrableAdd.At(Ω, S, μ, scaledModulus, gModulus)))
								bound := d.Have(
									"the triangle inequality bounds the modulus",
									"∀x:A. x ∈ Ω ⇒ |c * f(x) + g(x)| ≤ |c| * |f(x)| + |g(x)|",
									By(complex_abs.AbsTriangle, complex_abs.AbsMul))
								d.Show(
									"a measurable function dominated by an integrable one is integrable",
									By(
										measure,
										measurableAffine,
										intMajorant,
										bound,
										measure_space.AEOfEverywhere.At(
											Ω,
											S,
											μ,
											d.TermAs[Set[A]]("λx:A. |c * f(x) + g(x)| ≤ |c| * |f(x)| + |g(x)|")),
										ComplexIntegrableDominated.At(Ω, S, μ, affine, majorant)))
							}),
						),
						Case(
							"in each coordinate the integral is the real linear combination of the parts' integrals",
							Simp(
								Fwd(complex_field.ComplexData.Ext),
								Fwd(complex_field.PartsAdd),
								Fwd(complex_field.PartsMul),
								Fwd(ComplexIntegralParts),
								Fwd(real_ring.RealSubDef),
								Rev(real_ring.MulLeftNeg)),
							Derive(func(d *Argument) {
								fParts := d.Conjuncts(
									d.Have(
										"the two parts of f are integrable",
										"real_integrable(Ω, S, μ, λx:A. re(f(x))) ∧ real_integrable(Ω, S, μ, λx:A. im(f(x)))",
										By(intF, At(ComplexIntegrableParts, Ω, S, μ, f))),
									"the real part of f is integrable",
									"the imaginary part of f is integrable")
								gParts := d.Conjuncts(
									d.Have(
										"the two parts of g are integrable",
										"real_integrable(Ω, S, μ, λx:A. re(g(x))) ∧ real_integrable(Ω, S, μ, λx:A. im(g(x)))",
										By(intG, At(ComplexIntegrableParts, Ω, S, μ, g))),
									"the real part of g is integrable",
									"the imaginary part of g is integrable")
								fRe := d.TermAs[Fun[A, Real]]("λx:A. re(f(x))")
								fIm := d.TermAs[Fun[A, Real]]("λx:A. im(f(x))")
								gRe := d.TermAs[Fun[A, Real]]("λx:A. re(g(x))")
								gIm := d.TermAs[Fun[A, Real]]("λx:A. im(g(x))")
								cRe := d.TermAs[Real]("re(c)")
								cIm := d.TermAs[Real]("im(c)")
								negCIm := d.TermAs[Real]("-im(c)")
								imaginaryCoordinate := d.Have(
									"in the imaginary coordinate, c · f + g is re(c) · "+
										"im(f) + im(c) · re(f) + im(g), integrated term by term",
									"measure_integral(Ω, S, μ, λx:A. re(c) * im(f(x)) + im(c) * re(f(x)) + im(g(x))) = "+
										"re(c) * measure_integral(Ω, S, μ, λx:A. im(f(x))) + "+
										"im(c) * measure_integral(Ω, S, μ, λx:A. re(f(x))) + "+
										"measure_integral(Ω, S, μ, λx:A. im(g(x)))",
									By(
										measure,
										fParts[1],
										fParts[0],
										gParts[1],
										At(realLinearCombination, Ω, S, μ, fIm, fRe, gIm, cRe, cIm)))
								realCoordinate := d.Have(
									"in the real coordinate, c · f + g is re(c) · re(f) "+
										"+ (−im(c)) · im(f) + re(g), integrated term by term",
									"measure_integral(Ω, S, μ, λx:A. re(c) * re(f(x)) + -im(c) * im(f(x)) + re(g(x))) = "+
										"re(c) * measure_integral(Ω, S, μ, λx:A. re(f(x))) + "+
										"-im(c) * measure_integral(Ω, S, μ, λx:A. im(f(x))) + "+
										"measure_integral(Ω, S, μ, λx:A. re(g(x)))",
									By(
										measure,
										fParts[0],
										fParts[1],
										gParts[0],
										At(realLinearCombination, Ω, S, μ, fRe, fIm, gRe, cRe, negCIm)))
								d.Show(
									"the two coordinates of the integral are these real integrals",
									By(imaginaryCoordinate, realCoordinate))
							}),
						),
					),
				)
			})
	}),
})}

// ComplexIntegralScale — a complex multiple of an integrable function is
// integrable, and the factor moves through the integral: c·f is
// (c − 1)·f + f, to which linearity applies.
var ComplexIntegralScale = complexIntegralScaleThm{family.Add(registry.ProofEntry{
	Name: "ComplexIntegralScale",
	Key:  "prop_b24240c93ad60383",
	Build: family.Theorem(Statement{
		Binders: "∀Ω:set(A). " +
			"∀S:set(set(A)). " +
			"∀μ:(set(A) → extended_nonneg_real). " +
			"∀f:(A → complex). " +
			"∀c:complex.",
		Hypotheses: []string{
			"measure_on(Ω, S, μ)",
			"complex_integrable(Ω, S, μ, f)",
		},
		Conclusion: "complex_integrable(Ω, S, μ, λx:A. c * f(x)) ∧ " +
			"complex_measure_integral(Ω, S, μ, λx:A. c * f(x)) = c * complex_measure_integral(Ω, S, μ, f)",
	}, func(
		a *Argument,
		Ω *Expr[Set[A]],
		S *Expr[Set[Set[A]]],
		μ *Arrow[Set[A], ExtendedNonnegReal],
		f *Arrow[A, Complex],
		c *Expr[Complex],
		measure, integrable Fact,
	) {
		split := a.Have(
			"c · f is (c − 1) · f + f",
			"(λx:A. c * f(x)) = (λx:A. (c - complex_of_real(&1)) * f(x) + f(x))",
			ByArith())
		a.Show(
			"linearity at c − 1, with f as the second summand, gives (c − 1) · ∫f + ∫f, which is c · ∫f",
			split.Rw(),
			ByArith(
				measure,
				integrable,
				ComplexIntegralLinear.At(Ω, S, μ, f, f, a.TermAs[Complex]("c - complex_of_real(&1)"))))
	}),
})}

// ComplexIntegralAdd — a sum of integrable functions is integrable, and its
// integral is the sum of their integrals: f + g is 1·f + g, to which
// linearity applies.
var ComplexIntegralAdd = complexIntegralAddThm{family.Add(registry.ProofEntry{
	Name: "ComplexIntegralAdd",
	Key:  "prop_d5878b0d2866978c",
	Build: family.Theorem(Statement{
		Binders: "∀Ω:set(A). ∀S:set(set(A)). ∀μ:(set(A) → extended_nonneg_real). ∀f g:(A → complex).",
		Hypotheses: []string{
			"measure_on(Ω, S, μ)",
			"complex_integrable(Ω, S, μ, f)",
			"complex_integrable(Ω, S, μ, g)",
		},
		Conclusion: "complex_integrable(Ω, S, μ, λx:A. f(x) + g(x)) ∧ " +
			"complex_measure_integral(Ω, S, μ, λx:A. f(x) + g(x)) = " +
			"complex_measure_integral(Ω, S, μ, f) + complex_measure_integral(Ω, S, μ, g)",
	}, func(
		a *Argument,
		Ω *Expr[Set[A]],
		S *Expr[Set[Set[A]]],
		μ *Arrow[Set[A], ExtendedNonnegReal],
		f, g *Arrow[A, Complex],
		measure, integrableF, integrableG Fact,
	) {
		sum := a.Have(
			"f + g is 1 · f + g",
			"(λx:A. f(x) + g(x)) = (λx:A. complex_of_real(&1) * f(x) + g(x))",
			ByArith())
		a.Show(
			"linearity at coefficient one gives 1 · ∫f + ∫g, which is ∫f + ∫g",
			sum.Rw(),
			ByArith(
				measure,
				integrableF,
				integrableG,
				ComplexIntegralLinear.At(Ω, S, μ, f, g, a.TermAs[Complex]("complex_of_real(&1)"))))
	}),
})}

// ComplexRealEmbedding — embedding a real integrable function in ℂ
// preserves integrability and carries its integral to the complex integral.
var ComplexRealEmbedding = complexRealEmbeddingThm{family.Add(registry.ProofEntry{
	Name: "ComplexRealEmbedding",
	Key:  "prop_2800733a8db6862e",
	Build: family.Theorem(Statement{
		Binders: "∀Ω:set(A). ∀S:set(set(A)). ∀μ:(set(A) → extended_nonneg_real). ∀f:(A → real).",
		Hypotheses: []string{
			"sigma_algebra_on(Ω, S)",
			"real_integrable(Ω, S, μ, f)",
		},
		Conclusion: "complex_integrable(Ω, S, μ, λx:A. complex_of_real(f(x))) ∧ " +
			"complex_measure_integral(Ω, S, μ, λx:A. complex_of_real(f(x))) = " +
			"complex_of_real(measure_integral(Ω, S, μ, f))",
	}, func(
		a *Argument,
		Ω *Expr[Set[A]],
		S *Expr[Set[Set[A]]],
		μ *Arrow[Set[A], ExtendedNonnegReal],
		f *Arrow[A, Real],
		sigma, integrable Fact,
	) {
		a.Show(
			"the real embedding in the complex integral",
			SplitConj(
				Case(
					"the parts are f and zero, and the modulus is |f|",
					Simp(
						Fwd(ComplexIntegrableDef),
						Fwd(ComplexMeasurableDef),
						Fwd(complex_field.PartsOfReal),
						Fwd(complex_abs.AbsOfReal)),
					By(
						sigma,
						integrable,
						measure_integral.RealIntegrableDef.At(Ω, S, μ, f),
						measurable_function.RealMeasurableConst.At(Ω, S, a.TermAs[Real]("&0")),
						measure_integral.IntegrableAbs.At(Ω, S, μ, f))),
				Case(
					"the imaginary part integrates to zero and the real part integrates to the integral of f",
					Simp(
						Fwd(ComplexIntegralDef),
						Fwd(complex_field.PartsOfReal),
						Fwd(measure_integral.IntegralZero),
						Fwd(comm_ring.MulRightZero.Read(complex_field.CommRing)),
						Fwd(comm_monoid.RightIdentity.Read(comm_ring.AddMonoid.Read(complex_field.CommRing)))),
					Refl()),
			),
		)
	}),
})}

// ComplexIntegralConjugate — conjugation preserves complex integrability
// and commutes with integration.
var ComplexIntegralConjugate = complexIntegralConjugateThm{family.Add(registry.ProofEntry{
	Name: "ComplexIntegralConjugate",
	Key:  "prop_bc20f6f6c6b67b8c",
	Build: family.Theorem(Statement{
		Binders:    "∀Ω:set(A). ∀S:set(set(A)). ∀μ:(set(A) → extended_nonneg_real). ∀f:(A → complex).",
		Hypotheses: []string{"sigma_algebra_on(Ω, S)", "complex_integrable(Ω, S, μ, f)"},
		Conclusion: "complex_integrable(Ω, S, μ, λx:A. conj(f(x))) ∧ " +
			"complex_measure_integral(Ω, S, μ, λx:A. conj(f(x))) = conj(complex_measure_integral(Ω, S, μ, f))",
	}, func(
		a *Argument,
		Ω *Expr[Set[A]],
		S *Expr[Set[Set[A]]],
		μ *Arrow[Set[A], ExtendedNonnegReal],
		f *Arrow[A, Complex],
		sigma, integrable Fact,
	) {
		a.Show(
			"conjugation preserves integrability and commutes with integration",
			SplitConj(
				Case(
					"conjugation preserves measurability and the modulus",
					Simp(Fwd(ComplexIntegrableDef), Fwd(complex_abs.AbsConj)),
					By(sigma, integrable, ComplexIntegrableDef.At(Ω, S, μ, f), ComplexMeasurableConj.At(Ω, S, f))),
				Case(
					"the real integral stays fixed and the imaginary integral changes sign",
					Simp(
						Fwd(ComplexIntegralDef),
						Rev(complex_field.StandardForm),
						Fwd(complex_field.ComplexConjDef),
						Fwd(complex_field.ComplexReDef),
						Fwd(complex_field.ComplexImDef),
						Fwd(measure_integral.IntegralNeg)),
					Refl()),
			),
		)
	}),
})}

// ComplexIntegralAE — almost-everywhere equal measurable complex functions
// have equivalent integrability and equal integrals.
var ComplexIntegralAE = complexIntegralAEThm{family.Add(registry.ProofEntry{
	Name: "ComplexIntegralAE",
	Key:  "prop_3aee4521ec88b219",
	Build: family.Theorem(Statement{
		Binders: "∀Ω:set(A). ∀S:set(set(A)). ∀μ:(set(A) → extended_nonneg_real). ∀f g:(A → complex).",
		Hypotheses: []string{
			"measure_on(Ω, S, μ)",
			"complex_measurable(Ω, S, f)",
			"complex_measurable(Ω, S, g)",
			"measure_ae_eq(Ω, S, μ, f, g)",
		},
		Conclusion: "(complex_integrable(Ω, S, μ, f) ⇔ complex_integrable(Ω, S, μ, g)) ∧ " +
			"complex_measure_integral(Ω, S, μ, f) = complex_measure_integral(Ω, S, μ, g)",
	}, func(
		a *Argument,
		Ω *Expr[Set[A]],
		S *Expr[Set[Set[A]]],
		μ *Arrow[Set[A], ExtendedNonnegReal],
		f, g *Arrow[A, Complex],
		measure, fMeasurable, gMeasurable, equalAE Fact,
	) {
		a.Show(
			"almost-everywhere equality preserves integrability and the integral",
			SplitConj(
				Case(
					"integrability is decided by the two moduli",
					Derive(func(b *Argument) {
						modulus := b.TermAs[Fun2[Complex, Complex, Real]]("λz:complex. λw:complex. |z|")
						moduliEqualAE := b.Have(
							"the moduli agree almost everywhere: the congruence, "+
								"stated for binary maps only, read at (z, w) ↦ |z|",
							"measure_ae_eq(Ω, S, μ, λx:A. |f(x)|, λx:A. |g(x)|)",
							By(measure, equalAE, measure_space.AEOperation.At(Ω, S, μ, f, g, f, g, modulus)))
						b.Show(
							"real integrability agrees for the measurable moduli",
							Simp(Fwd(ComplexIntegrableDef)),
							By(
								fMeasurable,
								gMeasurable,
								measure,
								moduliEqualAE,
								measure_space.MeasureSigmaAlgebra.Read(measure),
								ComplexMeasurableAbs.At(Ω, S, f),
								ComplexMeasurableAbs.At(Ω, S, g),
								measure_integral.IntegrableAE.At(
									Ω, S, μ,
									b.TermAs[Fun[A, Real]]("λx:A. |f(x)|"),
									b.TermAs[Fun[A, Real]]("λx:A. |g(x)|"))))
					})),
				Case(
					"the parts agree almost everywhere, by the same congruence read "+
						"at (z, w) ↦ re(z) and (z, w) ↦ im(z), so their integrals are equal",
					Simp(Fwd(ComplexIntegralDef)),
					By(
						measure,
						equalAE,
						measure_space.AEOperation.At(
							Ω, S, μ, f, g, f, g,
							a.TermAs[Fun2[Complex, Complex, Real]]("λz:complex. λw:complex. re(z)")),
						measure_integral.IntegralAE.At(
							Ω, S, μ,
							a.TermAs[Fun[A, Real]]("λx:A. re(f(x))"),
							a.TermAs[Fun[A, Real]]("λx:A. re(g(x))")),
						measure_space.AEOperation.At(
							Ω, S, μ, f, g, f, g,
							a.TermAs[Fun2[Complex, Complex, Real]]("λz:complex. λw:complex. im(z)")),
						measure_integral.IntegralAE.At(
							Ω, S, μ,
							a.TermAs[Fun[A, Real]]("λx:A. im(f(x))"),
							a.TermAs[Fun[A, Real]]("λx:A. im(g(x))")))),
			),
		)
	}),
})}

// ComplexIntegrableEqOn — a function that agrees on Ω with an integrable
// complex function is integrable with the same integral: its real part, its
// imaginary part and its modulus agree on Ω with those of the integrable one,
// so they are integrable, and the two parts have the integrals of the
// integrable one's, the integral reading only the values on Ω. It is not
// ComplexIntegralAE read at "equal on Ω": that law takes both functions
// measurable, and g is not assumed measurable here.
var ComplexIntegrableEqOn = complexIntegrableEqOnThm{family.Add(registry.ProofEntry{
	Name: "ComplexIntegrableEqOn",
	Key:  "prop_e17bca60d23a1542",
	Build: family.Theorem(Statement{
		Binders: "∀Ω:set(A). ∀S:set(set(A)). ∀μ:(set(A) → extended_nonneg_real). ∀f g:(A → complex).",
		Hypotheses: []string{
			"measure_on(Ω, S, μ)",
			"complex_integrable(Ω, S, μ, f)",
			"∀x:A. x ∈ Ω ⇒ f(x) = g(x)",
		},
		Conclusion: "complex_integrable(Ω, S, μ, g) ∧ " +
			"complex_measure_integral(Ω, S, μ, g) = complex_measure_integral(Ω, S, μ, f)",
	}, func(
		a *Argument,
		Ω *Expr[Set[A]],
		S *Expr[Set[Set[A]]],
		μ *Arrow[Set[A], ExtendedNonnegReal],
		f, g *Arrow[A, Complex],
		measure, integrable, agree Fact,
	) {
		part := func(text string) *Expr[Fun[A, Real]] { return a.TermAs[Fun[A, Real]](text) }
		parts := a.Conjuncts(
			a.Have(
				"the real part, the imaginary part and the modulus of "+
					"g agree on Ω with those of f, so they are integrable",
				"real_integrable(Ω, S, μ, λx:A. re(g(x))) ∧ "+
					"real_integrable(Ω, S, μ, λx:A. im(g(x))) ∧ "+
					"real_integrable(Ω, S, μ, λx:A. |g(x)|)",
				By(
					agree,
					integrable,
					ComplexIntegrableParts.At(Ω, S, μ, f),
					ComplexIntegrableDef.At(Ω, S, μ, f),
					measure_integral.RealIntegrableEqOn.At(Ω, S, μ, part("λx:A. re(f(x))"), part("λx:A. re(g(x))")),
					measure_integral.RealIntegrableEqOn.At(Ω, S, μ, part("λx:A. im(f(x))"), part("λx:A. im(g(x))")),
					measure_integral.RealIntegrableEqOn.At(Ω, S, μ, part("λx:A. |f(x)|"), part("λx:A. |g(x)|")))),
			"the real part of g is integrable",
			"so is its imaginary part",
			"and its modulus")
		sameReal := a.Have(
			"the real parts have one integral",
			"measure_integral(Ω, S, μ, λx:A. re(g(x))) = measure_integral(Ω, S, μ, λx:A. re(f(x)))",
			By(
				agree,
				measure,
				measure_integral.IntegralAE.At(Ω, S, μ, part("λx:A. re(g(x))"), part("λx:A. re(f(x))")),
				measure_space.AEEqualDef.At(Ω, S, μ, part("λx:A. re(g(x))"), part("λx:A. re(f(x))")),
				measure_space.AEOfEverywhere.At(Ω, S, μ, a.TermAs[Set[A]]("λx:A. re(g(x)) = re(f(x))"))))
		sameImaginary := a.Have(
			"and so do the imaginary parts",
			"measure_integral(Ω, S, μ, λx:A. im(g(x))) = measure_integral(Ω, S, μ, λx:A. im(f(x)))",
			By(
				agree,
				measure,
				measure_integral.IntegralAE.At(Ω, S, μ, part("λx:A. im(g(x))"), part("λx:A. im(f(x))")),
				measure_space.AEEqualDef.At(Ω, S, μ, part("λx:A. im(g(x))"), part("λx:A. im(f(x))")),
				measure_space.AEOfEverywhere.At(Ω, S, μ, a.TermAs[Set[A]]("λx:A. im(g(x)) = im(f(x))"))))
		a.Show(
			"g is integrable part by part, and its integral is assembled from the same two parts as f's",
			SplitConj(
				Case(
					"g is measurable with integrable modulus",
					By(
						parts[0],
						parts[1],
						parts[2],
						ComplexIntegrableDef.At(Ω, S, μ, g),
						ComplexMeasurableDef.At(Ω, S, g),
						measure_integral.RealIntegrableDef.At(Ω, S, μ, part("λx:A. re(g(x))")),
						measure_integral.RealIntegrableDef.At(Ω, S, μ, part("λx:A. im(g(x))")))),
				Case(
					"the two integrals have the same parts",
					By(sameReal, sameImaginary, ComplexIntegralDef.At(Ω, S, μ, g), ComplexIntegralDef.At(Ω, S, μ, f)))))
	}),
})}

// ComplexIntegrableOnEvent — an integrable complex function cut down to a
// measurable set E, zero off E, is integrable: its real and imaginary parts
// are those of the function cut down to E, which are measurable, and its
// modulus is measurable and at most the modulus of the function.
var ComplexIntegrableOnEvent = complexIntegrableOnEventThm{family.Add(registry.ProofEntry{
	Name: "ComplexIntegrableOnEvent",
	Key:  "prop_da30f2f575e4f1d1",
	Build: family.Theorem(Statement{
		Binders: "∀Ω:set(A). " +
			"∀S:set(set(A)). " +
			"∀μ:(set(A) → extended_nonneg_real). " +
			"∀E:set(A). " +
			"∀f:(A → complex).",
		Hypotheses: []string{
			"sigma_algebra_on(Ω, S)",
			"E ∈ S",
			"complex_integrable(Ω, S, μ, f)",
		},
		Conclusion: "complex_integrable(Ω, S, μ, «cut»)",
		Abbrev: Abbrev{
			{Name: "cut", Text: "λx:A. COND(x ∈ E, f(x), complex_of_real(&0))"},
		},
	}, func(
		a *Argument,
		Ω *Expr[Set[A]],
		S *Expr[Set[Set[A]]],
		μ *Arrow[Set[A], ExtendedNonnegReal],
		E *Expr[Set[A]],
		f *Arrow[A, Complex],
		sigma, event, integrable Fact,
	) {
		cut := a.TermAs[Fun[A, Complex]]("«cut»")
		parts := a.Conjuncts(
			a.Have(
				"the parts of f are measurable and its modulus is integrable",
				"real_measurable(Ω, S, λx:A. re(f(x))) ∧ "+
					"real_measurable(Ω, S, λx:A. im(f(x))) ∧ "+
					"real_integrable(Ω, S, μ, λx:A. |f(x)|)",
				By(integrable, ComplexIntegrableDef.At(Ω, S, μ, f), ComplexMeasurableDef.At(Ω, S, f))),
			"the real part of f is measurable",
			"so is its imaginary part",
			"and the modulus of f is integrable")
		measurable := a.Have(
			"the cut function is measurable: its parts are the parts of f cut down to E",
			"complex_measurable(Ω, S, «cut»)",
			By(
				ComplexMeasurableDef.At(Ω, S, cut),
				a.Have(
					"cutting down to E commutes with taking the real and the imaginary part",
					"real_measurable(Ω, S, λx:A. re(«cut»(x))) ∧ real_measurable(Ω, S, λx:A. im(«cut»(x)))",
					By(
						a.Have(
							"off E both parts of the cut function are 0",
							"∀x:A. re(«cut»(x)) = COND(x ∈ E, re(f(x)), &0) ∧ im(«cut»(x)) = COND(x ∈ E, im(f(x)), &0)",
							By(complex_field.PartsOfReal)),
						event,
						sigma,
						parts[0],
						parts[1],
						measurable_function.RealMeasurableOnEvent.At(
							Ω, S, E, a.TermAs[Fun[A, Real]]("λx:A. re(f(x))")),
						measurable_function.RealMeasurableOnEvent.At(
							Ω, S, E, a.TermAs[Fun[A, Real]]("λx:A. im(f(x))"))))))
		dominated := a.Have(
			"on Ω the modulus of the cut function is at most that of f",
			"∀x:A. x ∈ Ω ⇒ |complex_abs(«cut»(x))| ≤ |f(x)|",
			Derive(func(b *Argument) {
				x := b.FixAs[A]("x")
				b.Assume()
				value := b.TermAs[Complex]("«cut»(x)")
				b.Cases(b.Term("x ∈ E"))
				b.When(
					"on E it is the modulus of f",
					func(c *Argument, in Fact) {
						c.Show(
							"a modulus is nonnegative, so its absolute value is itself",
							ByArith(in, complex_abs.AbsNonneg.At(value)))
					})
				b.Otherwise(
					"off E it is 0",
					func(c *Argument, out Fact) {
						c.Show(
							"the modulus of 0 is 0, below every modulus",
							ByArith(
								out,
								complex_abs.AbsNonneg.At(value),
								complex_abs.AbsNonneg.At(f.Apply(x)),
								complex_abs.AbsOfReal.At(c.TermAs[Real]("&0"))))
					})
			}))
		a.Show(
			"the cut function is measurable with modulus dominated by the integrable modulus of f",
			By(
				measurable,
				ComplexIntegrableDef.At(Ω, S, μ, cut),
				a.Have(
					"its modulus is integrable",
					"real_integrable(Ω, S, μ, λx:A. |«cut»(x)|)",
					By(
						dominated,
						sigma,
						measurable,
						parts[2],
						ComplexMeasurableAbs.At(Ω, S, cut),
						measure_integral.IntegrableDominated.At(
							Ω,
							S,
							μ,
							a.TermAs[Fun[A, Real]]("λx:A. |«cut»(x)|"),
							a.TermAs[Fun[A, Real]]("λx:A. |f(x)|"))))))
	}),
})}
