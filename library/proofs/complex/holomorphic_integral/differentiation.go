package holomorphic_integral

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/complex/cauchy_integral"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_abs"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_derivative"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_field"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_topology"
	"github.com/euc-ai/xugo/library/proofs/complex/path_integral"
	"github.com/euc-ai/xugo/library/proofs/measure/complex_measure_integral"
	"github.com/euc-ai/xugo/library/proofs/measure/measure_space"
	"github.com/euc-ai/xugo/library/proofs/real/real_sup_inf"
	"github.com/euc-ai/xugo/library/registry"
)

// HolomorphicIntegral — a parameter integral is holomorphic, and differentiates under the
// integral sign, when the family is holomorphic in the parameter off one null set and the
// integrand and its derivative share an integrable bound on a closed disk around each point:
// on a disk inside both U and the domination disk, the integral along the segment from c to w
// bounds each difference quotient by the majorant; the quotient, extended by D outside the
// disk, is measurable and dominated along every sequence tending to c, so dominated
// convergence carries its pointwise limit, the derivative, through the integral.
var HolomorphicIntegral = holomorphicIntegralThm{family.Add(registry.ProofEntry{
	Name: "HolomorphicIntegral",
	Key:  "prop_519869b9e3ed079a",
	Build: family.Sections(Statement{
		Binders: "∀X:set(A). " +
			"∀S:set(set(A)). " +
			"∀m:(set(A) → extended_nonneg_real). " +
			"∀U:set(complex). " +
			"∀F D:(complex → A → complex). " +
			"∀N:set(A).",
		Hypotheses: []string{
			"measure_on(X, S, m)",
			"U ∈ complex_topology",
			"N ∈ S",
			"m(N) = extended_of_real(&0)",
			"∀z:complex. z ∈ U ⇒ complex_measurable(X, S, F(z)) ∧ complex_measurable(X, S, D(z))",
			"∀x:A. ∀z:complex. x ∈ X ∖ N ∧ z ∈ U ⇒ complex_derivative_at(λs:complex. F(s, x), z, D(z, x))",
			"∀z:complex. " +
				"    z ∈ U ⇒ " +
				"    ∃r:real. ∃g:(A → real). " +
				"        &0 < r ∧ " +
				"        real_integrable(X, S, m, g) ∧ " +
				"        (∀s:complex. ∀x:A. |s - z| ≤ r ∧ x ∈ X ∖ N ⇒ |F(s, x)| + |D(s, x)| ≤ g(x))",
		},
		Conclusion: "holomorphic_on(U, λs:complex. complex_measure_integral(X, S, m, F(s))) ∧ " +
			"(∀s:complex. " +
			"    s ∈ U ⇒ " +
			"    complex_integrable(X, S, m, F(s)) ∧ " +
			"    complex_integrable(X, S, m, D(s)) ∧ " +
			"    complex_derivative_at(λz:complex. complex_measure_integral(X, S, m, F(z)), " +
			"        s, " +
			"        complex_measure_integral(X, S, m, D(s))))",
		Abbrev: Abbrev{
			{Name: "segInt", Text: "λf:(complex → complex). λc w:complex. " +
				"    path_integral(f, segment_path(c, w), λt:real. w - c, &0, &1)"},
			{Name: "quot", Text: "λF:(complex → A → complex). λc w:complex. λx:A. " +
				"    (F(w, x) - F(c, x)) / (w - c)"},
		},
	},
		func(ctx *Script, headline string) *GoalStackNode {
			segmentBound := ctx.Lemma(Statement{
				Binders: "∀U:set(complex). ∀f d:(complex → complex). ∀c w:complex. ∀r M:real.",
				Hypotheses: []string{
					"U ∈ complex_topology",
					"∀z:complex. z ∈ U ⇒ complex_derivative_at(f, z, d(z))",
					"∀z:complex. |z - c| < r ⇒ z ∈ U ∧ |d(z)| ≤ M",
					"&0 < |w - c|",
					"|w - c| < r",
				},
				Conclusion: "|(f(w) - f(c)) / (w - c)| ≤ M",
			}, func(
				a *Argument,
				U *Expr[Set[Complex]],
				f, d *Arrow[Complex, Complex],
				c, w *Expr[Complex],
				r, M *Expr[Real],
				open, derivative, diskBound, distinct, inDisk Fact,
			) {
				holo := a.Have(
					"the pointwise derivatives make f holomorphic",
					"holomorphic_on(U, f)",
					Simp(Fwd(complex_derivative.HolomorphicOnDef)),
					Derive(func(b *Argument) {
						z := b.FixAs[Complex]("z")
						inU := b.Assume()
						b.Take(d.Apply(z))
						b.Show(
							"d gives the derivative at each point",
							By(inU, derivative.At(z)))
					}))
				g, holomorphicDerivative := a.ObtainAs[Fun[Complex, Complex]](
					"choose the holomorphic derivative of f",
					"∃g:(complex → complex). "+
						"    (∀z:complex. z ∈ U ⇒ complex_derivative_at(f, z, g(z))) ∧ holomorphic_on(U, g)",
					By(open, holo, cauchy_integral.HolomorphicDerivative.At(U, f)),
					Named("g"))
				parts := a.Conjuncts(
					holomorphicDerivative,
					"derivative of f",
					"holomorphic on the open set")
				agree := a.Have(
					"the two derivatives agree by uniqueness",
					"∀z:complex. z ∈ U ⇒ d(z) = g(z)",
					Derive(func(b *Argument) {
						z := b.FixAs[Complex]("z")
						inU := b.Assume()
						b.Show(
							"d and g give the derivative at the same point",
							By(
								inU,
								derivative.At(z),
								parts[0].At(z),
								complex_derivative.DerivativeUnique.At(f, z, d.Apply(z), b.TermAs[Complex]("g(z)"))))
					}))
				holoD := a.Have(
					"the given derivative is holomorphic",
					"holomorphic_on(U, d)",
					By(open, parts[1], agree, complex_derivative.HolomorphicOnAgree.At(U, d, g)))
				along := a.Have(
					"on the segment the derivative is continuous and bounded",
					Statement{
						Binders:    "∀t:real.",
						Hypotheses: []string{"&0 ≤ t", "t ≤ &1"},
						Conclusion: "complex_derivative_at(f, segment_path(c, w, t), d(segment_path(c, w, t))) ∧ " +
							"complex_continuous_at(d, segment_path(c, w, t)) ∧ " +
							"|d(segment_path(c, w, t))| ≤ M",
					},
					Derive(func(b *Argument) {
						t := b.FixAs[Real]("t")
						unit := b.Assume()
						point := b.TermAs[Complex]("segment_path(c, w, t)")
						displacement := b.Have(
							"the segment displacement is a real multiple of the increment",
							"segment_path(c, w, t) - c = complex_of_real(t) * (w - c)",
							ByArith(path_integral.SegmentPathDef.At(c, w, t)))
						length := b.Have(
							"the segment displacement has length scaled by t",
							"|segment_path(c, w, t) - c| = t * |w - c|",
							By(
								Normalized,
								displacement,
								unit,
								complex_abs.AbsOfNonnegReal.At(t),
								complex_abs.AbsMul.At(b.TermAs[Complex]("complex_of_real(t)"), b.TermAs[Complex]("w - c"))))
						inside := b.Have(
							"the segment stays inside the disk",
							"|segment_path(c, w, t) - c| < r",
							ByArith(length, inDisk, distinct, unit))
						b.Show(
							"the disk supplies the bound and holomorphicity supplies continuity",
							By(
								inside,
								diskBound.At(point),
								derivative.At(point),
								holoD,
								complex_derivative.HolomorphicOnContinuousAt.At(U, d, point)))
					}))
				primitive := a.Have(
					"the segment integral gives the increment of f",
					"«segInt»(d, c, w) = f(w) - f(c)",
					By(along, cauchy_integral.SegmentIntegralPrimitive.At(f, d, c, w)))
				increment := a.Have(
					"the increment is bounded by the segment length times M",
					"|f(w) - f(c)| ≤ M * |w - c|",
					By(primitive, along, cauchy_integral.SegmentIntegralBound.At(d, c, w, M)))
				a.Show(
					"divide the increment estimate by the positive segment length",
					ByArith(
						increment,
						distinct,
						complex_abs.AbsDiv.At(a.TermAs[Complex]("f(w) - f(c)"), a.TermAs[Complex]("w - c"))))
			})

			integralQuotient := ctx.Lemma(Statement{
				Binders: "∀X:set(A). " +
					"∀S:set(set(A)). " +
					"∀m:(set(A) → extended_nonneg_real). " +
					"∀f g:(A → complex). " +
					"∀d:complex.",
				Hypotheses: []string{
					"measure_on(X, S, m)",
					"complex_integrable(X, S, m, f)",
					"complex_integrable(X, S, m, g)",
				},
				Conclusion: "complex_measure_integral(X, S, m, λx:A. (f(x) - g(x)) / d) = " +
					"(complex_measure_integral(X, S, m, f) - complex_measure_integral(X, S, m, g)) / d",
			}, func(a *Argument, X *Expr[Set[A]], S *Expr[Set[Set[A]]], m *Arrow[Set[A], ExtendedNonnegReal],
				f, g *Arrow[A, Complex], d *Expr[Complex], measure, intF, intG Fact) {
				difference := a.TermAs[Fun[A, Complex]]("λx:A. f(x) - g(x)")
				subtract := a.Have(
					"subtraction is addition with coefficient minus one",
					"(λx:A. f(x) - g(x)) = (λx:A. -complex_of_real(&1) * g(x) + f(x))",
					ByArith())
				linear := a.Have(
					"the integral of a difference is the difference of the integrals",
					"complex_integrable(X, S, m, λx:A. f(x) - g(x)) ∧ "+
						"complex_measure_integral(X, S, m, λx:A. f(x) - g(x)) = "+
						"complex_measure_integral(X, S, m, f) - complex_measure_integral(X, S, m, g)",
					ByArith(
						subtract,
						measure,
						intF,
						intG,
						complex_measure_integral.ComplexIntegralLinear.At(X, S, m, g, f,
							a.TermAs[Complex]("-complex_of_real(&1)"))))
				divide := a.Have(
					"division scales the difference by the inverse denominator",
					"(λx:A. (f(x) - g(x)) / d) = (λx:A. complex_inv(d) * (f(x) - g(x)))",
					ByArith(complex_field.ComplexDivDef))
				a.Show(
					"the inverse denominator passes through the integral",
					ByArith(
						divide,
						measure,
						linear,
						complex_measure_integral.ComplexIntegralScale.At(X, S, m, difference,
							a.TermAs[Complex]("complex_inv(d)")),
						complex_field.ComplexDivDef.At(
							a.TermAs[Complex]("complex_measure_integral(X, S, m, f) - complex_measure_integral(X, S, m, g)"),
							d)))
			})

			localDerivative := ctx.Lemma(Statement{
				Binders: "∀X:set(A). " +
					"∀S:set(set(A)). " +
					"∀m:(set(A) → extended_nonneg_real). " +
					"∀F:(complex → A → complex). " +
					"∀D:(A → complex). " +
					"∀c:complex. " +
					"∀r:real. " +
					"∀g:(A → real).",
				Hypotheses: []string{
					"measure_on(X, S, m)",
					"&0 < r",
					"∀w:complex. |w - c| < r ⇒ complex_integrable(X, S, m, F(w))",
					"complex_measurable(X, S, D)",
					"real_integrable(X, S, m, g)",
					"measure_ae(X, S, m, λx:A. |D(x)| ≤ g(x))",
					"measure_ae(X, S, m, λx:A. complex_derivative_at(λz:complex. F(z, x), c, D(x)))",
					"∀w:complex. &0 < |w - c| ∧ |w - c| < r ⇒ measure_ae(X, S, m, λx:A. |«quot»(F, c, w, x)| ≤ g(x))",
				},
				Conclusion: "complex_derivative_at(λz:complex. complex_measure_integral(X, S, m, F(z)), " +
					"    c, " +
					"    complex_measure_integral(X, S, m, D))",
			}, func(
				a *Argument,
				X *Expr[Set[A]],
				S *Expr[Set[Set[A]]],
				m *Arrow[Set[A], ExtendedNonnegReal],
				F *Arrow2[Complex, A, Complex],
				D *Arrow[A, Complex],
				c *Expr[Complex],
				r *Expr[Real],
				g *Arrow[A, Real],
				measure, radius, integrable, measurableD, majorant, boundD, derivative, boundQuotient Fact,
			) {
				integralD := a.TermAs[Complex]("complex_measure_integral(X, S, m, D)")
				// A sequence approaching c may start outside the disk. Extending the quotient by D there
				// gives measurable terms with the same integrable bound throughout the sequence.
				_, qDef := a.LetAs[Fun2[Complex, A, Complex]](
					"q", "λw:complex. COND(|w - c| < r, «quot»(F, c, w), D)")
				inDisk := a.Have(
					"on the disk the extended quotient agrees with the difference quotient",
					"∀w:complex. |w - c| < r ⇒ q(w) = «quot»(F, c, w)",
					Derive(func(b *Argument) {
						b.FixAs[Complex]("w")
						near := b.Assume()
						b.Show(
							"the conditional selects the difference quotient",
							By(qDef, near))
					}))
				outside := a.Have(
					"outside the disk the extended quotient equals D",
					"∀w:complex. ¬(|w - c| < r) ⇒ q(w) = D",
					Derive(func(b *Argument) {
						b.FixAs[Complex]("w")
						far := b.Assume()
						b.Show(
							"the conditional selects D",
							By(qDef, far))
					}))
				center := a.Have(
					"the center lies in the disk",
					"|c - c| < r",
					ByArith(radius, complex_abs.AbsOfNonnegReal.At(a.TermAs[Real]("real_of_num(0)"))))
				intCenter := a.Have(
					"F at the center is integrable",
					"complex_integrable(X, S, m, F(c))",
					By(center, integrable.At(c)))
				properties := a.Have(
					"every quotient away from the center is measurable and dominated",
					"∀w:complex. w ≠ c ⇒ complex_measurable(X, S, q(w)) ∧ measure_ae(X, S, m, λx:A. |q(w, x)| ≤ g(x))",
					Derive(func(b *Argument) {
						w := b.FixAs[Complex]("w")
						distinct := b.Assume()
						b.Cases(b.TermAs[Bool]("|w - c| < r"))
						b.When(
							"inside the disk use the quotient estimate",
							func(e *Argument, near Fact) {
								atW := e.TermAs[Fun[A, Complex]]("F(w)")
								atC := e.TermAs[Fun[A, Complex]]("F(c)")
								distance := e.Have(
									"distinct points have positive distance",
									"&0 < |w - c|",
									ByArith(distinct, complex_abs.AbsPosIffNonzero.At(e.TermAs[Complex]("w - c"))))
								intW := e.Have(
									"F at the nearby point is integrable",
									"complex_integrable(X, S, m, F(w))",
									By(near, integrable.At(w)))
								measurableDifference := e.Have(
									"subtract the two measurable integrands",
									"complex_measurable(X, S, λx:A. F(w, x) - F(c, x))",
									By(
										measure,
										intW,
										intCenter,
										measure_space.MeasureSigmaAlgebra.At(X, S, m),
										complex_measure_integral.ComplexIntegrableDef.At(X, S, m, atW),
										complex_measure_integral.ComplexIntegrableDef.At(X, S, m, atC),
										complex_measure_integral.ComplexMeasurableSub.At(X, S, atW, atC)))
								scale := e.Have(
									"the quotient is a constant multiple of the difference",
									"«quot»(F, c, w) = (λx:A. complex_inv(w - c) * (F(w, x) - F(c, x)))",
									ByArith(complex_field.ComplexDivDef))
								e.Show(
									"scaling preserves measurability and the quotient has the given majorant",
									By(
										near,
										distance,
										inDisk.At(w),
										boundQuotient.At(w),
										measure,
										measurableDifference,
										scale,
										measure_space.MeasureSigmaAlgebra.At(X, S, m),
										complex_measure_integral.ComplexMeasurableScale.At(X, S,
											e.TermAs[Fun[A, Complex]]("λx:A. F(w, x) - F(c, x)"),
											e.TermAs[Complex]("complex_inv(w - c)"))))
							})
						b.Otherwise(
							"outside the disk inherit the properties of D",
							func(e *Argument, far Fact) {
								e.Show(
									"D is measurable and dominated",
									By(Normalized, far, outside.At(w), measurableD, boundD))
							})
					}))
				integrated := a.Have(
					"inside the disk the integral is the difference quotient of the integral",
					Statement{
						Binders:    "∀w:complex.",
						Hypotheses: []string{"|w - c| < r"},
						Conclusion: "complex_measure_integral(X, S, m, q(w)) = " +
							"(complex_measure_integral(X, S, m, F(w)) - complex_measure_integral(X, S, m, F(c))) / (w - c)",
					},
					Derive(func(b *Argument) {
						w := b.FixAs[Complex]("w")
						near := b.Assume()
						b.Show(
							"integration commutes with the quotient's subtraction and scaling",
							By(
								near,
								measure,
								intCenter,
								inDisk.At(w),
								integrable.At(w),
								At(integralQuotient, X, S, m,
									b.TermAs[Fun[A, Complex]]("F(w)"), b.TermAs[Fun[A, Complex]]("F(c)"),
									b.TermAs[Complex]("w - c"))))
					}))
				sequential := a.Have(
					"integration preserves the quotient limit along every sequence approaching c",
					Statement{
						Binders:    "∀u:(num → complex).",
						Hypotheses: []string{"∀n:num. u(n) ≠ c", "u ⟶ c"},
						Conclusion: "(λn:num. complex_measure_integral(X, S, m, q(u(n)))) ⟶ " +
							"complex_measure_integral(X, S, m, D)",
					},
					Derive(func(b *Argument) {
						b.FixAs[Fun[Nat, Complex]]("u")
						sequence := b.Assume()
						pointwise := b.Have(
							"at each differentiable point the quotient approaches D",
							Statement{
								Binders:    "∀x:A.",
								Hypotheses: []string{"x ∈ X", "complex_derivative_at(λz:complex. F(z, x), c, D(x))"},
								Conclusion: "(λn:num. |q(u(n), x) - D(x)|) ⟶ real_of_num(0)",
							},
							Derive(func(e *Argument) {
								x := e.FixAs[A]("x")
								pointDerivative := e.Assume()
								extended := e.TermAs[Fun[Complex, Complex]]("λw:complex. q(w, x)")
								neighborhood := e.Have(
									"near c the pointwise extension agrees with the original quotient",
									"∀w:complex. &0 < |w - c| ∧ |w - c| < r ⇒ q(w, x) = «quot»(F, c, w, x)",
									Derive(func(i *Argument) {
										w := i.FixAs[Complex]("w")
										near := i.Assume()
										i.Show(
											"evaluate the agreement of the argument functions at x",
											By(Normalized, near, inDisk.At(w)))
									}))
								local := e.Have(
									"the two pointwise quotients have the same limit at c",
									"complex_limit_at(λw:complex. q(w, x), c) = complex_limit_at(λw:complex. «quot»(F, c, w, x), c)",
									By(
										radius,
										neighborhood,
										complex_topology.LimitAtLocal.At(extended,
											e.TermAs[Fun[Complex, Complex]]("λw:complex. «quot»(F, c, w, x)"), c, r)))
								limitAt := e.Have(
									"the derivative gives the extended quotient's pointwise limit",
									"(λw:complex. q(w, x)) ⟶ D(x) (at c)",
									By(
										local,
										pointDerivative,
										complex_derivative.ComplexDerivativeAtDef.At(
											e.TermAs[Fun[Complex, Complex]]("λz:complex. F(z, x)"), c, D.Apply(x))))
								limitSequence := e.Have(
									"the pointwise quotient converges along the sequence",
									"(λn:num. q(u(n), x)) ⟶ D(x)",
									By(sequence, limitAt, complex_topology.LimitAtSequential.At(extended, c, D.Apply(x))))
								e.Show(
									"the distance to the derivative tends to zero",
									By(
										limitSequence,
										complex_topology.LimitIffDistanceToZero.At(
											e.TermAs[Fun[Nat, Complex]]("λn:num. q(u(n), x)"), D.Apply(x))))
							}))
						aeLimit := b.Have(
							"the quotient converges almost everywhere",
							"measure_ae(X, S, m, λx:A. (λn:num. |q(u(n), x) - D(x)|) ⟶ real_of_num(0))",
							By(
								pointwise,
								derivative,
								measure_space.AEMono.At(X, S, m,
									b.TermAs[Set[A]]("λx:A. complex_derivative_at(λz:complex. F(z, x), c, D(x))"),
									b.TermAs[Set[A]]("λx:A. (λn:num. |q(u(n), x) - D(x)|) ⟶ real_of_num(0)"))))
						avoids := b.Conjuncts(
							sequence,
							"all terms differ from the center",
							"the terms tend to the center")[0]
						terms := b.Have(
							"all quotient terms are measurable and share the majorant",
							"∀n:num. complex_measurable(X, S, q(u(n))) ∧ measure_ae(X, S, m, λx:A. |q(u(n), x)| ≤ g(x))",
							Derive(func(e *Argument) {
								n := e.FixAs[Nat]("n")
								e.Show(
									"the sequence avoids the center",
									By(avoids.At(n), properties.At(e.TermAs[Complex]("u(n)"))))
							}))
						convergence := b.Have(
							"dominated convergence gives convergence in modulus of the integrals",
							"(λn:num. |complex_measure_integral(X, S, m, q(u(n))) - complex_measure_integral(X, S, m, D)|) ⟶ "+
								"real_of_num(0)",
							By(
								measure,
								terms,
								measurableD,
								majorant,
								aeLimit,
								complex_measure_integral.ComplexDominatedConvergenceAE.At(X, S, m,
									b.TermAs[Fun2[Nat, A, Complex]]("λn:num. q(u(n))"), D, g)))
						b.Show(
							"the integrated sequence converges to the integral of D",
							By(
								convergence,
								complex_topology.LimitIffDistanceToZero.At(
									b.TermAs[Fun[Nat, Complex]]("λn:num. complex_measure_integral(X, S, m, q(u(n)))"),
									integralD)))
					}))
				integratedQuotient := a.TermAs[Fun[Complex, Complex]](
					"λw:complex. complex_measure_integral(X, S, m, q(w))")
				limit := a.Have(
					"the integrated extended quotient has the required limit",
					"(λw:complex. complex_measure_integral(X, S, m, q(w))) ⟶ "+
						"complex_measure_integral(X, S, m, D) (at c)",
					By(sequential, complex_topology.LimitAtSequential.At(integratedQuotient, c, integralD)))
				punctured := a.Have(
					"on the punctured disk the integrated extended quotient is the actual quotient",
					Statement{
						Binders:    "∀w:complex.",
						Hypotheses: []string{"&0 < |w - c|", "|w - c| < r"},
						Conclusion: "complex_measure_integral(X, S, m, q(w)) = " +
							"(complex_measure_integral(X, S, m, F(w)) - complex_measure_integral(X, S, m, F(c))) / (w - c)",
					},
					Derive(func(b *Argument) {
						w := b.FixAs[Complex]("w")
						near := b.Assume()
						b.Show(
							"integrate the pointwise quotient on the disk",
							By(near, integrated.At(w)))
					}))
				local := a.Have(
					"the difference quotient of the integral has the same limit at c",
					"complex_limit_at(λw:complex. complex_measure_integral(X, S, m, q(w)), c) = "+
						"complex_limit_at(λw:complex. "+
						"        (complex_measure_integral(X, S, m, F(w)) - complex_measure_integral(X, S, m, F(c))) / "+
						"        (w - c), "+
						"    c)",
					By(
						radius,
						punctured,
						complex_topology.LimitAtLocal.At(integratedQuotient,
							a.TermAs[Fun[Complex, Complex]]("λw:complex. "+
								"    (complex_measure_integral(X, S, m, F(w)) - complex_measure_integral(X, S, m, F(c))) / "+
								"    (w - c)"),
							c, r)))
				a.Show(
					"the quotient limit is precisely the derivative of the integral",
					By(
						limit,
						local,
						complex_derivative.ComplexDerivativeAtDef.At(
							a.TermAs[Fun[Complex, Complex]]("λw:complex. complex_measure_integral(X, S, m, F(w))"),
							c, integralD)))
			})

			return ctx.Theorem(headline,
				func(a *Argument, X *Expr[Set[A]], S *Expr[Set[Set[A]]], m *Arrow[Set[A], ExtendedNonnegReal],
					U *Expr[Set[Complex]], F, D *Arrow2[Complex, A, Complex], N *Expr[Set[A]],
					measure, open, measurableN, nullN, measurable, pointDerivative, disks Fact) {
					centreBounds := a.Have(
						"a common bound on a disk dominates F and D at its centre almost everywhere",
						Statement{
							Binders: "∀c:complex. ∀r:real. ∀g:(A → real).",
							Hypotheses: []string{
								"&0 < r",
								"∀s:complex. ∀x:A. |s - c| ≤ r ∧ x ∈ X ∖ N ⇒ |F(s, x)| + |D(s, x)| ≤ g(x)",
							},
							Conclusion: "measure_ae(X, S, m, λx:A. |F(c, x)| ≤ g(x)) ∧ " +
								"measure_ae(X, S, m, λx:A. |D(c, x)| ≤ g(x))",
						},
						Derive(func(b *Argument) {
							c := b.FixAs[Complex]("c")
							b.FixAs[Real]("r")
							b.FixAs[Fun[A, Real]]("g")
							local := b.Conjuncts(
								b.Assume(),
								"the radius is positive",
								"the bound holds on the closed disk off N")
							bounds := b.Have(
								"at the centre both moduli are bounded by the majorant outside N",
								"∀x:A. x ∈ X ∧ x ∉ N ⇒ |F(c, x)| ≤ g(x) ∧ |D(c, x)| ≤ g(x)",
								Derive(func(e *Argument) {
									x := e.FixAs[A]("x")
									good := e.Assume()
									inDifference := e.Have(
										"the point belongs to the complement of N in X",
										"x ∈ X ∖ N",
										BySets(good))
									center := e.Have(
										"the center belongs to its closed domination disk",
										"|c - c| ≤ r",
										ByArith(local[0], complex_abs.AbsOfNonnegReal.At(e.TermAs[Real]("real_of_num(0)"))))
									e.Show(
										"each nonnegative modulus is bounded by their sum",
										ByArith(
											center,
											inDifference,
											local[1].At(c, x),
											complex_abs.AbsNonneg.At(F.Apply(c, x)),
											complex_abs.AbsNonneg.At(D.Apply(c, x))))
								}))
							b.Show(
								"off the null set N both bounds hold almost everywhere",
								By(
									bounds,
									measurableN,
									nullN,
									measure_space.AEOffNull.At(X, S, m, N, b.TermAs[Set[A]]("λx:A. |F(c, x)| ≤ g(x)")),
									measure_space.AEOffNull.At(X, S, m, N, b.TermAs[Set[A]]("λx:A. |D(c, x)| ≤ g(x)"))))
						}))
					integrable := a.Have(
						"both parameter slices are integrable at every point of the open set",
						"∀c:complex. c ∈ U ⇒ complex_integrable(X, S, m, F(c)) ∧ complex_integrable(X, S, m, D(c))",
						Derive(func(b *Argument) {
							c := b.FixAs[Complex]("c")
							inU := b.Assume()
							r, g, local := b.Unpack2As[Real, Fun[A, Real]](GroupPremises(inU, disks.At(c)), "r", "g")
							parts := b.Conjuncts(
								local,
								"the domination radius is positive",
								"the majorant is integrable",
								"the function and derivative have a common disk bound")
							b.Show(
								"measurability and domination at the centre give integrability of both slices",
								By(
									inU,
									measure,
									parts[0],
									parts[1],
									parts[2],
									measurable.At(c),
									centreBounds.At(c, r, g),
									complex_measure_integral.ComplexIntegrableDominated.At(
										X, S, m, b.TermAs[Fun[A, Complex]]("F(c)"), g),
									complex_measure_integral.ComplexIntegrableDominated.At(
										X, S, m, b.TermAs[Fun[A, Complex]]("D(c)"), g)))
						}))
					differentiates := a.Have(
						"the derivative passes through the integral at every point of the open set",
						Statement{
							Binders:    "∀c:complex.",
							Hypotheses: []string{"c ∈ U"},
							Conclusion: "complex_derivative_at(λz:complex. complex_measure_integral(X, S, m, F(z)), " +
								"    c, " +
								"    complex_measure_integral(X, S, m, D(c)))",
						},
						Derive(func(b *Argument) {
							c := b.FixAs[Complex]("c")
							inU := b.Assume()
							r, g, local := b.Unpack2As[Real, Fun[A, Real]](GroupPremises(inU, disks.At(c)), "r", "g")
							parts := b.Conjuncts(
								local,
								"the domination radius is positive",
								"the majorant is integrable",
								"the function and derivative have a common disk bound")
							R, openDisk := b.ObtainAs[Real](
								"choose an open disk around c inside U",
								"∃R:real. &0 < R ∧ (∀w:complex. |w - c| < R ⇒ w ∈ U)",
								By(open, inU, complex_topology.ComplexOpenIff.At(U)),
								Named("R"))
							openParts := b.Conjuncts(
								openDisk,
								"the open radius is positive",
								"the open disk is inside U")
							radius := b.TermAs[Real]("min(r, R)")
							positive := b.Have(
								"the smaller radius is positive",
								"&0 < min(r, R)",
								By(openParts[0], parts[0], real_sup_inf.LessThanMin.At(r, R, b.TermAs[Real]("real_of_num(0)"))))
							within := b.Have(
								"the smaller disk lies in U and in the domination disk",
								"∀w:complex. |w - c| < min(r, R) ⇒ w ∈ U ∧ |w - c| ≤ r",
								Derive(func(e *Argument) {
									w := e.FixAs[Complex]("w")
									near := e.Assume()
									both := e.Have(
										"the distance is below both radii",
										"|w - c| < r ∧ |w - c| < R",
										By(near, real_sup_inf.LessThanMin.At(r, R, e.TermAs[Real]("|w - c|"))))
									e.Show(
										"openness supplies membership and the other radius supplies domination",
										ByArith(both, openParts[1].At(w)))
								}))
							differentiableOffN := b.Have(
								"at the center the integrand differentiates outside N",
								"∀x:A. x ∈ X ∧ x ∉ N ⇒ complex_derivative_at(λz:complex. F(z, x), c, D(c, x))",
								Derive(func(e *Argument) {
									x := e.FixAs[A]("x")
									good := e.Assume()
									inDifference := e.Have(
										"the point belongs to the complement of N in X",
										"x ∈ X ∖ N",
										BySets(good))
									e.Show(
										"the hypothesis gives the pointwise derivative at c",
										By(inDifference, inU, pointDerivative.At(x, c)))
								}))
							derivativeAE := b.Have(
								"the pointwise derivative holds almost everywhere at c",
								"measure_ae(X, S, m, λx:A. complex_derivative_at(λz:complex. F(z, x), c, D(c, x)))",
								By(
									differentiableOffN,
									measurableN,
									nullN,
									measure_space.AEOffNull.At(X, S, m, N,
										b.TermAs[Set[A]]("λx:A. complex_derivative_at(λz:complex. F(z, x), c, D(c, x))"))))
							derivativeBoundAE := b.Have(
								"the derivative at c is dominated almost everywhere",
								"measure_ae(X, S, m, λx:A. |D(c, x)| ≤ g(x))",
								By(parts[0], parts[2], centreBounds.At(c, r, g)))
							quotientBound := b.Have(
								"the same majorant dominates all nearby difference quotients",
								Statement{
									Binders:    "∀w:complex.",
									Hypotheses: []string{"&0 < |w - c|", "|w - c| < min(r, R)"},
									Conclusion: "measure_ae(X, S, m, λx:A. |«quot»(F, c, w, x)| ≤ g(x))",
								},
								Derive(func(e *Argument) {
									w := e.FixAs[Complex]("w")
									near := e.Assume()
									bound := e.Have(
										"outside N estimate the quotient by integrating along the segment",
										"∀x:A. x ∈ X ∧ x ∉ N ⇒ |«quot»(F, c, w, x)| ≤ g(x)",
										Derive(func(i *Argument) {
											x := i.FixAs[A]("x")
											good := i.Assume()
											inDifference := i.Have(
												"this point lies outside N in X",
												"x ∈ X ∖ N",
												BySets(good))
											derivative := i.Have(
												"at this x differentiate throughout U",
												"∀z:complex. z ∈ U ⇒ complex_derivative_at(λs:complex. F(s, x), z, D(z, x))",
												By(inDifference, pointDerivative.At(x)))
											smallerDisk := i.Have(
												"the pointwise derivative has the majorant on the smaller disk",
												"∀z:complex. |z - c| < min(r, R) ⇒ z ∈ U ∧ |D(z, x)| ≤ g(x)",
												Derive(func(j *Argument) {
													z := j.FixAs[Complex]("z")
													inDisk := j.Assume()
													j.Show(
														"the disk bound and nonnegative modulus of F give the estimate",
														ByArith(
															inDisk,
															inDifference,
															parts[2].At(z, x),
															within.At(z),
															complex_abs.AbsNonneg.At(F.Apply(z, x))))
												}))
											i.Show(
												"the segment estimate bounds the quotient",
												By(
													open,
													derivative,
													smallerDisk,
													near,
													At(segmentBound, U,
														i.TermAs[Fun[Complex, Complex]]("λs:complex. F(s, x)"),
														i.TermAs[Fun[Complex, Complex]]("λs:complex. D(s, x)"),
														c, w, radius, i.TermAs[Real]("g(x)"))))
										}))
									e.Show(
										"the segment bound holds almost everywhere",
										By(
											bound,
											measurableN,
											nullN,
											measure_space.AEOffNull.At(X, S, m, N,
												e.TermAs[Set[A]]("λx:A. |«quot»(F, c, w, x)| ≤ g(x)"))))
								}))
							integrableNearby := b.Have(
								"the nearby integrands are integrable",
								"∀w:complex. |w - c| < min(r, R) ⇒ complex_integrable(X, S, m, F(w))",
								Derive(func(e *Argument) {
									w := e.FixAs[Complex]("w")
									near := e.Assume()
									e.Show(
										"the smaller disk is in U where both slices are integrable",
										By(near, within.At(w), integrable.At(w)))
								}))
							b.Show(
								"local dominated convergence differentiates under the integral",
								By(
									measure,
									positive,
									integrableNearby,
									inU,
									measurable.At(c),
									parts[1],
									derivativeBoundAE,
									derivativeAE,
									quotientBound,
									At(localDerivative, X, S, m, F, b.TermAs[Fun[A, Complex]]("D(c)"), c, radius, g)))
						}))
					a.Do(SplitConj(
						Case(
							"the integrated derivative supplies a derivative at each point of U",
							Simp(Fwd(complex_derivative.HolomorphicOnDef)),
							Derive(func(b *Argument) {
								z := b.FixAs[Complex]("z")
								inU := b.Assume()
								b.Take(b.TermAs[Complex]("complex_measure_integral(X, S, m, D(z))"))
								b.Show(
									"the derivative is the integral of the pointwise derivative",
									By(inU, differentiates.At(z)))
							})),
						Case(
							"integrability of both slices and the derivative formula hold throughout U",
							By(integrable, differentiates)),
					))
				})
		}),
})}
