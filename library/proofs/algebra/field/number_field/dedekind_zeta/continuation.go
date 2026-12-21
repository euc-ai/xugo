package dedekind_zeta

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/ideal_norm"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_lattice"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/number_field_places"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/complex/cauchy_integral"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_abs"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_cpow"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_derivative"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_field"
	"github.com/euc-ai/xugo/library/proofs/complex/dirichlet_series"
	"github.com/euc-ai/xugo/library/proofs/complex/gamma_factors"
	"github.com/euc-ai/xugo/library/proofs/iterate/monoidal"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_sgn_abs"
	"github.com/euc-ai/xugo/library/proofs/real/real_trigonometry"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// EntireHalfPlaneAgreement identifies two entire functions that agree on the
// half-plane Re s > 1, by applying the identity theorem on discs about zero.
var EntireHalfPlaneAgreement = entireHalfPlaneAgreementThm{family.Add(registry.ProofEntry{
	Name: "EntireHalfPlaneAgreement",
	Key:  "prop_31fccbf71c675813",
	Build: family.Theorem(Statement{
		Binders: "∀f g:(complex → complex).",
		Hypotheses: []string{
			"holomorphic_on(𝕌, f)",
			"holomorphic_on(𝕌, g)",
			"∀s:complex. &1 < re(s) ⇒ f(s) = g(s)",
		},
		Conclusion: "f = g",
		Abbrev: Abbrev{
			{Name: "nearTwo", Text: "λδ:real. complex_of_real(&2 + δ / &2)"},
			{Name: "radius", Text: "λz:complex. |z| + &3"},
			{Name: "discAtZero", Text: "λz:complex. {s:complex | |s - &0| < «radius»(z)}"},
			{Name: "difference", Text: "λs:complex. f(s) - g(s)"},
		},
	}, func(a *Argument, f, g *Arrow[Complex, Complex], fEntire, gEntire, agreeOnHalfPlane Fact) {
		a.Do(Funext())
		z := a.FixAs[Complex]("z")
		difference := a.Have(
			"the difference is holomorphic on the disc",
			"holomorphic_on(«discAtZero»(z), «difference»)",
			Derive(func(b *Argument) {
				entire := b.Have(
					"the difference is entire",
					"holomorphic_on(𝕌, «difference»)",
					By(fEntire, gEntire, complex_derivative.HolomorphicOnSub))
				inUniverse := b.Have(
					"the disc lies in the complex plane",
					"«discAtZero»(z) ⊆ 𝕌",
					BySets())
				b.Show(
					"restrict the entire difference to the disc",
					By(entire, inUniverse, complex_derivative.HolomorphicOnSubset))
			}))
		zeros := a.Have(
			"zeros of the difference accumulate at two",
			"∀δ:real. &0 < δ ⇒ ∃w:complex. &0 < |w - &2| ∧ |w - &2| < δ ∧ «difference»(w) = &0",
			Derive(func(b *Argument) {
				b.FixAs[Real]("δ")
				positive := b.Assume()
				w := b.TermAs[Complex]("«nearTwo»(δ)")
				distance := b.Have(
					"the chosen real point is half the requested distance from two",
					"|«nearTwo»(δ) - &2| = δ / &2",
					Simp(Fwd(complex_abs.AbsOfRealSub)),
					ByArith(positive, real_sgn_abs.AbsFixedIffNonneg.At(b.TermAs[Real]("&2 + δ / &2 - &2"))))
				inHalfPlane := b.Have(
					"the point lies to the right of one",
					"&1 < re(«nearTwo»(δ))",
					Simp(Fwd(complex_field.PartsOfReal)),
					ByArith(positive))
				b.Take(w)
				b.Do(SplitConj(
					Case(
						"the point lies within the punctured neighbourhood",
						ByArith(distance, positive)),
					Case(
						"the difference vanishes at the point",
						ByArith(agreeOnHalfPlane.At(w), inHalfPlane)),
				))
			}))
		inside := a.Have(
			"the disc contains two and the point under consideration",
			"|complex_of_real(&2) - &0| < «radius»(z) ∧ |z - &0| < «radius»(z)",
			ByArith(
				complex_abs.AbsOfRealSub.At(a.TermAs[Real]("&2"), a.TermAs[Real]("&0")),
				real_sgn_abs.AbsFixedIffNonneg.At(a.TermAs[Real]("&2"))))
		vanishes := a.Have(
			"the identity theorem gives zero difference at the point",
			"«difference»(z) = &0",
			By(
				zeros,
				difference,
				inside,
				cauchy_integral.IdentityTheorem.At(
					a.TermAs[Fun[Complex, Complex]]("«difference»"),
					a.TermAs[Complex]("&0"),
					a.TermAs[Complex]("&2"),
					a.TermAs[Real]("«radius»(z)"),
					z)))
		a.Show(
			"the values agree at every point",
			ByArith(vanishes))
	}),
})}

// GammaModelReciprocals continues the reciprocal of a scaled Gamma factor
// and the reciprocal after multiplying that factor by s. The recurrence
// cancels the apparent singularity at zero.
var GammaModelReciprocals = gammaModelReciprocalsThm{family.Add(registry.ProofEntry{
	Name: "GammaModelReciprocals",
	Key:  "prop_4785fb74b458118a",
	Build: family.Theorem(Statement{
		Binders:    "∀a b c:real.",
		Hypotheses: []string{"&0 < a", "&0 < b", "c ≠ &0"},
		Conclusion: "∃p q:(complex → complex). " +
			"    holomorphic_on(𝕌, p) ∧ " +
			"    holomorphic_on(𝕌, q) ∧ " +
			"    (∀s:complex. " +
			"        &0 < re(s) ⇒ " +
			"        p(s) * «gammaModel»(a, b, c, s) = &1 ∧ q(s) * (s * «gammaModel»(a, b, c, s)) = &1)",
		Abbrev: Abbrev{
			{Name: "gammaModel", Text: "λa b c:real. λs:complex. " +
				"    &c * complex_cpow(&a, -(&b * s)) * euler_gamma(&b * s)"},
			{Name: "gammaPower", Text: "λa b:real. λs:complex. complex_cpow(&a, &b * s)"},
			{Name: "reciprocalGamma", Text: "λs:complex. complex_inv(euler_gamma(s))"},
			{Name: "scale", Text: "λs:complex. complex_of_real(b) * s"},
			{Name: "gammaAtScale", Text: "λs:complex. euler_gamma(«scale»(s))"},
			{Name: "paired", Text: "λv:complex. v * complex_inv(v)"},
			{Name: "reciprocalProduct", Text: "λs:complex. " +
				"    «gammaPower»(a, b, s) * «reciprocalGamma»(«scale»(s))"},
			{Name: "shiftedProduct", Text: "λs:complex. " +
				"    «gammaPower»(a, b, s) * «reciprocalGamma»(«scale»(s) + &1)"},
		},
	}, func(arg *Argument, a, b, c *Expr[Real], aPositive, bPositive, cNonzero Fact) {
		universe := arg.TermAs[Set[Complex]]("𝕌")
		scale := arg.TermAs[Fun[Complex, Complex]]("«scale»")
		shift := arg.TermAs[Fun[Complex, Complex]]("λs:complex. «scale»(s) + &1")
		reciprocal := arg.TermAs[Fun[Complex, Complex]]("«reciprocalGamma»")
		linear := arg.Have(
			"the scaled argument is entire",
			"holomorphic_on(𝕌, «scale»)",
			By(
				complex_derivative.HolomorphicOnConst,
				complex_derivative.HolomorphicOnId,
				complex_derivative.HolomorphicOnMul))
		affine := arg.Have(
			"the shifted argument is entire",
			"holomorphic_on(𝕌, λs:complex. «scale»(s) + &1)",
			By(linear, complex_derivative.HolomorphicOnConst, complex_derivative.HolomorphicOnAdd))
		power := arg.Have(
			"the exponential factor is entire",
			"holomorphic_on(𝕌, «gammaPower»(a, b))",
			By(
				linear,
				aPositive,
				complex_cpow.CpowHolomorphicExponent.At(a),
				complex_derivative.HolomorphicOnCompose.At(universe, universe,
					arg.TermAs[Fun[Complex, Complex]]("λw:complex. complex_cpow(&a, w)"), scale),
				set_basic.InUniv,
				functions.ComposeApply))
		gamma := arg.Have(
			"the reciprocal Gamma at the scaled argument is entire",
			"holomorphic_on(𝕌, λs:complex. «reciprocalGamma»(«scale»(s)))",
			By(
				linear,
				gamma_factors.ReciprocalGammaContinuation,
				complex_derivative.HolomorphicOnCompose.At(universe, universe, reciprocal, scale),
				set_basic.InUniv,
				functions.ComposeApply))
		shiftedGamma := arg.Have(
			"the reciprocal Gamma at the shifted argument is entire",
			"holomorphic_on(𝕌, λs:complex. «reciprocalGamma»(«scale»(s) + &1))",
			By(
				affine,
				gamma_factors.ReciprocalGammaContinuation,
				complex_derivative.HolomorphicOnCompose.At(universe, universe, reciprocal, shift),
				set_basic.InUniv,
				functions.ComposeApply))
		regular := arg.Have(
			"multiply the reciprocal Gamma by the exponential factor",
			"holomorphic_on(𝕌, «reciprocalProduct»)",
			By(gamma, power, complex_derivative.HolomorphicOnMul))
		regularShift := arg.Have(
			"multiply the shifted reciprocal Gamma by the exponential factor",
			"holomorphic_on(𝕌, «shiftedProduct»)",
			By(shiftedGamma, power, complex_derivative.HolomorphicOnMul))
		arg.Take(arg.TermAs[Fun[Complex, Complex]]("λs:complex. «reciprocalProduct»(s) * complex_inv(&c)"))
		arg.Take(
			arg.TermAs[Fun[Complex, Complex]]("λs:complex. «shiftedProduct»(s) * (complex_of_real(b) / &c)"))
		arg.Do(SplitConjAll(
			Case(
				"the scaled ordinary reciprocal is entire",
				By(regular, complex_derivative.HolomorphicOnConst, complex_derivative.HolomorphicOnMul)),
			Case(
				"the scaled reciprocal after cancelling the pole is entire",
				By(regularShift, complex_derivative.HolomorphicOnConst, complex_derivative.HolomorphicOnMul)),
			Case(
				"the witnesses invert the factors on the positive half-plane",
				Derive(func(d *Argument) {
					s := d.FixAs[Complex]("s")
					right := d.Assume()
					bs := d.TermAs[Complex]("«scale»(s)")
					realPart := d.Have(
						"scaling multiplies the real part by the real scalar",
						"re(«scale»(s)) = b * re(s)",
						ByArith(
							complex_field.PartsMul.At(d.TermAs[Complex]("complex_of_real(b)"), s),
							complex_field.PartsOfReal.At(b)))
					scaledRight := d.Have(
						"the scaled argument also has positive real part",
						"&0 < re(«scale»(s))",
						ByArith(realPart, right, bPositive, real_order_ring.MulPos.At(b, d.TermAs[Real]("re(s)"))))
					avoidsZeros := d.Have(
						"the scaled argument avoids the nonpositive integers",
						"∀n:num. «scale»(s) ≠ -complex_of_real(&n)",
						Derive(func(e *Argument) {
							n := e.FixAs[Nat]("n")
							negativeReal := e.Have(
								"every nonpositive integer has nonpositive real part",
								"re(-complex_of_real(&n)) ≤ &0",
								ByArith(
									complex_field.PartsNeg.At(e.TermAs[Complex]("complex_of_real(&n)")),
									complex_field.PartsOfReal.At(e.TermAs[Real]("&n")),
									real_order_ring.NumNonneg.At(n)))
							equal := e.SupposeNot()
							sameReal := e.Have(
								"equal complex numbers have the same real part",
								"re(«scale»(s)) = re(-complex_of_real(&n))",
								By(Normalized, equal))
							e.Show(
								"the real-part bounds are incompatible",
								ByArith(negativeReal, scaledRight, sameReal))
						}))
					gammaNonzero := d.Have(
						"Gamma is nonzero at the scaled argument",
						"«gammaAtScale»(s) ≠ &0",
						By(avoidsZeros, gamma_factors.EulerGammaZeros.At(bs)))
					recurrence := d.Have(
						"the recurrence introduces the scaled argument as a factor",
						"euler_gamma(«scale»(s) + &1) = «scale»(s) * «gammaAtScale»(s)",
						By(gammaNonzero, gamma_factors.EulerGammaRecurrence.At(bs)))
					powerNonzero := d.Have(
						"the exponential factor is nonzero",
						"«gammaPower»(a, b, s) ≠ &0",
						By(aPositive, complex_cpow.CpowNonzero.At(a, bs)))
					scalarsNonzero := d.Have(
						"the scalar factors and the argument are nonzero",
						"complex_of_real(b) ≠ &0 ∧ complex_of_real(c) ≠ &0 ∧ s ≠ &0",
						ByArith(
							right,
							bPositive,
							cNonzero,
							complex_field.OfRealInjective.At(b, d.TermAs[Real]("&0")),
							complex_field.OfRealInjective.At(c, d.TermAs[Real]("&0")),
							complex_field.PartsOfReal.At(d.TermAs[Real]("&0"))))
					negPower := d.Have(
						"negating the exponent gives the inverse",
						"complex_cpow(&a, -(«scale»(s))) = complex_inv(«gammaPower»(a, b, s))",
						By(aPositive, complex_cpow.CpowNeg.At(a, bs)))
					d.Do(negPower.Rw(), recurrence.Rw(),
						Simp(Fwd(field.InvMul.Read(complex_field.Field)), Fwd(complex_field.ComplexDivDef)),
						SplitConj(
							Case(
								"the ordinary Gamma factor cancels with its reciprocal",
								ByArith(gammaNonzero, powerNonzero, scalarsNonzero)),
							Case(
								"the recurrence cancels the additional argument factor",
								Derive(func(e *Argument) {
									pairs := e.TermAs[Complex]("«paired»(«gammaPower»(a, b, s)) * " +
										"«paired»(«gammaAtScale»(s)) * " +
										"«paired»(complex_of_real(b)) * " +
										"«paired»(complex_of_real(c)) * " +
										"«paired»(s)")
									e.Do(Expect(Trans(pairs),
										Case(
											"pair each nonzero factor with its reciprocal",
											Simp(Fwd(field.MulRightInverse.Read(complex_field.Field))),
											ByArith()),
										Case(
											"regroup the inverse and the original factor",
											ByArith())))
								})),
						))
				})),
		))
	}),
})}

// EntireProductReciprocals multiplies entire reciprocals for a finite
// collection of factors to obtain an entire reciprocal of the product.
var EntireProductReciprocals = entireProductReciprocalsThm{family.Add(registry.ProofEntry{
	Name: "EntireProductReciprocals",
	Key:  "prop_67e6defeb40b1c20",
	Build: family.Theorem(Statement{
		Binders: "∀a:(A → complex → complex). ∀T:set(A).",
		Hypotheses: []string{
			"finite(T)",
			"∀u:A. u ∈ T ⇒ «hasEntireReciprocal»(a(u))",
		},
		Conclusion: "«hasEntireReciprocal»(λs:complex. Π_{u∈T} a(u, s))",
		Abbrev: Abbrev{
			{Name: "hasEntireReciprocal", Text: "λf:(complex → complex). ∃g:(complex → complex). " +
				"    holomorphic_on(𝕌, g) ∧ (∀s:complex. &0 < re(s) ⇒ g(s) * f(s) = &1)"},
			{Name: "productAt", Text: "λV:set(A). λs:complex. Π_{u∈V} a(u, s)"},
		},
	}, func(arg *Argument, a *Arrow2[A, Complex, Complex], T *Expr[Set[A]], assumptions Fact) {
		multiplication := comm_monoid.Monoidal.Read(complex_field.MulMonoid)
		one := comm_monoid.Neutral.Read(complex_field.MulMonoid)
		clauses := monoidal.Clauses.Inst(
			TypeBinder.BindB[Complex](), TypeBinder.BindA[A](), TypeBinder.BindC[A]())
		arg.Do(ByInduction(
			At(finite_set.FiniteInductFreshOn.Inst[A](),
				arg.TermAs[Set[Set[A]]]("λV:set(A). «hasEntireReciprocal»(«productAt»(V))"),
				arg.TermAs[Set[A]]("λu:A. «hasEntireReciprocal»(a(u))")),
			assumptions,
			Case(
				"one is an entire reciprocal of the empty product",
				Derive(func(b *Argument) {
					b.Take(b.TermAs[Fun[Complex, Complex]]("λs:complex. complex_of_real(&1)"))
					b.Do(SplitConj(
						Case(
							"the constant one is entire",
							By(complex_derivative.HolomorphicOnConst)),
						Case(
							"the empty product equals one",
							Derive(func(c *Argument) {
								c.FixAs[Complex]("s")
								c.Assume()
								c.Show(
									"use the unit for the empty product",
									Simp(Fwd(complex_field.ComplexProductDef), Fwd(clauses), Fwd(multiplication), Fwd(one)),
									ByArith())
							})),
					))
				})),
			Case(
				"multiply the reciprocals for the existing product and the new factor",
				Derive(func(b *Argument) {
					b.FixAs[A]("x")
					b.FixAs[Set[A]]("t")
					step := b.Assume()
					premises := b.Conjuncts(
						step,
						"the old product has an entire reciprocal",
						"the inserted element is fresh",
						"the old set is finite",
						"the inserted factor has an entire reciprocal",
						"the old factors have entire reciprocals")
					_, atX := b.UnpackAs[Fun[Complex, Complex]](premises[3], "p")
					_, overT := b.UnpackAs[Fun[Complex, Complex]](premises[0], "q")
					p := b.Conjuncts(
						atX,
						"the inserted factor's reciprocal is entire",
						"it inverts the inserted factor")
					q := b.Conjuncts(
						overT,
						"the old product's reciprocal is entire",
						"it inverts the old product")
					b.Take(b.TermAs[Fun[Complex, Complex]]("λs:complex. p(s) * q(s)"))
					b.Do(SplitConj(
						Case(
							"the product of the two reciprocals is entire",
							By(p[0], q[0], complex_derivative.HolomorphicOnMul)),
						Case(
							"the product inverts all the factors on the positive half-plane",
							Derive(func(c *Argument) {
								s := c.FixAs[Complex]("s")
								right := c.Assume()
								insert := c.Have(
									"factor the product at the inserted element",
									"«productAt»(insert(x, t), s) = a(x, s) * «productAt»(t, s)",
									Simp(Fwd(complex_field.ComplexProductDef), Fwd(clauses), Fwd(multiplication)),
									Refl())
								c.Do(insert.Rw(),
									Expect(Trans(c.TermAs[Complex]("(p(s) * a(x, s)) * (q(s) * «productAt»(t, s))")),
										Case(
											"regroup into a factor and reciprocal for each product",
											ByArith()),
										Case(
											"the two reciprocal products are one",
											ByArith(right, p[1].At(s), q[1].At(s)))))
							})),
					))
				})),
		))
	}),
})}

// ArchimedeanReciprocals specializes the scaled Gamma reciprocals to the
// real and complex factors in the Dedekind completion.
var ArchimedeanReciprocals = archimedeanReciprocalsThm{family.Add(registry.ProofEntry{
	Name: "ArchimedeanReciprocals",
	Key:  "prop_4276a04b02ed6096",
	Build: family.Theorem(Statement{
		Binders: "∀m:num.",
		Conclusion: "∃p q:(complex → complex). " +
			"    holomorphic_on(𝕌, p) ∧ " +
			"    holomorphic_on(𝕌, q) ∧ " +
			"    (∀s:complex. " +
			"        &0 < re(s) ⇒ p(s) * «archFactor»(m, s) = &1 ∧ q(s) * (s * «archFactor»(m, s)) = &1)",
		Abbrev: Abbrev{
			{Name: "archFactor", Text: "λm:num. λs:complex. " +
				"    COND(m = 1, gamma_real_place(s), gamma_complex_place(s))"},
			{Name: "gammaModel", Text: "λa b c:real. λs:complex. " +
				"    &c * complex_cpow(&a, -(&b * s)) * euler_gamma(&b * s)"},
		},
	}, func(a *Argument, m *Expr[Nat]) {
		a.Cases(a.TermAs[Bool]("m = 1"))
		a.When(
			"the conditional selects the real factor",
			func(b *Argument, _ Fact) {
				model := b.Have(
					"the real factor uses half the Gamma argument",
					"«archFactor»(m) = «gammaModel»(π, &1 / &2, &1)",
					Derive(func(c *Argument) {
						c.Do(Funext())
						c.FixAs[Complex]("s")
						scaled := c.Have(
							"express division by two as scaling",
							"s / complex_of_real(&2) = complex_of_real(&1 / &2) * s ∧ "+
								"-s / complex_of_real(&2) = -(complex_of_real(&1 / &2) * s)",
							Simp(Fwd(complex_field.OfRealDiv), Fwd(complex_field.ComplexDivDef)),
							ByArith())
						c.Show(
							"substitute the scaled argument in the two factors",
							Simp(Fwd(gamma_factors.GammaRealPlaceDef)),
							ByArith(scaled))
					}))
				positive := b.Have(
					"the real factor's first two parameters are positive and its scale is nonzero",
					"&0 < π ∧ &0 < &1 / &2 ∧ &1 ≠ &0",
					ByArith(real_trigonometry.PiBounds))
				b.Show(
					"apply the reciprocal formulas for the real factor",
					model.Rw(),
					By(
						positive,
						At(GammaModelReciprocals,
							b.TermAs[Real]("π"), b.TermAs[Real]("&1 / &2"), b.TermAs[Real]("&1"))))
			})
		a.Otherwise(
			"the conditional selects the default complex factor",
			func(b *Argument, _ Fact) {
				model := b.Have(
					"the complex factor uses the full Gamma argument",
					"«archFactor»(m) = «gammaModel»(&2 * π, &1, &2)",
					Derive(func(c *Argument) {
						c.Do(Funext())
						c.FixAs[Complex]("s")
						unit := c.Have(
							"the unit scaling leaves the argument unchanged",
							"complex_of_real(&1) * s = s",
							ByArith())
						c.Show(
							"substitute the unchanged argument in the two factors",
							Simp(Fwd(gamma_factors.GammaComplexPlaceDef)),
							ByArith(unit))
					}))
				positive := b.Have(
					"the complex factor's first two parameters are positive and its scale is nonzero",
					"&0 < &2 * π ∧ &0 < &1 ∧ &2 ≠ &0",
					ByArith(real_trigonometry.PiBounds))
				b.Show(
					"apply the reciprocal formulas for the complex factor",
					model.Rw(),
					By(
						positive,
						At(GammaModelReciprocals,
							b.TermAs[Real]("&2 * π"), b.TermAs[Real]("&1"), b.TermAs[Real]("&2"))))
			})
	}),
})}

// CompletionFactorReciprocal removes the completion factors with an entire
// multiplier. One archimedean factor supplies the reciprocal of the extra s.
var CompletionFactorReciprocal = completionFactorReciprocalThm{family.Add(registry.ProofEntry{
	Name: "CompletionFactorReciprocal",
	Key:  "prop_e85064c0c0b1ab5e",
	Build: family.Theorem(Statement{
		Binders:    "∀K:field_ops(complex).",
		Hypotheses: []string{"nf_host(K)"},
		Conclusion: "«hasEntireReciprocal»(λs:complex. s * nf_completion_factor(K, s))",
		Abbrev: Abbrev{
			{Name: "hasEntireReciprocal", Text: "λf:(complex → complex). ∃g:(complex → complex). " +
				"    holomorphic_on(𝕌, g) ∧ (∀s:complex. &0 < re(s) ⇒ g(s) * f(s) = &1)"},
			{Name: "archFactor", Text: "λm:num. λs:complex. " +
				"    COND(m = 1, gamma_real_place(s), gamma_complex_place(s))"},
			{Name: "discFactor", Text: "λs:complex. complex_cpow(complex_of_real(nf_discriminant(K)), s / &2)"},
			{Name: "discReciprocal", Text: "λs:complex. " +
				"    complex_cpow(complex_of_real(nf_discriminant(K)), -(s / &2))"},
			{Name: "otherPlaces", Text: "λu:(complex → complex). delete(nf_arch(K), u)"},
			{Name: "otherProduct", Text: "λu:(complex → complex). λs:complex. " +
				"    Π_{v∈«otherPlaces»(u)} «archFactor»(nf_mult(v), s)"},
		},
	}, func(a *Argument, K *Expr[FieldOps[Complex]], host Fact) {
		b, basis := a.UnpackAs[Fun[Nat, Complex]](
			GroupPremises(host, number_field_places.HostIntegralBasis.At(K)), "b")
		disc := a.TermAs[Real]("nf_discriminant(K)")
		dPositive := a.Have(
			"the discriminant is positive",
			"&0 < nf_discriminant(K)",
			By(host, basis, number_field_lattice.TraceDeterminant.At(K, b)))
		discEntire := a.Have(
			"the inverse discriminant power is entire",
			"holomorphic_on(𝕌, «discReciprocal»)",
			Derive(func(c *Argument) {
				universe := c.TermAs[Set[Complex]]("𝕌")
				half := c.Have(
					"the half-argument map is entire",
					"holomorphic_on(𝕌, λs:complex. s / &2)",
					Simp(Fwd(complex_field.ComplexDivDef)),
					By(
						complex_derivative.HolomorphicOnId,
						complex_derivative.HolomorphicOnConst,
						complex_derivative.HolomorphicOnMul))
				negative := c.Have(
					"negation preserves holomorphy",
					"holomorphic_on(𝕌, λs:complex. -(s / &2))",
					By(half, complex_derivative.HolomorphicOnNeg))
				c.Show(
					"compose the entire power with the negative half-argument",
					By(
						negative,
						dPositive,
						complex_cpow.CpowHolomorphicExponent.At(disc),
						complex_derivative.HolomorphicOnCompose.At(universe, universe,
							c.TermAs[Fun[Complex, Complex]](
								"λw:complex. complex_cpow(complex_of_real(nf_discriminant(K)), w)"),
							c.TermAs[Fun[Complex, Complex]]("λs:complex. -(s / &2)")),
						set_basic.InUniv,
						functions.ComposeApply))
			}))
		discInverts := a.Have(
			"opposite discriminant powers multiply to one",
			"∀s:complex. «discReciprocal»(s) * «discFactor»(s) = &1",
			Derive(func(c *Argument) {
				c.FixAs[Complex]("s")
				w := c.TermAs[Complex]("s / &2")
				reciprocal := c.Have(
					"negating the exponent gives the inverse discriminant power",
					"«discReciprocal»(s) = complex_inv(«discFactor»(s))",
					By(dPositive, complex_cpow.CpowNeg.At(disc, w)))
				nonzero := c.Have(
					"the discriminant power is nonzero",
					"«discFactor»(s) ≠ &0",
					By(dPositive, complex_cpow.CpowNonzero.At(disc, w)))
				c.Show(
					"cancel the nonzero power",
					reciprocal.Rw(),
					ByArith(nonzero))
			}))
		places := a.Have(
			"there are finitely many archimedean places and at least one",
			"finite(nf_arch(K)) ∧ nf_arch(K) ≠ ∅",
			By(host, number_field_lattice.ArchPlacesFiniteNonempty.At(K)))
		u, chosen := a.ObtainAs[Fun[Complex, Complex]](
			"choose the place whose reciprocal cancels s",
			"∃u:(complex → complex). u ∈ nf_arch(K)",
			BySets(places),
			Named("u"))
		_, atPlace := a.ObtainAs[Fun[Complex, Complex]](
			"choose the reciprocal that absorbs the factor s",
			"«hasEntireReciprocal»(λs:complex. s * «archFactor»(nf_mult(u), s))",
			By(ArchimedeanReciprocals.At(a.TermAs[Nat]("nf_mult(u)"))),
			Named("q"))
		finiteOther := a.Have(
			"the remaining places are finite",
			"finite(«otherPlaces»(u))",
			By(places, finite_set.FiniteDelete.At(a.TermAs[Set[Fun[Complex, Complex]]]("nf_arch(K)"), u)))
		otherFactors := a.Have(
			"each remaining place has an entire reciprocal",
			"∀v:(complex → complex). v ∈ «otherPlaces»(u) ⇒ «hasEntireReciprocal»(«archFactor»(nf_mult(v)))",
			Derive(func(c *Argument) {
				c.FixAs[Fun[Complex, Complex]]("v")
				c.Assume()
				c.Show(
					"use the ordinary reciprocal at this place",
					By(ArchimedeanReciprocals.At(c.TermAs[Nat]("nf_mult(v)"))))
			}))
		_, overOthers := a.ObtainAs[Fun[Complex, Complex]](
			"choose the reciprocal of the remaining product",
			"«hasEntireReciprocal»(«otherProduct»(u))",
			By(
				finiteOther,
				otherFactors,
				EntireProductReciprocals.At(
					a.TermAs[Fun2[Fun[Complex, Complex], Complex, Complex]](
						"λv:(complex → complex). «archFactor»(nf_mult(v))"),
					a.TermAs[Set[Fun[Complex, Complex]]]("«otherPlaces»(u)"))),
			Named("p"))
		q := a.Conjuncts(
			atPlace,
			"the distinguished reciprocal is entire",
			"it also inverts the factor s")
		p := a.Conjuncts(
			overOthers,
			"the remaining reciprocal is entire",
			"it inverts the remaining product")
		partial := a.Have(
			"multiply the inverse discriminant power and the distinguished reciprocal",
			"holomorphic_on(𝕌, λs:complex. «discReciprocal»(s) * q(s))",
			By(discEntire, q[0], complex_derivative.HolomorphicOnMul))
		a.Take(a.TermAs[Fun[Complex, Complex]]("λs:complex. «discReciprocal»(s) * q(s) * p(s)"))
		a.Do(SplitConj(
			Case(
				"the three entire factors give an entire multiplier",
				By(partial, p[0], complex_derivative.HolomorphicOnMul)),
			Case(
				"the multiplier inverts the completed factor on the positive half-plane",
				Derive(func(c *Argument) {
					s := c.FixAs[Complex]("s")
					right := c.Assume()
					split := c.Have(
						"split the archimedean product at the chosen place",
						"(Π_{v∈nf_arch(K)} «archFactor»(nf_mult(v), s)) = "+
							"«archFactor»(nf_mult(u), s) * «otherProduct»(u, s)",
						Simp(Fwd(complex_field.ComplexProductDef)),
						By(
							places,
							chosen,
							comm_monoid.Monoidal.Read(complex_field.MulMonoid),
							monoidal.Delete.At(
								c.TermAs[Op[Complex]]("complex_mul"),
								c.TermAs[Set[Fun[Complex, Complex]]]("nf_arch(K)"),
								c.TermAs[Fun[Fun[Complex, Complex], Complex]](
									"λv:(complex → complex). «archFactor»(nf_mult(v), s)"),
								u)))
					c.Do(Simp(Fwd(NfCompletionFactorDef)), split.Rw(),
						Expect(Trans(c.TermAs[Complex]("(«discReciprocal»(s) * «discFactor»(s)) * "+
							"(q(s) * (s * «archFactor»(nf_mult(u), s))) * "+
							"(p(s) * «otherProduct»(u, s))")),
							Case(
								"pair each reciprocal with the factor it inverts",
								ByArith()),
							Case(
								"each pair has product one",
								ByArith(right, discInverts.At(s), q[1].At(s), p[1].At(s)))))
				})),
		))
	}),
})}

// HostZetaRegularization removes the archimedean factors from the entire
// solution of the completed functional equation. The resulting function is
// nonzero at one and inherits zero reflection on the positive half-plane.
var HostZetaRegularization = hostZetaRegularizationThm{family.Add(registry.ProofEntry{
	Name: "HostZetaRegularization",
	Key:  "prop_4478dbc7b9deb095",
	Build: family.Theorem(Statement{
		Binders:    "∀K:field_ops(complex).",
		Hypotheses: []string{"nf_host(K)"},
		Conclusion: "∃h:(complex → complex). " +
			"    nf_continuation(K, h) ∧ h(&1) ≠ &0 ∧ (∀s:complex. &0 < re(s) ∧ h(s) = &0 ⇒ h(&1 - s) = &0)",
		Abbrev: Abbrev{
			{Name: "completed", Text: "λs:complex. s * nf_completion_factor(K, s)"},
			{Name: "regular", Text: "λs:complex. r(s) * f(s)"},
			{Name: "regularSeries", Text: "λs:complex. (s - &1) * nf_dirichlet(K, s)"},
		},
	}, func(a *Argument, K *Expr[FieldOps[Complex]], host Fact) {
		_, reciprocal := a.UnpackAs[Fun[Complex, Complex]](
			GroupPremises(host, At(CompletionFactorReciprocal, K)), "r")
		_, equation := a.UnpackAs[Fun[Complex, Complex]](
			GroupPremises(host, ZetaFunctionalEquation.At(K)), "f")
		r := a.Conjuncts(
			reciprocal,
			"the reciprocal is entire",
			"the multiplier inverts the completed factor")
		f := a.Conjuncts(
			equation,
			"the completed function is entire",
			"it is nonzero at one",
			"it is nonzero at zero",
			"its functional equation and right half-plane values")
		a.Take(a.TermAs[Fun[Complex, Complex]]("«regular»"))
		a.Do(SplitConjAll(
			Case(
				"the product continues the regularized series",
				Unfold(NfContinuationDef),
				SplitConj(
					Case(
						"both factors of the regularization are entire",
						By(r[0], f[0], complex_derivative.HolomorphicOnMul)),
					Case(
						"the product agrees with the series to the right of one",
						Derive(func(b *Argument) {
							s := b.FixAs[Complex]("s")
							right := b.Assume()
							value := b.Have(
								"read the completed function in its region of convergence",
								"f(s) = s * (s - &1) * nf_completion_factor(K, s) * nf_dirichlet(K, s)",
								By(right, f[3].At(s)))
							positive := b.Have(
								"the reciprocal applies on the positive half-plane",
								"&0 < re(s)",
								ByArith(right))
							b.Do(value.Rw(), Expect(Trans(b.TermAs[Complex]("(r(s) * «completed»(s)) * «regularSeries»(s)")),
								Case(
									"pair the reciprocal with the completed factor",
									ByArith()),
								Case(
									"cancel that pair",
									Derive(func(c *Argument) {
										unit := c.Have(
											"the reciprocal times the completed factor is one",
											"r(s) * «completed»(s) = &1",
											By(positive, r[1].At(s)))
										c.Show(
											"cancel the unit in the product",
											unit.Rw(),
											ByArith())
									}))))
						})),
				)),
			Case(
				"the regularization is nonzero at one",
				Derive(func(b *Argument) {
					one := b.TermAs[Complex]("&1")
					positive := b.Have(
						"one lies in the positive half-plane",
						"&0 < re(complex_of_real(&1))",
						ByArith(complex_field.PartsOfReal.At(b.TermAs[Real]("&1"))))
					unit := b.Have(
						"the reciprocal inverts the completed factor at one",
						"r(complex_of_real(&1)) * «completed»(complex_of_real(&1)) = &1",
						By(positive, r[1].At(one)))
					nonzero := b.Have(
						"the reciprocal is nonzero at one",
						"r(complex_of_real(&1)) ≠ &0",
						ByArith(unit))
					b.Show(
						"the product of the two nonzero values is nonzero",
						ByArith(nonzero, f[1]))
				})),
			Case(
				"zeros on the positive half-plane reflect through the functional equation",
				Derive(func(b *Argument) {
					s := b.FixAs[Complex]("s")
					zero := b.Assume()
					unit := b.Have(
						"the reciprocal inverts the completed factor at the zero",
						"r(s) * «completed»(s) = &1",
						By(zero, r[1].At(s)))
					nonzero := b.Have(
						"the reciprocal is nonzero at the original point",
						"r(s) ≠ &0",
						ByArith(unit))
					zeroOfCompleted := b.Have(
						"the completed function vanishes at the original point",
						"f(s) = &0",
						ByArith(nonzero, zero))
					b.Show(
						"the functional equation gives zero at the reflected point",
						ByArith(zeroOfCompleted, f[3].At(s)))
				})),
		))
	}),
})}

// IdealNormFibres identifies each fixed-norm fibre with the finite set of
// ideals of that norm. Every nonzero integral ideal has positive norm.
var IdealNormFibres = idealNormFibresThm{family.Add(registry.ProofEntry{
	Name: "IdealNormFibres",
	Key:  "prop_c4d73b722efaaf6",
	Build: family.Theorem(Statement{
		Binders:    "∀F:field_ops(A).",
		Hypotheses: []string{"number_field(F)"},
		Conclusion: "(∀I:set(A). I ∈ «nonzeroIdeals»(F) ⇒ 0 < «idealNorm»(F, I)) ∧ " +
			"(∀n:num. «normFibre»(F, n) = nf_ideals(F, n) ∧ finite(«normFibre»(F, n)))",
		Abbrev: Abbrev{
			{Name: "nonzeroIdeals", Text: "λF:field_ops(A). " +
				"    {I:set(A) | ring_ideal(nf_integers(F), I) ∧ I ≠ {F.zero}}"},
			{Name: "idealNorm", Text: "λF:field_ops(A). λI:set(A). number_ideal_norm(field_ring(F), I)"},
			{Name: "normFibre", Text: "λF:field_ops(A). λn:num. " +
				"    {I:set(A) | I ∈ «nonzeroIdeals»(F) ∧ «idealNorm»(F, I) = n}"},
			{Name: "integers", Text: "restrict_ring(field_ring(F), ring_of_integers(field_ring(F)))"},
		},
	}, func(a *Argument, F *Expr[FieldOps[A]], field Fact) {
		a.Do(SplitConj(
			Case(
				"nonzero integral ideals have positive norm",
				Derive(func(b *Argument) {
					I := b.FixAs[Set[A]]("I")
					member := b.Assume()
					ideal := b.Have(
						"read membership as the nonzero ideal condition",
						"ring_ideal(«integers», I) ∧ I ≠ {F.zero}",
						BySets(member, number_field_places.NfIntegersDef.Inst[A]().At(F)))
					b.Show(
						"apply positivity of the ideal index",
						By(
							field,
							ideal,
							number_field.NumberFieldDef.Inst[A]().At(F),
							ideal_norm.IdealNormPositive.Inst[A]().At(F, I)))
				})),
			Case(
				"the norm fibre is the finite set of ideals of norm n",
				Derive(func(b *Argument) {
					n := b.FixAs[Nat]("n")
					fibre := b.Have(
						"the fibre is the set of ideals of norm n",
						"«normFibre»(F, n) = nf_ideals(F, n)",
						BySets(number_field_places.NfIdealsDef.At(F, n)))
					b.Show(
						"a number field has finitely many ideals of each norm",
						By(fibre, field, number_field_places.FixedNormIdealsFinite.At(F, n)))
				})),
		))
	}),
})}

// DedekindContinuation — the Dedekind series of a number field, times s − 1, continues to a
// unique entire function, nonzero at one; the zeta function it defines is the Dirichlet sum of
// the ideal counts and the sum over ideals to the right of one, reflects its zeros in the open
// strip and is the same on every complex host. A complex host's regularization continues the
// field's own series, since an isomorphism onto the host transports both the ideal counts and
// their Dirichlet convergence, and the identity theorem makes every continuation the chosen one.
var DedekindContinuation = dedekindContinuationThm{family.Add(registry.ProofEntry{
	Name: "DedekindContinuation",
	Key:  "prop_4006f7cf46a09222",
	Reading: "dedekind_regular(F) is chosen among the entire functions that equal s − 1 times the " +
		"Dirichlet series of ideal counts where Re s > 1, and dedekind_zeta(F) is its quotient by s − " +
		"1, given the value 0 at s = 1. The statement makes that choice unique and nonzero at one; it " +
		"gives the zeta function as the Dirichlet sum of the ideal counts and as the unordered sum of " +
		"N(I)^(−s) over the nonzero integral ideals where Re s > 1, reflects its zeros in 0 < Re s < " +
		"1, and identifies it with the zeta function of every isomorphic complex host.",
	Build: family.Sections(Statement{
		Binders: "∀F:field_ops(A).",
		Hypotheses: []string{
			"number_field(F)",
		},
		Conclusion: "nf_continuation(F, dedekind_regular(F)) ∧ " +
			"dedekind_regular(F, &1) ≠ &0 ∧ " +
			"(∀h:(complex → complex). nf_continuation(F, h) ⇒ h = dedekind_regular(F)) ∧ " +
			"(∀s:complex. " +
			"    &1 < re(s) ⇒ " +
			"    dirichlet_sums(λn:num. complex_of_real(&card(nf_ideals(F, n))), s, dedekind_zeta(F, s)) ∧ " +
			"    unordered_complex_sums({I:set(A) | ring_ideal(nf_integers(F), I) ∧ I ≠ {F.zero}}, " +
			"        λI:set(A). complex_cpow(complex_of_real(&number_ideal_norm(field_ring(F), I)), -s), " +
			"        dedekind_zeta(F, s))) ∧ " +
			"(∀s:complex. " +
			"    &0 < re(s) ∧ re(s) < &1 ∧ dedekind_zeta(F, s) = &0 ⇒ dedekind_zeta(F, &1 - s) = &0) ∧ " +
			"(∀K:field_ops(complex). ∀u:(A → complex). " +
			"    nf_host(K) ∧ ring_isomorphism(field_ring(F), field_ring(K), u) ⇒ " +
			"    dedekind_zeta(F) = dedekind_zeta(K))",

		Abbrev: Abbrev{
			{Name: "coeffSource", Text: "λn:num. complex_of_real(&card(nf_ideals(F, n)))"},
			{Name: "coeffHost", Text: "λL:field_ops(complex). λn:num. complex_of_real(&card(nf_ideals(L, n)))"},
			{Name: "nonzeroIdeals", Text: "{I:set(A) | ring_ideal(nf_integers(F), I) ∧ I ≠ {F.zero}}"},
			{Name: "idealNorm", Text: "λI:set(A). number_ideal_norm(field_ring(F), I)"},
			{Name: "normFibre", Text: "λn:num. {I:set(A) | I ∈ «nonzeroIdeals» ∧ «idealNorm»(I) = n}"},
			{Name: "fibreCoeff", Text: "λn:num. complex_of_real(&card(«normFibre»(n)))"},
		},
	},
		func(ctx *Script, headline string) *GoalStackNode {
			unique := ctx.Lemma(Statement{
				Binders:    "∀F:field_ops(A). ∀h:(complex → complex).",
				Hypotheses: []string{"nf_continuation(F, h)"},
				Conclusion: "h = dedekind_regular(F)",
			}, func(a *Argument, F *Expr[FieldOps[A]], h *Arrow[Complex, Complex], continues Fact) {
				chosen := a.Have(
					"a continuation exists, so the chosen function is one",
					"nf_continuation(F, dedekind_regular(F))",
					Simp(Fwd(DedekindRegularDef)),
					By(HilbertDenoted, continues))
				ofH := a.Conjuncts(
					a.Unfolded(continues, NfContinuationDef),
					"h is entire",
					"to the right of one h is s − 1 times the series")
				ofChosen := a.Conjuncts(
					a.Unfolded(chosen, NfContinuationDef),
					"the chosen function is entire",
					"to the right of one it is s − 1 times the series")
				agree := a.Have(
					"the two functions agree to the right of one",
					"∀s:complex. &1 < re(s) ⇒ h(s) = dedekind_regular(F, s)",
					Derive(func(b *Argument) {
						s := b.FixAs[Complex]("s")
						right := b.Assume()
						b.Show(
							"both are s − 1 times the series there",
							By(right, ofH[1].At(s), ofChosen[1].At(s)))
					}))
				a.Show(
					"the identity theorem identifies the two entire functions",
					By(
						ofH[0],
						ofChosen[0],
						agree,
						At(EntireHalfPlaneAgreement, h, a.TermAs[Fun[Complex, Complex]]("dedekind_regular(F)"))))
			})
			return ctx.Theorem(headline, func(a *Argument, F *Expr[FieldOps[A]], numberField Fact) {
				K, u, complexModel := a.Obtain2As[FieldOps[Complex], Fun[A, Complex]](
					"choose an isomorphic number field inside the complex numbers",
					"∃K:field_ops(complex). ∃u:(A → complex). "+
						"    nf_host(K) ∧ ring_isomorphism(field_ring(F), field_ring(K), u)",
					By(numberField, number_field_places.FieldHost.At(F)),
					Named("K", "u"))
				model := a.Conjuncts(
					complexModel,
					"the complex host",
					"the isomorphism to the host")
				transportedSeries := a.Have(
					"an isomorphism transports the coefficients and Dirichlet series",
					Statement{
						Binders:    "∀L:field_ops(complex). ∀v:(A → complex).",
						Hypotheses: []string{"nf_host(L)", "ring_isomorphism(field_ring(F), field_ring(L), v)"},
						Conclusion: "«coeffSource» = «coeffHost»(L) ∧ nf_dirichlet(F) = nf_dirichlet(L)",
					},
					Derive(func(b *Argument) {
						L := b.FixAs[FieldOps[Complex]]("L")
						v := b.FixAs[Fun[A, Complex]]("v")
						iso := b.Assume()
						targetField := b.Have(
							"the target is a number field",
							"number_field(L)",
							By(iso, number_field_places.NfHostDef.At(L)))
						coefficients := b.Have(
							"the number of ideals of each norm is invariant",
							"«coeffSource» = «coeffHost»(L)",
							Derive(func(c *Argument) {
								c.Do(Funext())
								n := c.FixAs[Nat]("n")
								counts := c.Have(
									"the two norm fibres have the same cardinality",
									"card(nf_ideals(F, n)) = card(nf_ideals(L, n))",
									By(numberField, targetField, iso, number_field_places.NormIdealCount.At(F, L, v, n)))
								c.Show(
									"embed the common coefficient in the complex numbers",
									By(Normalized, counts))
							}))
						b.Do(SplitConj(
							Case(
								"both fields have the same coefficients",
								By(coefficients)),
							Case(
								"the coefficients determine the Dirichlet series",
								Derive(func(c *Argument) {
									c.Do(Funext())
									c.FixAs[Complex]("s")
									c.Show(
										"read the series with the transported coefficients",
										Simp(Fwd(NfDirichletDef)),
										coefficients.Rw(),
										Basic())
								})),
						))
					}))
				series := a.Conjuncts(
					GroupPremises(complexModel, transportedSeries.At(K, u)),
					"the coefficient functions agree",
					"the Dirichlet series agree")
				h, onHost := a.UnpackAs[Fun[Complex, Complex]](
					GroupPremises(model[0], At(HostZetaRegularization, K)), "h")
				regular := a.Conjuncts(
					onHost,
					"the entire continuation on the host",
					"the numerator is nonzero at one",
					"the regularization reflects zeros")
				sourceContinuation := a.Have(
					"the same entire function continues the series on the source field",
					"nf_continuation(F, h)",
					Simp(Fwd(NfContinuationDef)),
					series[1].Rw(),
					By(regular[0], NfContinuationDef.Inst[Complex]().At(K, h)))
				sourceValue := a.Have(
					"the host's regularization is the chosen one for the source field",
					"h = dedekind_regular(F)",
					By(sourceContinuation, At(unique, F, h)))
				sourceChosen := a.Have(
					"so the chosen regularization continues the series of the source field",
					"nf_continuation(F, dedekind_regular(F))",
					By(Normalized, sourceContinuation, sourceValue))
				a.Do(SplitConjAll(
					Case(
						"the chosen function is an entire regularization",
						By(sourceChosen)),
					Case(
						"the numerator at one is nonzero",
						By(Normalized, sourceValue, regular[1])),
					Case(
						"the entire regularization is unique",
						Cite(unique)),
					Case(
						"the two sums converge to the zeta value to the right of one",
						Derive(func(b *Argument) {
							converges := b.Have(
								"transport Dirichlet convergence from the complex host",
								"∀w:complex. &1 < re(w) ⇒ dirichlet_sums(«coeffSource», w, nf_dirichlet(F, w))",
								Derive(func(c *Argument) {
									w := c.FixAs[Complex]("w")
									right := c.Assume()
									c.Show(
										"use the Dirichlet sum on the complex host",
										series[0].Rw(),
										series[1].Rw(),
										By(complexModel, right, ZetaUnfold.At(K, w)))
								}))
							s := b.FixAs[Complex]("s")
							right := b.Assume()
							one := b.TermAs[Real]("&1")
							away := b.Have(
								"a point to the right of one differs from one",
								"s ≠ &1",
								ByArith(right, complex_field.PartsOfReal.At(one)))
							continuedValues := b.Conjuncts(
								b.Unfolded(sourceChosen, NfContinuationDef),
								"the chosen regularization is entire",
								"its right-half-plane equation")
							numerator := b.Have(
								"the entire numerator is the regularized Dirichlet series",
								"dedekind_regular(F, s) = (s - &1) * nf_dirichlet(F, s)",
								By(right, continuedValues[1].At(s)))
							value := b.Have(
								"the zeta value equals the Dirichlet value",
								"dedekind_zeta(F, s) = nf_dirichlet(F, s)",
								Simp(Fwd(DedekindZetaDef)),
								numerator.Rw(),
								ByArith(away))
							b.Do(value.Rw(), SplitConj(
								Case(
									"the Dirichlet sum has the zeta value",
									By(right, converges.At(s))),
								Case(
									"the unordered sum has the same value",
									Derive(func(c *Argument) {
										norms := c.Conjuncts(
											GroupPremises(numberField, At(IdealNormFibres, F)),
											"the ideal norms are positive",
											"the finite fibres are the fixed-norm ideal collections")
										finite := c.Have(
											"each norm fibre is finite",
											"∀n:num. finite(«normFibre»(n))",
											Derive(func(d *Argument) {
												n := d.FixAs[Nat]("n")
												d.Show(
													"read finiteness from the fibre statement",
													By(norms[1].At(n)))
											}))
										fibreCounts := c.Have(
											"the norm fibres give the Dirichlet coefficients",
											"«fibreCoeff» = «coeffSource»",
											Derive(func(d *Argument) {
												d.Do(Funext())
												n := d.FixAs[Nat]("n")
												equal := d.Have(
													"the fibre is the fixed-norm collection",
													"«normFibre»(n) = nf_ideals(F, n)",
													By(norms[1].At(n)))
												d.Show(
													"the two ideal collections have the same coefficient",
													Congr(),
													BySets(equal))
											}))
										reS := c.TermAs[Complex]("complex_of_real(re(s))")
										rightReal := c.Have(
											"the real part also lies in the convergence half-plane",
											"&1 < re(complex_of_real(re(s)))",
											ByArith(right, complex_field.PartsOfReal.At(c.TermAs[Real]("re(s)"))))
										complexSum := c.Have(
											"the fibre series converges at the original argument",
											"dirichlet_sums(«fibreCoeff», s, nf_dirichlet(F, s))",
											fibreCounts.Rw(),
											By(right, converges.At(s)))
										realSum := c.Have(
											"the fibre series also converges at the real part",
											"dirichlet_sums(«fibreCoeff», complex_of_real(re(s)), nf_dirichlet(F, complex_of_real(re(s))))",
											fibreCounts.Rw(),
											By(rightReal, converges.At(reS)))
										c.Show(
											"regroup the series over its finite norm fibres",
											By(
												norms[0],
												finite,
												complexSum,
												realSum,
												dirichlet_series.DirichletSumsByFiniteFibres.At(
													c.TermAs[Set[Set[A]]]("«nonzeroIdeals»"),
													c.TermAs[Fun[Set[A], Nat]]("«idealNorm»"), s,
													c.TermAs[Complex]("nf_dirichlet(F, s)"),
													c.TermAs[Complex]("nf_dirichlet(F, complex_of_real(re(s)))"))))
									})),
							))
						})),
					Case(
						"zeros of the zeta function reflect inside the open strip",
						Derive(func(b *Argument) {
							s := b.FixAs[Complex]("s")
							inStrip := b.Assume()
							one := b.TermAs[Real]("&1")
							away := b.Have(
								"the original and reflected points both differ from one",
								"s ≠ &1 ∧ complex_of_real(&1) - s ≠ &1",
								SplitConj(
									Case(
										"the point differs from one, its real part being below one",
										ByArith(inStrip, complex_field.PartsOfReal.At(one))),
									Case(
										"the reflected point differs from one",
										Derive(func(c *Argument) {
											nonzero := c.Have(
												"the point differs from zero, its real part being positive",
												"s ≠ &0",
												ByArith(inStrip, complex_field.PartsOfReal.At(c.TermAs[Real]("&0"))))
											c.Show(
												"so 1 − s differs from 1",
												ByArith(nonzero))
										})),
								))
							numerator := b.Have(
								"away from one the regularized value is the zeta value times s − 1",
								"dedekind_regular(F, s) = dedekind_zeta(F, s) * (s - &1)",
								Simp(Fwd(DedekindZetaDef)),
								ByArith(away))
							sourceZero := b.Have(
								"the zero gives zero regularized value",
								"dedekind_regular(F, s) = &0",
								ByArith(numerator, inStrip))
							hostZero := b.Have(
								"the host witness vanishes at the same point",
								"h(s) = &0",
								By(Normalized, sourceValue, sourceZero))
							hostReflectedZero := b.Have(
								"the functional equation reflects the host zero",
								"h(&1 - s) = &0",
								By(inStrip, hostZero, regular[2].At(s)))
							reflectedZero := b.Have(
								"the chosen regularization vanishes at the reflected point",
								"dedekind_regular(F, complex_of_real(&1) - s) = &0",
								By(Normalized, sourceValue, hostReflectedZero))
							b.Show(
								"the reflected zeta quotient has zero numerator",
								Simp(Fwd(DedekindZetaDef)),
								ByArith(away, reflectedZero))
						})),
					Case(
						"the zeta function is independent of the complex host",
						Derive(func(b *Argument) {
							L := b.FixAs[FieldOps[Complex]]("L")
							v := b.FixAs[Fun[A, Complex]]("v")
							iso := b.Assume()
							agree := b.Have(
								"the Dirichlet series agrees on the arbitrary host",
								"nf_dirichlet(L) = nf_dirichlet(F)",
								By(iso, transportedSeries.At(L, v)))
							toHost := b.Have(
								"the same entire function continues the arbitrary host series",
								"nf_continuation(L, h)",
								Simp(Fwd(NfContinuationDef)),
								agree.Rw(),
								By(sourceContinuation, NfContinuationDef.At(F, h)))
							same := b.Have(
								"h is the chosen regularization of both, so the two agree",
								"dedekind_regular(F) = dedekind_regular(L)",
								By(Normalized, sourceValue, toHost, At(ctx.AtTypeVars(unique, TypeBinder.BindA[Complex]()), L, h)))
							b.Do(Funext())
							b.FixAs[Complex]("s")
							b.Show(
								"the two zeta definitions use the same regularization",
								Simp(Fwd(DedekindZetaDef)),
								same.Rw(),
								Basic())
						})),
				))
			})
		}),
})}
