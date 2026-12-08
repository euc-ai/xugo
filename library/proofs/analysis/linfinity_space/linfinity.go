package linfinity_space

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/function_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/submodule"
	"github.com/euc-ai/xugo/library/proofs/analysis/hilbert_space"
	"github.com/euc-ai/xugo/library/proofs/analysis/lp_space"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_abs"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_field"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_topology"
	"github.com/euc-ai/xugo/library/proofs/measure/almost_everywhere_function"
	"github.com/euc-ai/xugo/library/proofs/measure/complex_measure_integral"
	"github.com/euc-ai/xugo/library/proofs/measure/measure_space"
	"github.com/euc-ai/xugo/library/proofs/real/extended_nonneg_real"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_field"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_sequences"
	"github.com/euc-ai/xugo/library/proofs/real/real_sgn_abs"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/topology/complete_metric"
	"github.com/euc-ai/xugo/library/registry"
)

// LInfinitySeminorm supplies the essential-supremum seminorm and its null kernel,
// and its Cauchy sequences converge in it by LInfinityCauchyLimit.
var LInfinitySeminorm = lInfinitySeminormThm{family.Add(registry.ProofEntry{
	Name: "LInfinitySeminorm",
	Reading: "When μ(Ω) = 0, every function has essential " +
		"supremum zero and L-infinity is the zero space.",
	Key: "prop_4c717f6f9726d65e",
	Build: family.Sections(Statement{
		Binders: "∀Ω:set(A). ∀S:set(set(A)). ∀μ:(set(A) → extended_nonneg_real).",
		Hypotheses: []string{
			"measure_on(Ω, S, μ)",
		},
		Conclusion: "complex_seminorm(linfinity_function_module(Ω, S, μ), «essSupNorm»(Ω, S, μ)) ∧ " +
			"seminorm_kernel(linfinity_function_module(Ω, S, μ), «essSupNorm»(Ω, S, μ)) = " +
			"null_functions(Ω, S, μ) ∧ " +
			"(∀f:(num → A → complex). " +
			"    metric_cauchy(linfinity_function_module(Ω, S, μ).carrier, " +
			"        norm_distance(linfinity_function_module(Ω, S, μ), «essSupNorm»(Ω, S, μ)), " +
			"        f) ⇒ " +
			"    ∃g:(A → complex). " +
			"        g ∈ linfinity_functions(Ω, S, μ) ∧ " +
			"        real_converges_to(λn:num. «essSupNorm»(Ω, S, μ, λx:A. f(n, x) - g(x)), &0))",
	},
		func(ctx *Script, headline string) *GoalStackNode {
			sumBound := ctx.Lemma(Statement{
				Binders: "∀Ω:set(A). " +
					"∀S:set(set(A)). " +
					"∀μ:((A → bool) → extended_nonneg_real). " +
					"∀f g:(A → complex).",
				Hypotheses: []string{
					"measure_on(Ω, S, μ)",
					"essential_sup(Ω, S, μ, f) ≠ extended_infinity",
					"essential_sup(Ω, S, μ, g) ≠ extended_infinity",
				},
				Conclusion: "essential_sup(Ω, S, μ, λx:A. f(x) + g(x)) ≠ extended_infinity ∧ " +
					"«essSupNorm»(Ω, S, μ, λx:A. f(x) + g(x)) ≤ «essSupNorm»(Ω, S, μ, f) + «essSupNorm»(Ω, S, μ, g)",
			},
				func(
					a *Argument,
					Ω *Expr[Set[A]],
					S *Expr[Set[Set[A]]],
					μ *Arrow[Set[A], ExtendedNonnegReal],
					f, g *Arrow[A, Complex],
					measure, finiteF, finiteG Fact,
				) {
					sum := a.TermAs[Real](
						"«essSupNorm»(Ω, S, μ, f) + «essSupNorm»(Ω, S, μ, g)")
					bothAE := a.Have(
						"|f| and |g| are at most their essential suprema together, almost everywhere",
						"measure_ae(Ω, S, μ, λx:A. |f(x)| ≤ «essSupNorm»(Ω, S, μ, f) ∧ |g(x)| ≤ «essSupNorm»(Ω, S, μ, g))",
						By(
							measure,
							finiteF,
							finiteG,
							lp_space.EssentialSupBound.At(Ω, S, μ, f),
							lp_space.EssentialSupBound.At(Ω, S, μ, g),
							measure_space.AEConjunction.At(
								Ω,
								S,
								μ,
								a.TermAs[Set[A]]("λx:A. |f(x)| ≤ «essSupNorm»(Ω, S, μ, f)"),
								a.TermAs[Set[A]]("λx:A. |g(x)| ≤ «essSupNorm»(Ω, S, μ, g)"))))
					triangle := a.Have(
						"wherever both bounds hold, the triangle inequality bounds |f + g| by their sum",
						Statement{
							Binders: "∀x:A.",
							Hypotheses: []string{
								"x ∈ Ω",
								"|f(x)| ≤ «essSupNorm»(Ω, S, μ, f) ∧ |g(x)| ≤ «essSupNorm»(Ω, S, μ, g)",
							},
							Conclusion: "|f(x) + g(x)| ≤ «essSupNorm»(Ω, S, μ, f) + «essSupNorm»(Ω, S, μ, g)",
						},
						Derive(func(b *Argument) {
							x := b.FixAs[A]("x")
							both := b.Assume()
							b.Show(
								"|f(x) + g(x)| ≤ |f(x)| + |g(x)|",
								ByArith(both, complex_abs.AbsTriangle.At(f.Apply(x), g.Apply(x))))
						}))
					sumAE := a.Have(
						"so |f + g| is at most the sum of the two essential suprema almost everywhere",
						"measure_ae(Ω, S, μ, λx:A. |f(x) + g(x)| ≤ «essSupNorm»(Ω, S, μ, f) + «essSupNorm»(Ω, S, μ, g))",
						By(
							bothAE,
							triangle,
							measure_space.AEMono.At(
								Ω,
								S,
								μ,
								a.TermAs[Set[A]](
									"λx:A. |f(x)| ≤ «essSupNorm»(Ω, S, μ, f) ∧ |g(x)| ≤ «essSupNorm»(Ω, S, μ, g)"),
								a.TermAs[Set[A]](
									"λx:A. |f(x) + g(x)| ≤ «essSupNorm»(Ω, S, μ, f) + «essSupNorm»(Ω, S, μ, g)"))))
					nonnegative := a.Have(
						"the sum of the essential suprema is nonnegative",
						"&0 ≤ «essSupNorm»(Ω, S, μ, f) + «essSupNorm»(Ω, S, μ, g)",
						ByArith(
							extended_nonneg_real.ToRealNonneg.At(a.TermAs[ExtendedNonnegReal]("essential_sup(Ω, S, μ, f)")),
							extended_nonneg_real.ToRealNonneg.At(a.TermAs[ExtendedNonnegReal]("essential_sup(Ω, S, μ, g)"))))
					a.Show(
						"so the sum is an essential bound of f + g: its essential supremum is finite and at most the sum",
						By(
							nonnegative,
							sumAE,
							lp_space.EssentialSupLeast.At(Ω, S, μ, a.TermAs[Fun[A, Complex]]("λx:A. f(x) + g(x)"), sum),
							extended_nonneg_real.LeOfRealFinite.At(
								a.TermAs[ExtendedNonnegReal]("essential_sup(Ω, S, μ, λx:A. f(x) + g(x))"),
								sum)))
				})
			scaleBound := ctx.Lemma(Statement{
				Binders: "∀Ω:set(A). " +
					"∀S:set(set(A)). " +
					"∀μ:((A → bool) → extended_nonneg_real). " +
					"∀c:complex. " +
					"∀f:(A → complex).",
				Hypotheses: []string{
					"measure_on(Ω, S, μ)",
					"essential_sup(Ω, S, μ, f) ≠ extended_infinity",
				},
				Conclusion: "essential_sup(Ω, S, μ, λx:A. c * f(x)) ≠ extended_infinity ∧ " +
					"«essSupNorm»(Ω, S, μ, λx:A. c * f(x)) = |c| * «essSupNorm»(Ω, S, μ, f)",
			},
				func(
					a *Argument,
					Ω *Expr[Set[A]],
					S *Expr[Set[Set[A]]],
					μ *Arrow[Set[A], ExtendedNonnegReal],
					c *Expr[Complex],
					f *Arrow[A, Complex],
					measure, finite Fact,
				) {
					modulus := a.TermAs[Real]("|c|")
					norm := a.TermAs[Real]("«essSupNorm»(Ω, S, μ, f)")
					multiple := a.TermAs[Fun[A, Complex]]("λx:A. c * f(x)")
					scaledNorm := a.TermAs[Real]("«essSupNorm»(Ω, S, μ, λx:A. c * f(x))")
					scaledSup := a.TermAs[ExtendedNonnegReal]("essential_sup(Ω, S, μ, λx:A. c * f(x))")
					product := a.TermAs[Real]("|c| * «essSupNorm»(Ω, S, μ, f)")
					quotient := a.TermAs[Real]("«essSupNorm»(Ω, S, μ, λx:A. c * f(x)) / |c|")
					boundAE := a.Have(
						"|f| is at most its essential supremum almost everywhere",
						"measure_ae(Ω, S, μ, λx:A. |f(x)| ≤ «essSupNorm»(Ω, S, μ, f))",
						By(measure, finite, lp_space.EssentialSupBound.At(Ω, S, μ, f)))
					scaled := a.Have(
						"where |f(x)| is at most it, |c f(x)| = |c| |f(x)| is at most |c| times it",
						"∀x:A. x ∈ Ω ∧ |f(x)| ≤ «essSupNorm»(Ω, S, μ, f) ⇒ |c * f(x)| ≤ |c| * «essSupNorm»(Ω, S, μ, f)",
						Derive(func(b *Argument) {
							x := b.FixAs[A]("x")
							below := b.Assume()
							b.Show(
								"multiplying by the nonnegative |c| keeps the order",
								By(
									below,
									complex_abs.AbsMul.At(c, f.Apply(x)),
									complex_abs.AbsNonneg.At(c),
									real_order_ring.LessEqMulLeft.At(modulus, b.TermAs[Real]("|f(x)|"), norm)))
						}))
					scaledAE := a.Have(
						"so |c f| is at most |c| times the essential supremum of f almost everywhere",
						"measure_ae(Ω, S, μ, λx:A. |c * f(x)| ≤ |c| * «essSupNorm»(Ω, S, μ, f))",
						By(
							boundAE,
							scaled,
							measure_space.AEMono.At(
								Ω,
								S,
								μ,
								a.TermAs[Set[A]]("λx:A. |f(x)| ≤ «essSupNorm»(Ω, S, μ, f)"),
								a.TermAs[Set[A]]("λx:A. |c * f(x)| ≤ |c| * «essSupNorm»(Ω, S, μ, f)"))))
					productNonneg := a.Have(
						"that product is nonnegative",
						"&0 ≤ |c| * «essSupNorm»(Ω, S, μ, f)",
						ByArith(
							extended_nonneg_real.ToRealNonneg.At(a.TermAs[ExtendedNonnegReal]("essential_sup(Ω, S, μ, f)")),
							complex_abs.AbsNonneg.At(c)))
					upper := a.Have(
						"so it is an essential bound of c f: the essential supremum of c f is finite and at most it",
						"essential_sup(Ω, S, μ, λx:A. c * f(x)) ≠ extended_infinity ∧ "+
							"«essSupNorm»(Ω, S, μ, λx:A. c * f(x)) ≤ |c| * «essSupNorm»(Ω, S, μ, f)",
						By(
							productNonneg,
							scaledAE,
							lp_space.EssentialSupLeast.At(Ω, S, μ, multiple, product),
							extended_nonneg_real.LeOfRealFinite.At(scaledSup, product)))
					nonzero := a.Unless(
						a.TermAs[Bool]("c = &0"),
						"at c = 0 both sides vanish",
						Given(func(b *Argument, zero Fact) {
							b.Show(
								"an essential supremum at most |0| times another is 0",
								ByArith(zero, upper, complex_abs.AbsEqZero.At(c), extended_nonneg_real.ToRealNonneg.At(scaledSup)))
						}))
					positive := a.Have(
						"|c| is positive",
						"&0 < |c|",
						By(nonzero, complex_abs.AbsPosIffNonzero.At(c)))
					quotientNonneg := a.Have(
						"the essential supremum of c f divided by |c| is nonnegative",
						"&0 ≤ «essSupNorm»(Ω, S, μ, λx:A. c * f(x)) / |c|",
						ByArith(
							positive,
							extended_nonneg_real.ToRealNonneg.At(scaledSup),
							real_order_field.LessEqDivMulLeft.At(a.TermAs[Real]("&0"), scaledNorm, modulus)))
					scaledBoundAE := a.Have(
						"|c f| is at most its own essential supremum almost everywhere",
						"measure_ae(Ω, S, μ, λx:A. |c * f(x)| ≤ «essSupNorm»(Ω, S, μ, λx:A. c * f(x)))",
						By(measure, upper, lp_space.EssentialSupBound.At(Ω, S, μ, multiple)))
					divided := a.Have(
						"where |c f(x)| is at most it, dividing by |c| bounds |f(x)|",
						Statement{
							Binders: "∀x:A.",
							Hypotheses: []string{
								"x ∈ Ω",
								"|c * f(x)| ≤ «essSupNorm»(Ω, S, μ, λx:A. c * f(x))",
							},
							Conclusion: "|f(x)| ≤ «essSupNorm»(Ω, S, μ, λx:A. c * f(x)) / |c|",
						},
						Derive(func(b *Argument) {
							x := b.FixAs[A]("x")
							below := b.Assume()
							b.Show(
								"|c| |f(x)| = |c f(x)| is at most the essential supremum of c f",
								ByArith(
									below,
									positive,
									complex_abs.AbsMul.At(c, f.Apply(x)),
									real_order_field.LessEqDivMulLeft.At(b.TermAs[Real]("|f(x)|"), scaledNorm, modulus)))
						}))
					dividedAE := a.Have(
						"so |f| is at most that quotient almost everywhere",
						"measure_ae(Ω, S, μ, λx:A. |f(x)| ≤ «essSupNorm»(Ω, S, μ, λx:A. c * f(x)) / |c|)",
						By(
							scaledBoundAE,
							divided,
							measure_space.AEMono.At(
								Ω,
								S,
								μ,
								a.TermAs[Set[A]]("λx:A. |c * f(x)| ≤ «essSupNorm»(Ω, S, μ, λx:A. c * f(x))"),
								a.TermAs[Set[A]]("λx:A. |f(x)| ≤ «essSupNorm»(Ω, S, μ, λx:A. c * f(x)) / |c|"))))
					lower := a.Have(
						"so the quotient is an essential bound of f, at least its essential supremum",
						"«essSupNorm»(Ω, S, μ, f) ≤ «essSupNorm»(Ω, S, μ, λx:A. c * f(x)) / |c|",
						By(
							quotientNonneg,
							dividedAE,
							lp_space.EssentialSupLeast.At(Ω, S, μ, f, quotient),
							extended_nonneg_real.LeOfRealFinite.At(
								a.TermAs[ExtendedNonnegReal]("essential_sup(Ω, S, μ, f)"), quotient)))
					a.Show(
						"multiplied by |c|, the lower bound meets the upper one",
						ByArith(lower, positive, upper, real_order_field.LessEqDivMulLeft.At(norm, scaledNorm, modulus)))
				})
			pointwiseOperations := ctx.Lemma("∀Ω:set(A). ∀S:set(set(A)). "+
				"    measurable_function_module(Ω, S).carrier = measurable_functions(Ω, S) ∧ "+
				"    measurable_function_module(Ω, S).zero = (λx:A. &0) ∧ "+
				"    measurable_function_module(Ω, S).add = "+
				"    (λf:(A → complex). λg:(A → complex). λx:A. f(x) + g(x)) ∧ "+
				"    measurable_function_module(Ω, S).neg = (λf:(A → complex). λx:A. -f(x)) ∧ "+
				"    measurable_function_module(Ω, S).smul = λc:complex. λf:(A → complex). λx:A. c * f(x)",
				func(a *Argument, Ω *Expr[Set[A]], S *Expr[Set[Set[A]]]) {
					a.Show(
						"the measurable function module restricts the function module, whose operations are pointwise",
						Simp(
							Fwd(almost_everywhere_function.MeasurableFunctionModuleDef),
							Fwd(complex_field.ComplexRingDef),
							Fwd(module_record.RestrictModuleDef),
							Fwd(module_record.ModCarrierDef),
							Fwd(module_record.ModZeroDef),
							Fwd(module_record.ModAddDef),
							Fwd(module_record.ModNegDef),
							Fwd(module_record.ModSmulDef),
							Fwd(function_module.FunctionModuleDef)),
						Unfold(function_module.FunZeroDef),
						Unfold(function_module.FunAddDef),
						Unfold(function_module.FunNegDef),
						Unfold(function_module.FunSmulDef))
				})
			return ctx.Theorem(headline,
				func(
					a *Argument,
					Ω *Expr[Set[A]],
					S *Expr[Set[Set[A]]],
					μ *Arrow[Set[A], ExtendedNonnegReal],
					measure Fact,
				) {
					ring := a.TermAs[module_record.RingOps[Complex]]("complex_ring")
					ambient := a.TermAs[module_record.ModuleOps[Complex, Fun[A, Complex]]](
						"measurable_function_module(Ω, S)")
					additive := a.TermAs[group.GroupOps[Fun[A, Complex]]](
						"module_additive_group(measurable_function_module(Ω, S))")
					bounded := a.TermAs[Set[Fun[A, Complex]]]("linfinity_functions(Ω, S, μ)")
					space := a.TermAs[module_record.ModuleOps[Complex, Fun[A, Complex]]](
						"linfinity_function_module(Ω, S, μ)")
					seminorm := a.TermAs[Fun[Fun[A, Complex], Real]]("«essSupNorm»(Ω, S, μ)")
					sigma := measure_space.MeasureSigmaAlgebra.Read(measure)
					isModule := a.Have(
						"so the measurable functions form a complex module",
						"module_on(complex_ring, measurable_function_module(Ω, S))",
						By(sigma, almost_everywhere_function.MeasurableFunctionModule.At(Ω, S)))
					operations := a.Have(
						"its carrier is the measurable functions and its operations are pointwise",
						"measurable_function_module(Ω, S).carrier = measurable_functions(Ω, S) ∧ "+
							"measurable_function_module(Ω, S).zero = (λx:A. complex_of_real(&0)) ∧ "+
							"measurable_function_module(Ω, S).add = "+
							"(λf:(A → complex). λg:(A → complex). λx:A. f(x) + g(x)) ∧ "+
							"measurable_function_module(Ω, S).neg = (λf:(A → complex). λx:A. -f(x)) ∧ "+
							"measurable_function_module(Ω, S).smul = λc:complex. λf:(A → complex). λx:A. c * f(x)",
						By(Normalized, At(pointwiseOperations, Ω, S)))
					additiveGroup := a.Have(
						"its additive group has the module's carrier, zero, addition and negation",
						"group_on(module_additive_group(measurable_function_module(Ω, S))) ∧ "+
							"module_additive_group(measurable_function_module(Ω, S)).carrier = "+
							"measurable_function_module(Ω, S).carrier ∧ "+
							"module_additive_group(measurable_function_module(Ω, S)).one = "+
							"measurable_function_module(Ω, S).zero ∧ "+
							"module_additive_group(measurable_function_module(Ω, S)).mul = "+
							"measurable_function_module(Ω, S).add ∧ "+
							"module_additive_group(measurable_function_module(Ω, S)).inv = "+
							"measurable_function_module(Ω, S).neg",
						By(
							isModule,
							module.AddGroupOn.At(ring, ambient),
							module_record.ModuleAdditiveGroupFields.At(ambient)))
					membership := a.Have(
						"an essentially bounded function is measurable, with finite essential supremum",
						Statement{
							Binders: "∀f:(A → complex).",
							Hypotheses: []string{
								"f ∈ linfinity_functions(Ω, S, μ)",
							},
							Conclusion: "f ∈ measurable_function_module(Ω, S).carrier ∧ " +
								"essential_sup(Ω, S, μ, f) ≠ extended_infinity",
						},
						BySets(lp_space.LInfinityFunctionsDef.At(Ω, S, μ)))
					inside := a.Have(
						"so the essentially bounded functions lie in the module",
						"linfinity_functions(Ω, S, μ) ⊆ measurable_function_module(Ω, S).carrier",
						By(
							membership,
							set_basic.SubsetDef.At(
								bounded, a.TermAs[Set[Fun[A, Complex]]]("measurable_function_module(Ω, S).carrier"))))
					zeroInModule := a.Have(
						"the zero function is in the module",
						"measurable_function_module(Ω, S).zero ∈ measurable_function_module(Ω, S).carrier",
						By(additiveGroup, group.OneIn.At(additive)))
					zeroOnΩ := a.Have(
						"the zero function vanishes at every point of Ω",
						"∀x:A. x ∈ Ω ⇒ measurable_function_module(Ω, S).zero(x) = complex_of_real(&0)",
						By(Normalized, operations))
					zeroAE := a.Have(
						"so it vanishes almost everywhere",
						"measure_ae(Ω, S, μ, λx:A. measurable_function_module(Ω, S).zero(x) = complex_of_real(&0))",
						By(
							measure,
							zeroOnΩ,
							measure_space.AEOfEverywhere.At(
								Ω,
								S,
								μ,
								a.TermAs[Set[A]]("λx:A. measurable_function_module(Ω, S).zero(x) = complex_of_real(&0)"))))
					zeroNorm := a.Have(
						"so its essential supremum is zero",
						"essential_sup(Ω, S, μ, measurable_function_module(Ω, S).zero) ≠ extended_infinity ∧ "+
							"«essSupNorm»(Ω, S, μ, measurable_function_module(Ω, S).zero) = &0",
						By(
							measure,
							zeroAE,
							lp_space.EssentialSupZeroIffAE.At(
								Ω, S, μ, a.TermAs[Fun[A, Complex]]("measurable_function_module(Ω, S).zero")),
							extended_nonneg_real.ZeroNotInfinity,
							extended_nonneg_real.ToRealZero))
					zeroBounded := a.Have(
						"and the zero function is essentially bounded",
						"measurable_function_module(Ω, S).zero ∈ linfinity_functions(Ω, S, μ)",
						BySets(zeroInModule, zeroNorm, lp_space.LInfinityFunctionsDef.At(Ω, S, μ)))
					sums := a.Have(
						"a sum of essentially bounded functions is essentially bounded, and the triangle inequality holds",
						Statement{
							Binders: "∀f g:(A → complex).",
							Hypotheses: []string{
								"f ∈ linfinity_functions(Ω, S, μ)",
								"g ∈ linfinity_functions(Ω, S, μ)",
							},
							Conclusion: "measurable_function_module(Ω, S).add(f, g) ∈ linfinity_functions(Ω, S, μ) ∧ " +
								"«essSupNorm»(Ω, S, μ, measurable_function_module(Ω, S).add(f, g)) ≤ " +
								"«essSupNorm»(Ω, S, μ, f) + «essSupNorm»(Ω, S, μ, g)",
						},
						Derive(func(b *Argument) {
							f := b.FixAs[Fun[A, Complex]]("f")
							g := b.FixAs[Fun[A, Complex]]("g")
							members := b.Assume()
							parts := b.Have(
								"f and g are measurable, with finite essential suprema",
								"f ∈ measurable_function_module(Ω, S).carrier ∧ "+
									"g ∈ measurable_function_module(Ω, S).carrier ∧ "+
									"essential_sup(Ω, S, μ, f) ≠ extended_infinity ∧ "+
									"essential_sup(Ω, S, μ, g) ≠ extended_infinity",
								By(members, membership.At(f), membership.At(g)))
							sumInModule := b.Have(
								"their sum is in the module, closed under the group operation",
								"measurable_function_module(Ω, S).add(f, g) ∈ measurable_function_module(Ω, S).carrier",
								By(parts, additiveGroup, group.MulIn.At(additive, f, g)))
							pointwise := b.Have(
								"the module's sum is the pointwise sum",
								"measurable_function_module(Ω, S).add(f, g) = λx:A. f(x) + g(x)",
								By(operations))
							pointwiseIn := b.Simplified(sumInModule, Fwd(pointwise))
							bound := b.Have(
								"the essential supremum of the pointwise sum is finite and at most the sum of the two",
								"essential_sup(Ω, S, μ, λx:A. f(x) + g(x)) ≠ extended_infinity ∧ "+
									"«essSupNorm»(Ω, S, μ, λx:A. f(x) + g(x)) ≤ «essSupNorm»(Ω, S, μ, f) + «essSupNorm»(Ω, S, μ, g)",
								By(measure, parts, At(sumBound, Ω, S, μ, f, g)))
							b.Show(
								"so the pointwise sum is essentially bounded, with the triangle inequality",
								pointwise.Rw(),
								BySets(pointwiseIn, bound, lp_space.LInfinityFunctionsDef.At(Ω, S, μ)))
						}))
					multiples := a.Have(
						"a scalar multiple of an essentially bounded function "+
							"is essentially bounded, and the seminorm is homogeneous",
						Statement{
							Binders: "∀c:complex. ∀f:(A → complex).",
							Hypotheses: []string{
								"f ∈ linfinity_functions(Ω, S, μ)",
							},
							Conclusion: "measurable_function_module(Ω, S).smul(c, f) ∈ linfinity_functions(Ω, S, μ) ∧ " +
								"«essSupNorm»(Ω, S, μ, measurable_function_module(Ω, S).smul(c, f)) = " +
								"|c| * «essSupNorm»(Ω, S, μ, f)",
						},
						Derive(func(b *Argument) {
							c := b.FixAs[Complex]("c")
							f := b.FixAs[Fun[A, Complex]]("f")
							member := b.Assume()
							parts := b.Have(
								"f is measurable, with finite essential supremum",
								"f ∈ measurable_function_module(Ω, S).carrier ∧ essential_sup(Ω, S, μ, f) ≠ extended_infinity",
								By(member, membership.At(f)))
							scalar := b.Have(
								"every complex number is a scalar of the complex ring",
								"c ∈ complex_ring.carrier",
								Simp(Fwd(complex_field.ComplexRingDef), Fwd(module_record.RingCarrierDef)),
								By(set_basic.InUniv.At(c)))
							multipleInModule := b.Have(
								"so c f is in the module",
								"measurable_function_module(Ω, S).smul(c, f) ∈ measurable_function_module(Ω, S).carrier",
								By(parts, isModule, scalar, module.SmulIn.At(ring, ambient, c, f)))
							pointwise := b.Have(
								"the module's scalar multiple is the pointwise one",
								"measurable_function_module(Ω, S).smul(c, f) = λx:A. c * f(x)",
								By(operations))
							pointwiseIn := b.Simplified(multipleInModule, Fwd(pointwise))
							homogeneous := b.Have(
								"the essential supremum of the pointwise multiple is finite and |c| times that of f",
								"essential_sup(Ω, S, μ, λx:A. c * f(x)) ≠ extended_infinity ∧ "+
									"«essSupNorm»(Ω, S, μ, λx:A. c * f(x)) = |c| * «essSupNorm»(Ω, S, μ, f)",
								By(measure, parts, At(scaleBound, Ω, S, μ, c, f)))
							b.Show(
								"so the pointwise multiple is essentially bounded, with the homogeneity",
								pointwise.Rw(),
								BySets(pointwiseIn, homogeneous, lp_space.LInfinityFunctionsDef.At(Ω, S, μ)))
						}))
					isSubmodule := a.Have(
						"so the essentially bounded functions form a submodule",
						"submodule(complex_ring, measurable_function_module(Ω, S), linfinity_functions(Ω, S, μ))",
						By(
							isModule,
							inside,
							zeroBounded,
							sums,
							multiples,
							submodule.SubmoduleCriterion.At(ring, ambient, bounded)))
					spaceModule := a.Have(
						"which is a complex module of its own",
						"module_on(complex_ring, linfinity_function_module(Ω, S, μ))",
						Simp(Fwd(lp_space.LInfinityFunctionModuleDef)),
						By(isModule, isSubmodule, submodule.SubmoduleModuleOn.At(ring, ambient, bounded)))
					restricted := a.Have(
						"its operations are the measurable function module's, on the essentially bounded functions",
						"linfinity_function_module(Ω, S, μ).carrier = linfinity_functions(Ω, S, μ) ∧ "+
							"linfinity_function_module(Ω, S, μ).zero = measurable_function_module(Ω, S).zero ∧ "+
							"linfinity_function_module(Ω, S, μ).add = measurable_function_module(Ω, S).add ∧ "+
							"linfinity_function_module(Ω, S, μ).neg = measurable_function_module(Ω, S).neg ∧ "+
							"linfinity_function_module(Ω, S, μ).smul = measurable_function_module(Ω, S).smul",
						By(
							lp_space.LInfinityFunctionModuleDef.At(Ω, S, μ),
							module_record.RestrictModuleFields.At(ambient, bounded)))
					isSeminorm := a.Have(
						"the essential supremum is a seminorm there: zero "+
							"at zero, nonnegative, subadditive and homogeneous",
						"complex_seminorm(linfinity_function_module(Ω, S, μ), «essSupNorm»(Ω, S, μ))",
						By(
							spaceModule,
							restricted,
							zeroNorm,
							sums,
							multiples,
							hilbert_space.SeminormDef.At(space, seminorm),
							extended_nonneg_real.ToRealNonneg))
					memberwise := a.Have(
						"an essentially bounded function has seminorm zero exactly when it vanishes almost everywhere",
						"∀f:(A → complex). "+
							"    f ∈ seminorm_kernel(linfinity_function_module(Ω, S, μ), «essSupNorm»(Ω, S, μ)) ⇔ "+
							"    f ∈ null_functions(Ω, S, μ)",
						Derive(func(b *Argument) {
							f := b.FixAs[Fun[A, Complex]]("f")
							b.Show(
								"the essential supremum is zero exactly when it is finite with real value zero",
								BySets(
									measure,
									hilbert_space.SeminormKernelDef.At(space, seminorm),
									lp_space.LInfinityFunctionsDef.At(Ω, S, μ),
									almost_everywhere_function.NullFunctionsDef.At(Ω, S, μ),
									lp_space.EssentialSupZeroIffAE.At(Ω, S, μ, f),
									extended_nonneg_real.OfRealToReal.At(b.TermAs[ExtendedNonnegReal]("essential_sup(Ω, S, μ, f)")),
									extended_nonneg_real.ZeroNotInfinity,
									extended_nonneg_real.ToRealZero))
						}))
					kernel := a.Have(
						"so the kernel is the null functions",
						"seminorm_kernel(linfinity_function_module(Ω, S, μ), «essSupNorm»(Ω, S, μ)) = "+
							"null_functions(Ω, S, μ)",
						BySets(memberwise))
					a.Show(
						"and LInfinityCauchyLimit supplies the limits of its Cauchy sequences",
						By(measure, isSeminorm, kernel, At(LInfinityCauchyLimit, Ω, S, μ)))
				})
		}),
})}

// LInfinityCauchyLimit — a sequence that is Cauchy for the essential-supremum
// seminorm converges in it to an essentially bounded function. Each distance
// between two terms bounds their pointwise difference almost everywhere, and
// these countably many bounds hold together off one null set; there the
// sequence is uniformly Cauchy, so it converges pointwise to a measurable g,
// which is essentially bounded and the limit in the seminorm.
var LInfinityCauchyLimit = lInfinityCauchyLimitThm{family.Add(registry.ProofEntry{
	Name: "LInfinityCauchyLimit",
	Key:  "prop_a248dc4c3266d2d3",
	Build: family.Sections(Statement{
		Binders: "∀Ω:set(A). " +
			"∀S:set(set(A)). " +
			"∀μ:(set(A) → extended_nonneg_real). " +
			"∀f:(num → A → complex).",
		Hypotheses: []string{
			"measure_on(Ω, S, μ)",
			"metric_cauchy(linfinity_function_module(Ω, S, μ).carrier, «dist», f)",
		},
		Conclusion: "∃g:(A → complex). " +
			"    g ∈ linfinity_functions(Ω, S, μ) ∧ " +
			"    real_converges_to(λn:num. «essSupNorm»(Ω, S, μ, λx:A. f(n, x) - g(x)), &0)",
		Abbrev: Abbrev{
			{Name: "dist", Text: "norm_distance(linfinity_function_module(Ω, S, μ), «essSupNorm»(Ω, S, μ))"},
		},
	},
		func(ctx *Script, headline string) *GoalStackNode {
			differenceFormula := ctx.Lemma("∀Ω:set(A). "+
				"∀S:set(set(A)). "+
				"∀μ:((A → bool) → extended_nonneg_real). "+
				"∀f g:(A → complex). "+
				"    linfinity_function_module(Ω, S, μ).add(f, linfinity_function_module(Ω, S, μ).neg(g)) = "+
				"    (λx:A. f(x) - g(x)) ∧ "+
				"    norm_distance(linfinity_function_module(Ω, S, μ), «essSupNorm»(Ω, S, μ), f, g) = "+
				"    «essSupNorm»(Ω, S, μ, λx:A. f(x) - g(x))",
				func(
					a *Argument,
					Ω *Expr[Set[A]],
					S *Expr[Set[Set[A]]],
					μ *Arrow[Set[A], ExtendedNonnegReal],
					f, g *Arrow[A, Complex],
				) {
					difference := a.Have(
						"the module's f + (−g) is the pointwise difference",
						"linfinity_function_module(Ω, S, μ).add(f, linfinity_function_module(Ω, S, μ).neg(g)) = "+
							"λx:A. f(x) - g(x)",
						Funext(),
						Derive(func(b *Argument) {
							b.FixAs[A]("x")
							b.Show(
								"the module's operations are pointwise, and f(x) + (−g(x)) = f(x) − g(x)",
								Simp(
									Fwd(lp_space.LInfinityFunctionModuleDef),
									Fwd(almost_everywhere_function.MeasurableFunctionModuleDef),
									Fwd(complex_field.ComplexRingDef),
									Fwd(module_record.RestrictModuleDef),
									Fwd(module_record.ModAddDef),
									Fwd(module_record.ModNegDef),
									Fwd(function_module.FunAddDef),
									Fwd(function_module.FunNegDef)),
								ByArith())
						}))
					a.Show(
						"so the distance, the seminorm of f + (−g), is the essential supremum of f − g",
						By(
							difference,
							hilbert_space.NormDistanceDef.At(
								a.TermAs[module_record.ModuleOps[Complex, Fun[A, Complex]]]("linfinity_function_module(Ω, S, μ)"),
								a.TermAs[Fun[Fun[A, Complex], Real]]("«essSupNorm»(Ω, S, μ)"),
								f,
								g)))
				})
			distanceBoundAE := ctx.Lemma(Statement{
				Binders: "∀Ω:set(A). " +
					"∀S:set(set(A)). " +
					"∀μ:((A → bool) → extended_nonneg_real). " +
					"∀f g:(A → complex).",
				Hypotheses: []string{
					"measure_on(Ω, S, μ)",
					"f ∈ linfinity_function_module(Ω, S, μ).carrier",
					"g ∈ linfinity_function_module(Ω, S, μ).carrier",
				},
				Conclusion: "measure_ae(Ω, " +
					"    S, " +
					"    μ, " +
					"    λx:A. " +
					"        |f(x) - g(x)| ≤ " +
					"        norm_distance(linfinity_function_module(Ω, S, μ), «essSupNorm»(Ω, S, μ), f, g))",
			},
				func(
					a *Argument,
					Ω *Expr[Set[A]],
					S *Expr[Set[Set[A]]],
					μ *Arrow[Set[A], ExtendedNonnegReal],
					f, g *Arrow[A, Complex],
					measure, inF, inG Fact,
				) {
					sum := a.TermAs[Real](
						"«essSupNorm»(Ω, S, μ, f) + «essSupNorm»(Ω, S, μ, g)")
					finite := a.Have(
						"f and g are essentially bounded",
						"essential_sup(Ω, S, μ, f) ≠ extended_infinity ∧ essential_sup(Ω, S, μ, g) ≠ extended_infinity",
						BySets(inF, inG, lp_space.LInfinityFunctionsDef.At(Ω, S, μ)))
					bounds := a.Have(
						"so |f| and |g| are at most their essential suprema almost everywhere",
						"measure_ae(Ω, S, μ, λx:A. |f(x)| ≤ «essSupNorm»(Ω, S, μ, f) ∧ |g(x)| ≤ «essSupNorm»(Ω, S, μ, g))",
						By(
							measure,
							finite,
							lp_space.EssentialSupBound.At(Ω, S, μ, f),
							lp_space.EssentialSupBound.At(Ω, S, μ, g),
							measure_space.AEConjunction.At(
								Ω,
								S,
								μ,
								a.TermAs[Set[A]]("λx:A. |f(x)| ≤ «essSupNorm»(Ω, S, μ, f)"),
								a.TermAs[Set[A]]("λx:A. |g(x)| ≤ «essSupNorm»(Ω, S, μ, g)"))))
					pointwise := a.Have(
						"wherever both bounds hold, the triangle inequality bounds |f − g| by their sum",
						Statement{
							Binders: "∀x:A.",
							Hypotheses: []string{
								"x ∈ Ω",
								"|f(x)| ≤ «essSupNorm»(Ω, S, μ, f) ∧ |g(x)| ≤ «essSupNorm»(Ω, S, μ, g)",
							},
							Conclusion: "|f(x) - g(x)| ≤ «essSupNorm»(Ω, S, μ, f) + «essSupNorm»(Ω, S, μ, g)",
						},
						Derive(func(b *Argument) {
							x := b.FixAs[A]("x")
							both := b.Assume()
							b.Show(
								"|f(x) − g(x)| = |f(x) + (−g(x))| ≤ |f(x)| + |g(x)|",
								ByArith(
									both,
									complex_field.ComplexSubDef.At(f.Apply(x), g.Apply(x)),
									complex_abs.AbsTriangle.At(f.Apply(x), b.TermAs[Complex]("-g(x)")),
									complex_abs.AbsNeg.At(g.Apply(x))))
						}))
					difference := a.Have(
						"so |f − g| is at most the sum of the two essential suprema almost everywhere",
						"measure_ae(Ω, S, μ, λx:A. |f(x) - g(x)| ≤ «essSupNorm»(Ω, S, μ, f) + «essSupNorm»(Ω, S, μ, g))",
						By(
							bounds,
							pointwise,
							measure_space.AEMono.At(
								Ω,
								S,
								μ,
								a.TermAs[Set[A]](
									"λx:A. |f(x)| ≤ «essSupNorm»(Ω, S, μ, f) ∧ |g(x)| ≤ «essSupNorm»(Ω, S, μ, g)"),
								a.TermAs[Set[A]](
									"λx:A. |f(x) - g(x)| ≤ «essSupNorm»(Ω, S, μ, f) + «essSupNorm»(Ω, S, μ, g)"))))
					finiteDifference := a.Have(
						"and its essential supremum, at most that nonnegative sum, is finite",
						"essential_sup(Ω, S, μ, λx:A. f(x) - g(x)) ≠ extended_infinity",
						ByArith(
							difference,
							extended_nonneg_real.ToRealNonneg.At(a.TermAs[ExtendedNonnegReal]("essential_sup(Ω, S, μ, f)")),
							extended_nonneg_real.ToRealNonneg.At(a.TermAs[ExtendedNonnegReal]("essential_sup(Ω, S, μ, g)")),
							lp_space.EssentialSupLeast.At(Ω, S, μ, a.TermAs[Fun[A, Complex]]("λx:A. f(x) - g(x)"), sum),
							extended_nonneg_real.LeOfRealFinite.At(
								a.TermAs[ExtendedNonnegReal]("essential_sup(Ω, S, μ, λx:A. f(x) - g(x))"),
								sum)))
					distance := a.Have(
						"read the distance as the seminorm of the difference",
						"norm_distance(linfinity_function_module(Ω, S, μ), «essSupNorm»(Ω, S, μ), f, g) = "+
							"«essSupNorm»(Ω, S, μ, λx:A. f(x) - g(x))",
						By(At(differenceFormula, Ω, S, μ, f, g)))
					a.Show(
						"the finite essential supremum of the difference bounds it almost everywhere",
						distance.Rw(),
						By(
							measure,
							finiteDifference,
							lp_space.EssentialSupBound.At(Ω, S, μ, a.TermAs[Fun[A, Complex]]("λx:A. f(x) - g(x)"))))
				})
			complexTailBound := ctx.Lemma(Statement{
				Binders: "∀s:(num → complex). ∀z c:complex. ∀N:num. ∀C:real.",
				Hypotheses: []string{
					"s ⟶ z",
					"∀n:num. N ≤ n ⇒ |c - s(n)| ≤ C",
				},
				Conclusion: "|c - z| ≤ C",
			},
				func(
					a *Argument,
					s *Arrow[Nat, Complex],
					z, c *Expr[Complex],
					N *Expr[Nat],
					C *Expr[Real],
					limit, tail Fact,
				) {
					differences := a.Have(
						"c − s(n) tends to c − z",
						"(λn:num. c - s(n)) ⟶ c - z",
						By(
							limit,
							complex_topology.LimitConst,
							complex_topology.LimitSub.At(a.TermAs[Fun[Nat, Complex]]("λn:num. c"), s, c, z)))
					moduli := a.Have(
						"so their moduli tend to |c − z|",
						"(λn:num. |c - s(n)|) ⟶ |c - z|",
						By(
							differences,
							complex_topology.LimitAbs.At(
								a.TermAs[Fun[Nat, Complex]]("λn:num. c - s(n)"),
								a.TermAs[Complex]("c - z"))))
					a.Show(
						"a limit of moduli eventually at most C is at most C",
						By(
							tail,
							moduli,
							real_sequences.LimitConst,
							real_sequences.LimitLessEq.At(
								a.TermAs[Fun[Nat, Real]]("λn:num. |c - s(n)|"),
								a.TermAs[Fun[Nat, Real]]("λn:num. C"),
								a.TermAs[Real]("|c - z|"),
								C,
								N)))
				})
			return ctx.Theorem(headline,
				func(
					a *Argument,
					Ω *Expr[Set[A]],
					S *Expr[Set[Set[A]]],
					μ *Arrow[Set[A], ExtendedNonnegReal],
					measure Fact,
					f *Arrow2[Nat, A, Complex],
					cauchy Fact,
				) {
					cauchyDefinition := complete_metric.MetricCauchyDef.At(
						a.TermAs[Set[Fun[A, Complex]]]("linfinity_function_module(Ω, S, μ).carrier"),
						a.TermAs[Fun2[Fun[A, Complex], Fun[A, Complex], Real]]("«dist»"),
						f)
					sigma := measure_space.MeasureSigmaAlgebra.Read(measure)
					inCarrier := a.Have(
						"every term is essentially bounded",
						"∀n:num. f(n) ∈ linfinity_function_module(Ω, S, μ).carrier",
						By(cauchy, cauchyDefinition))
					cauchyDistances := a.Have(
						"and for every ε > 0, beyond some K any two terms lie within ε in the seminorm",
						"∀ε:real. &0 < ε ⇒ ∃K:num. ∀n m:num. K ≤ n ∧ K ≤ m ⇒ «dist»(f(n), f(m)) < ε",
						By(cauchy, cauchyDefinition))
					pairwiseAE := a.Have(
						"each pairwise distance bounds the pointwise difference of the two terms almost everywhere",
						"∀n m:num. measure_ae(Ω, S, μ, λx:A. |f(n, x) - f(m, x)| ≤ «dist»(f(n), f(m)))",
						Derive(func(b *Argument) {
							n := b.FixAs[Nat]("n")
							m := b.FixAs[Nat]("m")
							b.Show(
								"both terms lie in the L∞ carrier, where a distance bounds the difference almost everywhere",
								By(
									measure,
									inCarrier.At(n),
									inCarrier.At(m),
									At(distanceBoundAE, Ω, S, μ, b.TermAs[Fun[A, Complex]]("f(n)"), b.TermAs[Fun[A, Complex]]("f(m)"))))
						}))
					eachAE := a.Have(
						"for each n, its bounds against every m hold together almost everywhere, a countable intersection",
						"∀n:num. measure_ae(Ω, S, μ, λx:A. ∀m:num. |f(n, x) - f(m, x)| ≤ «dist»(f(n), f(m)))",
						Derive(func(b *Argument) {
							n := b.FixAs[Nat]("n")
							b.Show(
								"countably many almost-everywhere bounds hold together almost everywhere",
								By(
									measure,
									pairwiseAE.At(n),
									measure_space.AECountable.At(
										Ω,
										S,
										μ,
										b.TermAs[Fun2[Nat, A, Bool]]("λm:num. λx:A. |f(n, x) - f(m, x)| ≤ «dist»(f(n), f(m))"))))
						}))
					allAE := a.Have(
						"so all the pairwise bounds hold together almost everywhere, a countable intersection over n",
						"measure_ae(Ω, S, μ, λx:A. ∀n m:num. |f(n, x) - f(m, x)| ≤ «dist»(f(n), f(m)))",
						By(
							measure,
							eachAE,
							measure_space.AECountable.At(
								Ω,
								S,
								μ,
								a.TermAs[Fun2[Nat, A, Bool]](
									"λn:num. λx:A. ∀m:num. |f(n, x) - f(m, x)| ≤ «dist»(f(n), f(m))"))))
					N, null := a.ObtainAs[Set[A]](
						"so the points of Ω where some pairwise bound fails lie in a null set N",
						"∃N:set(A). "+
							"    N ∈ S ∧ "+
							"    μ(N) = extended_of_real(&0) ∧ "+
							"    {x:A | x ∈ Ω ∧ ¬∀n m:num. |f(n, x) - f(m, x)| ≤ «dist»(f(n), f(m))} ⊆ N",
						By(
							allAE,
							measure_space.AlmostEverywhereDef.At(
								Ω,
								S,
								μ,
								a.TermAs[Set[A]]("λx:A. ∀n m:num. |f(n, x) - f(m, x)| ≤ «dist»(f(n), f(m))")),
							measure_space.NullSetDef.At(
								Ω,
								S,
								μ,
								a.TermAs[Set[A]]("{x:A | x ∈ Ω ∧ ¬∀n m:num. |f(n, x) - f(m, x)| ≤ «dist»(f(n), f(m))}"))))
					offN := a.Have(
						"off N, every pairwise bound holds at every point of Ω",
						"∀x:A. x ∈ Ω ∧ x ∉ N ⇒ ∀n m:num. |f(n, x) - f(m, x)| ≤ «dist»(f(n), f(m))",
						Derive(func(b *Argument) {
							b.FixAs[A]("x")
							outside := b.Assume()
							b.Show(
								"a point of Ω where some bound fails lies in N",
								BySets(null, outside))
						}))
					converges := a.Have(
						"off N the values at each point form a Cauchy sequence, which converges",
						"∀x:A. x ∈ Ω ∧ x ∉ N ⇒ ∃z:complex. (λn:num. f(n, x)) ⟶ z",
						Derive(func(b *Argument) {
							x := b.FixAs[A]("x")
							outside := b.Assume()
							values := b.Have(
								"the values f(n, x) form a Cauchy sequence",
								"∀ε:real. &0 < ε ⇒ ∃K:num. ∀n m:num. K ≤ n ∧ K ≤ m ⇒ |f(n, x) - f(m, x)| < ε",
								Derive(func(c *Argument) {
									ε := c.FixAs[Real]("ε")
									positive := c.Assume()
									K, near := c.ObtainAs[Nat](
										"the Cauchy property gives K beyond which any two terms lie within ε",
										"∃K:num. ∀n m:num. K ≤ n ∧ K ≤ m ⇒ «dist»(f(n), f(m)) < ε",
										By(positive, cauchyDistances.At(ε)))
									c.Take(K)
									n := c.FixAs[Nat]("n")
									m := c.FixAs[Nat]("m")
									beyond := c.Assume()
									c.Show(
										"their values at x differ by at most their distance, which is below ε",
										ByArith(near.At(n, m), offN.At(x, n, m), outside, beyond))
								}))
							b.Show(
								"a Cauchy sequence of complex numbers converges",
								By(values, complex_topology.CauchyIffConvergent.At(b.TermAs[Fun[Nat, Complex]]("λn:num. f(n, x)"))))
						}))
					measurableTerms := a.Have(
						"every term is measurable",
						"∀n:num. complex_measurable(Ω, S, f(n))",
						Derive(func(b *Argument) {
							n := b.FixAs[Nat]("n")
							b.Show(
								"an essentially bounded function is measurable",
								BySets(
									inCarrier.At(n),
									lp_space.LInfinityFunctionsDef.At(Ω, S, μ),
									almost_everywhere_function.MeasurableFunctionsDef.At(Ω, S)))
						}))
					g, limit := a.ObtainAs[Fun[A, Complex]](
						"off the null set the sequence converges to a measurable g vanishing off Ω",
						"∃g:(A → complex). "+
							"    complex_measurable(Ω, S, g) ∧ "+
							"    (∀x:A. x ∉ Ω ⇒ g(x) = &0) ∧ "+
							"    (∀x:A. x ∈ Ω ∧ x ∉ N ⇒ (λn:num. f(n, x)) ⟶ g(x))",
						By(
							sigma,
							null,
							measurableTerms,
							converges,
							complex_measure_integral.ComplexMeasurableLimitOffNull.At(Ω, N, S, f)))
					offNullAE := a.Have(
						"almost every point lies off N",
						"measure_ae(Ω, S, μ, λx:A. x ∉ N)",
						By(null, measure_space.AEOffNullSet.At(Ω, S, μ, N)))
					uniform := a.Have(
						"for every ε > 0, beyond some K every term lies within ε of g almost everywhere",
						"∀ε:real. &0 < ε ⇒ ∃K:num. ∀n:num. K ≤ n ⇒ measure_ae(Ω, S, μ, λx:A. |f(n, x) - g(x)| ≤ ε)",
						Derive(func(b *Argument) {
							ε := b.FixAs[Real]("ε")
							positive := b.Assume()
							K, near := b.ObtainAs[Nat](
								"take K from the Cauchy property for this ε",
								"∃K:num. ∀n m:num. K ≤ n ∧ K ≤ m ⇒ «dist»(f(n), f(m)) < ε",
								By(positive, cauchyDistances.At(ε)))
							b.Take(K)
							n := b.FixAs[Nat]("n")
							beyondN := b.Assume()
							pointwise := b.Have(
								"off N, f(n, x) lies within ε of the limit g(x)",
								"∀x:A. x ∈ Ω ∧ x ∉ N ⇒ |f(n, x) - g(x)| ≤ ε",
								Derive(func(c *Argument) {
									x := c.FixAs[A]("x")
									outside := c.Assume()
									tail := c.Have(
										"every later value f(m, x) lies within ε of f(n, x)",
										"∀m:num. K ≤ m ⇒ |f(n, x) - f(m, x)| ≤ ε",
										Derive(func(d *Argument) {
											m := d.FixAs[Nat]("m")
											beyondM := d.Assume()
											d.Show(
												"the values differ by at most the distance of the terms, below ε",
												ByArith(near.At(n, m), offN.At(x, n, m), outside, beyondN, beyondM))
										}))
									values := c.Have(
										"the values at x converge to g(x)",
										"(λm:num. f(m, x)) ⟶ g(x)",
										By(limit, outside))
									c.Show(
										"so does their limit g(x)",
										By(
											values,
											tail,
											At(
												complexTailBound,
												c.TermAs[Fun[Nat, Complex]]("λm:num. f(m, x)"),
												c.TermAs[Complex]("g(x)"),
												f.Apply(n, x),
												K,
												ε)))
								}))
							b.Show(
								"and N is null, so the bound holds almost everywhere",
								By(
									offNullAE,
									pointwise,
									measure_space.AEMono.At(
										Ω,
										S,
										μ,
										b.TermAs[Set[A]]("λx:A. x ∉ N"),
										b.TermAs[Set[A]]("λx:A. |f(n, x) - g(x)| ≤ ε"))))
						}))
					K, nearOne := a.ObtainAs[Nat](
						"in particular, beyond some K every term lies within 1 of g almost everywhere",
						"∃K:num. ∀n:num. K ≤ n ⇒ measure_ae(Ω, S, μ, λx:A. |f(n, x) - g(x)| ≤ &1)",
						ByArith(uniform.At(a.TermAs[Real]("&1"))))
					fK := a.TermAs[Fun[A, Complex]]("f(K)")
					boundK := a.TermAs[Real]("«essSupNorm»(Ω, S, μ, f(K)) + &1")
					withinOne := a.Have(
						"the Kth term lies within 1 of g almost everywhere",
						"measure_ae(Ω, S, μ, λx:A. |f(K, x) - g(x)| ≤ &1)",
						ByArith(nearOne.At(K)))
					finiteK := a.Have(
						"the Kth term has a finite essential supremum",
						"essential_sup(Ω, S, μ, f(K)) ≠ extended_infinity",
						BySets(inCarrier.At(K), lp_space.LInfinityFunctionsDef.At(Ω, S, μ)))
					belowK := a.Have(
						"so |f(K)| is at most its essential supremum almost everywhere",
						"measure_ae(Ω, S, μ, λx:A. |f(K, x)| ≤ «essSupNorm»(Ω, S, μ, f(K)))",
						By(measure, finiteK, lp_space.EssentialSupBound.At(Ω, S, μ, fK)))
					bothAE := a.Have(
						"the two bounds hold together almost everywhere",
						"measure_ae(Ω, S, μ, λx:A. |f(K, x)| ≤ «essSupNorm»(Ω, S, μ, f(K)) ∧ |f(K, x) - g(x)| ≤ &1)",
						By(
							measure,
							belowK,
							withinOne,
							measure_space.AEConjunction.At(
								Ω,
								S,
								μ,
								a.TermAs[Set[A]]("λx:A. |f(K, x)| ≤ «essSupNorm»(Ω, S, μ, f(K))"),
								a.TermAs[Set[A]]("λx:A. |f(K, x) - g(x)| ≤ &1"))))
					gBound := a.Have(
						"where both hold, |g(x)| exceeds |f(K, x)| by at most 1",
						Statement{
							Binders: "∀x:A.",
							Hypotheses: []string{
								"x ∈ Ω",
								"|f(K, x)| ≤ «essSupNorm»(Ω, S, μ, f(K)) ∧ |f(K, x) - g(x)| ≤ &1",
							},
							Conclusion: "|g(x)| ≤ «essSupNorm»(Ω, S, μ, f(K)) + &1",
						},
						Derive(func(b *Argument) {
							x := b.FixAs[A]("x")
							both := b.Assume()
							gx := b.TermAs[Complex]("g(x)")
							fKx := f.Apply(K, x)
							b.Show(
								"|g(x)| − |f(K, x)| ≤ |g(x) − f(K, x)| = |f(K, x) − g(x)| ≤ 1",
								ByArith(
									both,
									complex_abs.AbsTriangleReverse.At(gx, fKx),
									complex_abs.AbsSubComm.At(gx, fKx),
									real_sgn_abs.AbsDominates.At(b.TermAs[Real]("|g(x)| - |f(K, x)|"))))
						}))
					gAE := a.Have(
						"so |g| is at most the essential supremum of f(K) plus 1 almost everywhere",
						"measure_ae(Ω, S, μ, λx:A. |g(x)| ≤ «essSupNorm»(Ω, S, μ, f(K)) + &1)",
						By(
							bothAE,
							gBound,
							measure_space.AEMono.At(
								Ω,
								S,
								μ,
								a.TermAs[Set[A]](
									"λx:A. |f(K, x)| ≤ «essSupNorm»(Ω, S, μ, f(K)) ∧ |f(K, x) - g(x)| ≤ &1"),
								a.TermAs[Set[A]]("λx:A. |g(x)| ≤ «essSupNorm»(Ω, S, μ, f(K)) + &1"))))
					boundNonneg := a.Have(
						"that bound is nonnegative",
						"&0 ≤ «essSupNorm»(Ω, S, μ, f(K)) + &1",
						ByArith(
							extended_nonneg_real.ToRealNonneg.At(a.TermAs[ExtendedNonnegReal]("essential_sup(Ω, S, μ, f(K))"))))
					gFinite := a.Have(
						"so g has a finite essential supremum",
						"essential_sup(Ω, S, μ, g) ≠ extended_infinity",
						By(
							boundNonneg,
							gAE,
							lp_space.EssentialSupLeast.At(Ω, S, μ, g, boundK),
							extended_nonneg_real.LeOfRealFinite.At(
								a.TermAs[ExtendedNonnegReal]("essential_sup(Ω, S, μ, g)"), boundK)))
					gBounded := a.Have(
						"and g, measurable and vanishing off Ω, is essentially bounded",
						"g ∈ linfinity_functions(Ω, S, μ)",
						BySets(
							limit,
							gFinite,
							lp_space.LInfinityFunctionsDef.At(Ω, S, μ),
							almost_everywhere_function.MeasurableFunctionsDef.At(Ω, S)))
					converge := a.Have(
						"the essential suprema of f(n) − g tend to 0",
						"real_converges_to(λn:num. «essSupNorm»(Ω, S, μ, λx:A. f(n, x) - g(x)), &0)",
						Unfold(real_sequences.RealConvergesToDef),
						Derive(func(b *Argument) {
							b.FixAs[Real]("ε")
							positive := b.Assume()
							half := b.Have(
								"ε/2 is positive",
								"&0 < ε / &2",
								ByArith(positive))
							L, near := b.ObtainAs[Nat](
								"beyond some L every term lies within ε/2 of g almost everywhere",
								"∃L:num. ∀n:num. L ≤ n ⇒ measure_ae(Ω, S, μ, λx:A. |f(n, x) - g(x)| ≤ ε / &2)",
								By(half, uniform.At(b.TermAs[Real]("ε / &2"))))
							b.Take(L)
							n := b.FixAs[Nat]("n")
							beyond := b.Assume()
							difference := b.TermAs[Fun[A, Complex]]("λx:A. f(n, x) - g(x)")
							supremum := b.TermAs[ExtendedNonnegReal]("essential_sup(Ω, S, μ, λx:A. f(n, x) - g(x))")
							halfε := b.TermAs[Real]("ε / &2")
							small := b.Have(
								"so the essential supremum of f(n) − g is at most ε/2",
								"«essSupNorm»(Ω, S, μ, λx:A. f(n, x) - g(x)) ≤ ε / &2",
								ByArith(
									near.At(n),
									half,
									beyond,
									lp_space.EssentialSupLeast.At(Ω, S, μ, difference, halfε),
									extended_nonneg_real.LeOfRealFinite.At(supremum, halfε)))
							b.Show(
								"which, being nonnegative, lies within ε of 0",
								ByArith(
									positive,
									small,
									extended_nonneg_real.ToRealNonneg.At(supremum),
									real_sgn_abs.AbsFixedIffNonneg.At(
										b.TermAs[Real]("«essSupNorm»(Ω, S, μ, λx:A. f(n, x) - g(x)) - &0"))))
						}))
					a.Take(g)
					a.Show(
						"g is essentially bounded and the limit of the sequence in the seminorm",
						By(gBounded, converge))
				})
		}),
})}
