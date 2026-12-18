package complex_measure_integral

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_abs"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_field"
	"github.com/euc-ai/xugo/library/proofs/complex/unordered_sum"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/measure/measurable_function"
	"github.com/euc-ai/xugo/library/proofs/measure/measure_integral"
	"github.com/euc-ai/xugo/library/proofs/measure/measure_space"
	"github.com/euc-ai/xugo/library/proofs/measure/nonneg_integral"
	"github.com/euc-ai/xugo/library/proofs/real/extended_nonneg_real"
	"github.com/euc-ai/xugo/library/proofs/real/real_sequences"
	"github.com/euc-ai/xugo/library/proofs/real/real_sgn_abs"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinal"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// RealIntegralFiniteSum — the integral of a finite sum of integrable real
// functions is the sum of their integrals. By induction on the finite index
// set: the empty sum is the zero function, and adjoining one more function
// adds its integral by the additivity of the integral.
var RealIntegralFiniteSum = realIntegralFiniteSumThm{family.Add(registry.ProofEntry{
	Name: "RealIntegralFiniteSum",
	Key:  "prop_9b44514cd413702d",
	Build: family.Theorem(Statement{
		Binders: "∀Ω:set(A). " +
			"∀S:set(set(A)). " +
			"∀μ:(set(A) → extended_nonneg_real). " +
			"∀F:set(B). " +
			"∀u:(B → A → real).",
		Hypotheses: []string{
			"measure_on(Ω, S, μ)",
			"finite(F)",
			"∀i:B. i ∈ F ⇒ real_integrable(Ω, S, μ, u(i))",
		},
		Conclusion: "real_integrable(Ω, S, μ, λx:A. Σ_{i∈F} u(i, x)) ∧ " +
			"measure_integral(Ω, S, μ, λx:A. Σ_{i∈F} u(i, x)) = Σ_{i∈F} measure_integral(Ω, S, μ, u(i))",
	}, func(
		a *Argument,
		Ω *Expr[Set[A]],
		S *Expr[Set[Set[A]]],
		μ *Arrow[Set[A], ExtendedNonnegReal],
		measure Fact,
		F *Expr[Set[B]],
		finite Fact,
	) {
		a.Show(
			"the sums over every finite index set integrate term by term, F among them",
			ByInduction(finite_set.FiniteInductFresh, finite,
				Case(
					"the empty sums are the zero function, whose integral is 0",
					Derive(func(b *Argument) {
						b.FixAs[Fun2[B, A, Real]]("u")
						b.Assume()
						b.Show(
							"the zero function is measurable, and its modulus has the finite integral 0",
							Simp(Fwd(real_sum.Clauses)),
							By(
								Normalized,
								measure,
								measure_space.MeasureSigmaAlgebra,
								measurable_function.RealMeasurableConst.At(Ω, S, b.TermAs[Real]("&0")),
								real_sgn_abs.AbsOfZero,
								nonneg_integral.NonnegIntegralZero.At(Ω, S, μ),
								extended_nonneg_real.OfRealNotInfinity,
								measure_integral.RealIntegrableDef.At(Ω, S, μ, b.TermAs[Fun[A, Real]]("λx:A. &0")),
								measure_integral.IntegralZero.At(Ω, S, μ)))
					})),
				Case(
					"adjoining a function to the index set adds its integral",
					Derive(func(b *Argument) {
						x := b.FixAs[B]("x")
						b.FixAs[Set[B]]("s")
						step := b.Conjuncts(
							b.Assume(),
							"the sums over s integrate term by term",
							"x is not in s",
							"s is finite")
						b.FixAs[Fun2[B, A, Real]]("u")
						integrable := b.Assume()
						rest := b.Have(
							"so the sum over s integrates term by term",
							"real_integrable(Ω, S, μ, λy:A. Σ_{i∈s} u(i, y)) ∧ "+
								"measure_integral(Ω, S, μ, λy:A. Σ_{i∈s} u(i, y)) = Σ_{i∈s} measure_integral(Ω, S, μ, u(i))",
							By(
								step[0],
								b.Have(
									"the functions indexed by s are integrable",
									"∀i:B. i ∈ s ⇒ real_integrable(Ω, S, μ, u(i))",
									BySets(integrable))))
						split := b.Have(
							"at every point the sum over insert(x, s) splits off its term at x",
							"∀y:A. Σ_{i∈insert(x, s)} u(i, y) = u(x, y) + Σ_{i∈s} u(i, y)",
							By(step[2], step[1], real_sum.Clauses))
						first := b.TermAs[Fun[A, Real]]("u(x)")
						others := b.TermAs[Fun[A, Real]]("λy:A. Σ_{i∈s} u(i, y)")
						b.Show(
							"the integral of the term at x adds to the integrals over s",
							Simp(Fwd(real_sum.Clauses)),
							By(
								split,
								rest,
								integrable.At(x),
								measure,
								set_basic.InInsert,
								measure_integral.IntegrableAdd.At(Ω, S, μ, first, others),
								measure_integral.IntegralAdd.At(Ω, S, μ, first, others)))
					}))))
	}),
})}

// ComplexIntegralFiniteSum — the integral of a finite sum of integrable
// complex functions is the sum of their integrals. By induction on the
// finite index set: the empty sum is the zero function, the complex image of
// the real zero, and adjoining one more function adds its integral by the
// additivity of the integral.
var ComplexIntegralFiniteSum = complexIntegralFiniteSumThm{family.Add(registry.ProofEntry{
	Name: "ComplexIntegralFiniteSum",
	Key:  "prop_b2f5725c2250167e",
	Build: family.Theorem(Statement{
		Binders: "∀Ω:set(A). " +
			"∀S:set(set(A)). " +
			"∀μ:(set(A) → extended_nonneg_real). " +
			"∀F:set(B). " +
			"∀f:(B → A → complex).",
		Hypotheses: []string{
			"measure_on(Ω, S, μ)",
			"finite(F)",
			"∀i:B. i ∈ F ⇒ complex_integrable(Ω, S, μ, f(i))",
		},
		Conclusion: "complex_integrable(Ω, " +
			"    S, " +
			"    μ, " +
			"    λx:A. module_sum(complex_add, complex_of_real(&0), F, λi:B. f(i, x))) ∧ " +
			"complex_measure_integral(Ω, " +
			"    S, " +
			"    μ, " +
			"    λx:A. module_sum(complex_add, complex_of_real(&0), F, λi:B. f(i, x))) = " +
			"module_sum(complex_add, complex_of_real(&0), F, λi:B. complex_measure_integral(Ω, S, μ, f(i)))",
	}, func(
		a *Argument,
		Ω *Expr[Set[A]],
		S *Expr[Set[Set[A]]],
		μ *Arrow[Set[A], ExtendedNonnegReal],
		measure Fact,
		F *Expr[Set[B]],
		finite Fact,
	) {
		sigma := a.Have(
			"S is a σ-algebra on Ω",
			"sigma_algebra_on(Ω, S)",
			By(measure, measure_space.MeasureSigmaAlgebra))
		additive := comm_ring.AddMonoidOn.Read(complex_field.CommRingOn)
		a.Show(
			"the sums over every finite index set integrate term by term, F among them",
			ByInduction(finite_set.FiniteInductFresh, finite,
				Case(
					"the empty sums are the zero function, whose integral is 0",
					Derive(func(b *Argument) {
						b.FixAs[Fun2[B, A, Complex]]("f")
						b.Assume()
						zero := b.TermAs[Fun[A, Real]]("λx:A. &0")
						b.Show(
							"the complex zero function is the real one, integrable with integral 0",
							Simp(Fwd(finite_sum.ModuleSumEmpty)),
							By(
								sigma,
								b.Have(
									"the real zero function is measurable, and its modulus has the finite integral 0",
									"real_integrable(Ω, S, μ, λx:A. &0)",
									By(
										Normalized,
										sigma,
										measurable_function.RealMeasurableConst.At(Ω, S, b.TermAs[Real]("&0")),
										real_sgn_abs.AbsOfZero,
										nonneg_integral.NonnegIntegralZero.At(Ω, S, μ),
										extended_nonneg_real.OfRealNotInfinity,
										measure_integral.RealIntegrableDef.At(Ω, S, μ, zero))),
								ComplexRealEmbedding.At(Ω, S, μ, zero),
								measure_integral.IntegralZero.At(Ω, S, μ)))
					})),
				Case(
					"adjoining a function to the index set adds its integral",
					Derive(func(b *Argument) {
						x := b.FixAs[B]("x")
						s := b.FixAs[Set[B]]("s")
						step := b.Conjuncts(
							b.Assume(),
							"the sums over s integrate term by term",
							"x is not in s",
							"s is finite")
						b.FixAs[Fun2[B, A, Complex]]("f")
						integrable := b.Assume()
						rest := b.Have(
							"so the sum over s integrates term by term",
							"complex_integrable(Ω, "+
								"    S, "+
								"    μ, "+
								"    λy:A. module_sum(complex_add, complex_of_real(&0), s, λi:B. f(i, y))) ∧ "+
								"complex_measure_integral(Ω, "+
								"    S, "+
								"    μ, "+
								"    λy:A. module_sum(complex_add, complex_of_real(&0), s, λi:B. f(i, y))) = "+
								"module_sum(complex_add, complex_of_real(&0), s, λi:B. complex_measure_integral(Ω, S, μ, f(i)))",
							By(
								step[0],
								b.Have(
									"the functions indexed by s are integrable",
									"∀i:B. i ∈ s ⇒ complex_integrable(Ω, S, μ, f(i))",
									BySets(integrable))))
						split := b.Have(
							"at every point the sum over insert(x, s) splits off its term at x",
							"∀y:A. "+
								"    module_sum(complex_add, complex_of_real(&0), insert(x, s), λi:B. f(i, y)) = "+
								"    f(x, y) + module_sum(complex_add, complex_of_real(&0), s, λi:B. f(i, y))",
							Derive(func(c *Argument) {
								c.FixAs[A]("y")
								c.Show(
									"the sum over insert(x, s) splits off its term at x",
									By(
										step[2],
										step[1],
										finite_sum.ModuleSumInsert.Read(additive).At(
											s,
											x,
											c.TermAs[Fun[B, Complex]]("λi:B. f(i, y)")),
										set_basic.InUniv))
							}))
						b.Show(
							"the integral of the term at x adds to the integrals over s",
							By(
								step[2],
								step[1],
								split,
								integrable.At(x),
								rest,
								measure,
								set_basic.InInsert,
								ComplexIntegralAdd.At(
									Ω,
									S,
									μ,
									b.TermAs[Fun[A, Complex]]("f(x)"),
									b.TermAs[Fun[A, Complex]](
										"λy:A. module_sum(complex_add, complex_of_real(&0), s, λi:B. f(i, y))")),
								finite_sum.ModuleSumInsert.Read(additive).At(
									s,
									x,
									b.TermAs[Fun[B, Complex]]("λi:B. complex_measure_integral(Ω, S, μ, f(i))")),
								set_basic.InUniv))
					}))))
	}),
})}

// UnorderedSumIntegral — a family of integrable complex functions over a
// countable index set J may be summed and integrated in either order when an
// integrable g dominates every finite partial sum of their moduli: at each
// point the family is absolutely summable, the sum is integrable, and its
// integral is the unordered sum of the integrals. A sequence e runs through J;
// along the finite initial parts I(k) of J it enumerates, the partial sums
// converge pointwise to the sum and stay below g, so dominated convergence
// carries their integrals, the partial sums of the integrals, to the integral
// of the sum. The integrals are themselves absolutely summable, their moduli
// summing below the integral of g, and their partial sums along I(k) converge
// to their unordered sum, which is therefore the integral of the sum.
var UnorderedSumIntegral = unorderedSumIntegralThm{family.Add(registry.ProofEntry{
	Name: "UnorderedSumIntegral",
	Key:  "prop_b7a1ee16e874efb7",
	Build: family.Sections(Statement{
		Binders: "∀Ω:set(A). " +
			"∀S:set(set(A)). " +
			"∀μ:(set(A) → extended_nonneg_real). " +
			"∀J:set(B). " +
			"∀f:(B → A → complex). " +
			"∀g:(A → real).",
		Hypotheses: []string{
			"measure_on(Ω, S, μ)",
			"countable(J)",
			"∀i:B. i ∈ J ⇒ complex_integrable(Ω, S, μ, f(i))",
			"real_integrable(Ω, S, μ, g)",
			"∀F:set(B). ∀x:A. finite(F) ∧ F ⊆ J ∧ x ∈ Ω ⇒ Σ_{i∈F} |f(i, x)| ≤ g(x)",
		},
		Conclusion: "complex_integrable(Ω, S, μ, «sum») ∧ " +
			"unordered_complex_sums(J, «integrals», complex_measure_integral(Ω, S, μ, «sum»))",
		Abbrev: Abbrev{
			{Name: "sum", Text: "λx:A. unordered_complex_sum(J, λi:B. f(i, x))"},
			{Name: "integrals", Text: "λi:B. complex_measure_integral(Ω, S, μ, f(i))"},
			{Name: "partial", Text: "λE:set(B). λx:A. " +
				"    module_sum(complex_add, complex_of_real(&0), E, λi:B. f(i, x))"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		segments := ctx.Lemma(Statement{
			Binders:    "∀J:set(B). ∀e:(num → B). ∀k:num.",
			Conclusion: "finite(«initial»(k)) ∧ «initial»(k) ⊆ J",
			Abbrev: Abbrev{
				{Name: "initial", Text: "λk:num. {i:B | i ∈ J ∧ ∃m:num. m < k ∧ e(m) = i}"},
			},
		}, func(arg *Argument, J *Expr[Set[B]], e *Arrow[Nat, B], k *Expr[Nat]) {
			arg.Show(
				"the initial part of length k lies in the image of the first k indices, and in J",
				SplitConj(
					Case(
						"it is finite",
						By(
							arg.Have(
								"it lies in the image of the first k indices",
								"«initial»(k) ⊆ image(e, {m:num | m < k})",
								BySets()),
							finite_set.FiniteSubset.At(
								arg.TermAs[Set[B]]("«initial»(k)"),
								arg.TermAs[Set[B]]("image(e, {m:num | m < k})")),
							finite_set.FiniteImage.At(e, arg.TermAs[Set[Nat]]("{m:num | m < k}")),
							num_segment.FiniteBelowStrict.At(k))),
					Case(
						"it lies in J",
						BySets())))
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			Ω *Expr[Set[A]],
			S *Expr[Set[Set[A]]],
			μ *Arrow[Set[A], ExtendedNonnegReal],
			J *Expr[Set[B]],
			f *Arrow2[B, A, Complex],
			g *Arrow[A, Real],
			measure, countable, integrable, dominator, dominated Fact,
		) {
			integrals := a.TermAs[Fun[B, Complex]]("«integrals»")
			sum := a.TermAs[Fun[A, Complex]]("«sum»")
			e, enumerated := a.ObtainAs[Fun[Nat, B]](
				"J is countable, so some sequence e runs through it",
				"∃e:num → B. J ⊆ image(e, 𝕌)",
				By(countable, cardinal.CountableCover))
			_, initial := a.LetAs[Fun2[Nat, B, Bool]]("I", "λk:num. {i:B | i ∈ J ∧ ∃m:num. m < k ∧ e(m) = i}")
			parts := a.Have(
				"each I(k) is a finite part of J",
				"∀k:num. finite(I(k)) ∧ I(k) ⊆ J",
				Derive(func(b *Argument) {
					k := b.FixAs[Nat]("k")
					b.Show(
						"I(k) is the initial part of length k",
						initial.Rw(),
						By(At(segments, J, e, k)))
				}))
			pointwise := a.Have(
				"at each point of Ω the family is absolutely summable, its sum of modulus at most g",
				"∀x:A. x ∈ Ω ⇒ unordered_complex_sums(J, λi:B. f(i, x), «sum»(x)) ∧ |«sum»(x)| ≤ g(x)",
				Derive(func(b *Argument) {
					x := b.FixAs[A]("x")
					inΩ := b.Assume()
					b.Show(
						"the finite sums of moduli at x stay below g(x)",
						By(
							dominated,
							inΩ,
							unordered_sum.SumAbsolute.At(J, b.TermAs[Fun[B, Complex]]("λi:B. f(i, x)"), g.Apply(x))))
				}))
			partials := a.Have(
				"each partial sum over I(k) is integrable, its integral the partial sum of the integrals",
				"∀k:num. "+
					"    complex_integrable(Ω, S, μ, «partial»(I(k))) ∧ "+
					"    complex_measure_integral(Ω, S, μ, «partial»(I(k))) = "+
					"    module_sum(complex_add, complex_of_real(&0), I(k), «integrals»)",
				Derive(func(b *Argument) {
					b.FixAs[Nat]("k")
					b.Show(
						"the integral of a finite sum is the sum of the integrals",
						By(
							integrable,
							parts.At(b.Term("k")),
							measure,
							ComplexIntegralFiniteSum.At(Ω, S, μ, b.TermAs[Set[B]]("I(k)"), f),
							set_basic.SubsetDef))
				}))
			bounded := a.Have(
				"each partial sum stays below g on Ω",
				"∀k:num. ∀x:A. x ∈ Ω ⇒ |«partial»(I(k), x)| ≤ g(x)",
				Derive(func(b *Argument) {
					b.FixAs[Nat]("k")
					x := b.FixAs[A]("x")
					inΩ := b.Assume()
					part := b.TermAs[Set[B]]("I(k)")
					b.Show(
						"by the triangle inequality and the bound on the sums of moduli",
						ByArith(
							dominated.At(part, x),
							parts.At(b.Term("k")),
							inΩ,
							complex_abs.AbsSumTriangle.At(part, b.TermAs[Fun[B, Complex]]("λi:B. f(i, x)"))))
				}))
			converges := a.Have(
				"at each point of Ω the partial sums converge to the sum",
				"∀x:A. x ∈ Ω ⇒ (λk:num. |«partial»(I(k), x) - «sum»(x)|) ⟶ &0",
				Derive(func(b *Argument) {
					x := b.FixAs[A]("x")
					inΩ := b.Assume()
					b.Show(
						"the sums along the parts e enumerates first converge to the unordered sum",
						By(
							pointwise.At(x),
							initial,
							inΩ,
							enumerated,
							unordered_sum.SumAlongEnumeration.At(
								J, e, b.TermAs[Fun[B, Complex]]("λi:B. f(i, x)"), b.TermAs[Complex]("«sum»(x)"))))
				}))
			coordinates := a.Have(
				"so do their real and imaginary parts",
				Statement{
					Binders:    "∀x:A.",
					Hypotheses: []string{"x ∈ Ω"},
					Conclusion: "(λk:num. re(«partial»(I(k), x))) ⟶ re(«sum»(x)) ∧ " +
						"(λk:num. im(«partial»(I(k), x))) ⟶ im(«sum»(x))",
				},
				Derive(func(b *Argument) {
					x := b.FixAs[A]("x")
					inΩ := b.Assume()
					distance := b.TermAs[Fun[Nat, Real]]("λk:num. |«partial»(I(k), x) - «sum»(x)|")
					real := b.TermAs[Real]("re(«sum»(x))")
					imaginary := b.TermAs[Real]("im(«sum»(x))")
					b.Show(
						"each part moves no more than the partial sum does",
						By(
							converges.At(x),
							inΩ,
							complex_abs.PartsNonexpanding,
							real_sequences.LimitConst.At(real),
							real_sequences.LimitConst.At(imaginary),
							real_sequences.LimitSqueezeDistance.At(
								b.TermAs[Fun[Nat, Real]]("λk:num. re(«partial»(I(k), x))"),
								b.TermAs[Fun[Nat, Real]]("λk:num. re(«sum»(x))"),
								distance,
								real),
							real_sequences.LimitSqueezeDistance.At(
								b.TermAs[Fun[Nat, Real]]("λk:num. im(«partial»(I(k), x))"),
								b.TermAs[Fun[Nat, Real]]("λk:num. im(«sum»(x))"),
								distance,
								imaginary)))
				}))
			measurableParts := a.Have(
				"each partial sum is measurable, and so are its real and imaginary parts",
				"∀k:num. "+
					"    complex_measurable(Ω, S, «partial»(I(k))) ∧ "+
					"    real_measurable(Ω, S, λx:A. re(«partial»(I(k), x))) ∧ "+
					"    real_measurable(Ω, S, λx:A. im(«partial»(I(k), x)))",
				Derive(func(b *Argument) {
					b.FixAs[Nat]("k")
					partial := b.TermAs[Fun[A, Complex]]("«partial»(I(k))")
					b.Show(
						"an integrable function is measurable, and measurable means so part by part",
						By(
							partials.At(b.Term("k")),
							ComplexIntegrableDef.At(Ω, S, μ, partial),
							ComplexMeasurableDef.At(Ω, S, partial)))
				}))
			measurable := a.Have(
				"the sum is measurable: its parts are pointwise limits of measurable functions",
				"complex_measurable(Ω, S, «sum»)",
				By(
					coordinates,
					measurableParts,
					measure,
					measure_space.MeasureSigmaAlgebra,
					ComplexMeasurableDef.At(Ω, S, sum),
					measurable_function.RealMeasurableLimit.At(
						Ω,
						S,
						a.TermAs[Fun2[Nat, A, Real]]("λk:num. λx:A. re(«partial»(I(k), x))"),
						a.TermAs[Fun[A, Real]]("λx:A. re(«sum»(x))")),
					measurable_function.RealMeasurableLimit.At(
						Ω,
						S,
						a.TermAs[Fun2[Nat, A, Real]]("λk:num. λx:A. im(«partial»(I(k), x))"),
						a.TermAs[Fun[A, Real]]("λx:A. im(«sum»(x))"))))
			limit := a.Have(
				"dominated convergence: the sum is integrable, and the "+
					"integrals of the partial sums converge to its integral",
				"complex_integrable(Ω, S, μ, «sum») ∧ "+
					"(∀k:num. complex_integrable(Ω, S, μ, «partial»(I(k)))) ∧ "+
					"(λk:num. "+
					"    |complex_measure_integral(Ω, S, μ, «partial»(I(k))) - "+
					"        complex_measure_integral(Ω, S, μ, «sum»)|) ⟶ "+
					"&0",
				By(
					measurableParts,
					measurable,
					measure,
					dominator,
					a.Have(
						"the partial sums converge almost everywhere",
						"measure_ae(Ω, S, μ, λx:A. (λk:num. |«partial»(I(k), x) - «sum»(x)|) ⟶ &0)",
						By(
							converges,
							measure,
							measure_space.AEOfEverywhere.At(
								Ω,
								S,
								μ,
								a.TermAs[Set[A]]("λx:A. (λk:num. |«partial»(I(k), x) - «sum»(x)|) ⟶ &0")))),
					a.Have(
						"and stay below g almost everywhere",
						"∀k:num. measure_ae(Ω, S, μ, λx:A. |«partial»(I(k), x)| ≤ g(x))",
						Derive(func(b *Argument) {
							b.FixAs[Nat]("k")
							b.Show(
								"they stay below g everywhere on Ω",
								By(
									bounded.At(b.Term("k")),
									measure,
									measure_space.AEOfEverywhere.At(
										Ω,
										S,
										μ,
										b.TermAs[Set[A]]("λx:A. |«partial»(I(k), x)| ≤ g(x)"))))
						})),
					ComplexDominatedConvergenceAE.At(
						Ω,
						S,
						μ,
						a.TermAs[Fun2[Nat, A, Complex]]("λk:num. «partial»(I(k))"),
						sum,
						g)))
			dominatedIntegrals := a.Have(
				"the finite sums of the moduli of the integrals stay below the integral of g",
				Statement{
					Binders:    "∀F:set(B).",
					Hypotheses: []string{"finite(F)", "F ⊆ J"},
					Conclusion: "Σ_{i∈F} |complex_measure_integral(Ω, S, μ, f(i))| ≤ measure_integral(Ω, S, μ, g)",
				},
				Derive(func(b *Argument) {
					F := b.FixAs[Set[B]]("F")
					finiteF := b.Conjuncts(
						b.Assume(),
						"F is finite",
						"F lies in J")
					moduli := b.TermAs[Fun2[B, A, Real]]("λi:B. λx:A. |f(i, x)|")
					termwise := b.Have(
						"the integrals of the moduli add up to the integral of the sum of the moduli",
						"real_integrable(Ω, S, μ, λx:A. Σ_{i∈F} |f(i, x)|) ∧ "+
							"measure_integral(Ω, S, μ, λx:A. Σ_{i∈F} |f(i, x)|) = "+
							"Σ_{i∈F} measure_integral(Ω, S, μ, λx:A. |f(i, x)|)",
						By(
							finiteF[0],
							measure,
							b.Have(
								"each function indexed by F is integrable, with integrable modulus",
								"∀i:B. i ∈ F ⇒ complex_integrable(Ω, S, μ, f(i)) ∧ real_integrable(Ω, S, μ, λx:A. |f(i, x)|)",
								By(integrable, finiteF[1], ComplexIntegrableDef, set_basic.SubsetDef)),
							RealIntegralFiniteSum.At(Ω, S, μ, F, moduli)))
					b.Show(
						"each integral is at most the integral of its modulus, and the moduli sum below g",
						ByArith(
							termwise,
							b.Have(
								"each modulus of an integral is at most the integral of the modulus",
								"Σ_{i∈F} |complex_measure_integral(Ω, S, μ, f(i))| ≤ "+
									"Σ_{i∈F} measure_integral(Ω, S, μ, λx:A. |f(i, x)|)",
								By(
									finiteF[0],
									b.Have(
										"term by term",
										Statement{
											Binders:    "∀i:B.",
											Hypotheses: []string{"i ∈ F"},
											Conclusion: "|complex_measure_integral(Ω, S, μ, f(i))| ≤ " +
												"measure_integral(Ω, S, μ, λx:A. |f(i, x)|)",
										},
										By(integrable, finiteF[1], measure, ComplexIntegralBound, set_basic.SubsetDef)),
									real_sum.Monotone.At(
										F,
										b.TermAs[Fun[B, Real]]("λi:B. |complex_measure_integral(Ω, S, μ, f(i))|"),
										b.TermAs[Fun[B, Real]]("λi:B. measure_integral(Ω, S, μ, λx:A. |f(i, x)|)")))),
							b.Have(
								"the sum of the moduli lies below g on Ω",
								"measure_integral(Ω, S, μ, λx:A. Σ_{i∈F} |f(i, x)|) ≤ measure_integral(Ω, S, μ, g)",
								By(
									finiteF[0],
									finiteF[1],
									dominated,
									termwise,
									dominator,
									measure_integral.IntegralMono.At(
										Ω,
										S,
										μ,
										b.TermAs[Fun[A, Real]]("λx:A. Σ_{i∈F} |f(i, x)|"),
										g)))))
				}))
			summable := a.Have(
				"so the integrals are absolutely summable",
				"unordered_complex_sums(J, «integrals», unordered_complex_sum(J, «integrals»))",
				By(
					dominatedIntegrals,
					unordered_sum.SumAbsolute.At(J, integrals, a.TermAs[Real]("measure_integral(Ω, S, μ, g)"))))
			total := a.TermAs[Complex]("unordered_complex_sum(J, «integrals»)")
			sumIntegral := a.TermAs[Complex]("complex_measure_integral(Ω, S, μ, «sum»)")
			toTotal := a.Have(
				"their partial sums along I(k) converge to their unordered sum",
				"(λk:num. "+
					"    |module_sum(complex_add, complex_of_real(&0), I(k), «integrals») - "+
					"        unordered_complex_sum(J, «integrals»)|) ⟶ "+
					"&0",
				By(initial, enumerated, summable, unordered_sum.SumAlongEnumeration.At(J, e, integrals, total)))
			toIntegral := a.Have(
				"and to the integral of the sum, being the integrals of the partial sums",
				"(λk:num. "+
					"    |module_sum(complex_add, complex_of_real(&0), I(k), «integrals») - "+
					"        complex_measure_integral(Ω, S, μ, «sum»)|) ⟶ "+
					"&0",
				By(partials, limit))
			separation := a.Have(
				"the two limits are at distance at most the sum of the distances to any one partial sum",
				"∀k:num. "+
					"    |complex_measure_integral(Ω, S, μ, «sum») - unordered_complex_sum(J, «integrals»)| ≤ "+
					"    |module_sum(complex_add, complex_of_real(&0), I(k), «integrals») - "+
					"        complex_measure_integral(Ω, S, μ, «sum»)| + "+
					"    |module_sum(complex_add, complex_of_real(&0), I(k), «integrals») - "+
					"        unordered_complex_sum(J, «integrals»)|",
				Derive(func(b *Argument) {
					b.FixAs[Nat]("k")
					partial := b.TermAs[Complex]("module_sum(complex_add, complex_of_real(&0), I(k), «integrals»)")
					b.Show(
						"the triangle inequality",
						ByArith(
							complex_abs.AbsSubTriangle.At(sumIntegral, partial, total),
							complex_abs.AbsSubComm.At(sumIntegral, partial)))
				}))
			toIntegralTerms := a.TermAs[Fun[Nat, Real]](
				"λk:num. " +
					"    |module_sum(complex_add, complex_of_real(&0), I(k), «integrals») - " +
					"        complex_measure_integral(Ω, S, μ, «sum»)|")
			toTotalTerms := a.TermAs[Fun[Nat, Real]](
				"λk:num. " +
					"    |module_sum(complex_add, complex_of_real(&0), I(k), «integrals») - " +
					"        unordered_complex_sum(J, «integrals»)|")
			zero := a.TermAs[Real]("&0")
			same := a.Have(
				"so the integral of the sum is the sum of the integrals",
				"complex_measure_integral(Ω, S, μ, «sum») = unordered_complex_sum(J, «integrals»)",
				ByArith(a.Have(
					"their distance is at most the limit of distances tending to 0",
					"|complex_measure_integral(Ω, S, μ, «sum») - unordered_complex_sum(J, «integrals»)| ≤ &0 + &0",
					By(
						separation,
						toIntegral,
						toTotal,
						real_sequences.LimitAdd.At(toIntegralTerms, toTotalTerms, zero, zero),
						real_sequences.BoundLessEqLimit.At(
							a.TermAs[Fun[Nat, Real]](
								"λk:num. "+
									"    |module_sum(complex_add, complex_of_real(&0), I(k), «integrals») - "+
									"        complex_measure_integral(Ω, S, μ, «sum»)| + "+
									"    |module_sum(complex_add, complex_of_real(&0), I(k), «integrals») - "+
									"        unordered_complex_sum(J, «integrals»)|"),
							a.TermAs[Real]("&0 + &0"),
							a.TermAs[Real](
								"|complex_measure_integral(Ω, S, μ, «sum») - unordered_complex_sum(J, «integrals»)|"))))))
			a.Show(
				"the sum is integrable, and the integrals sum to its integral",
				By(same, limit, summable))
		})
	}),
})}
