package l2_space

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/function_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/submodule"
	"github.com/euc-ai/xugo/library/proofs/analysis/hilbert_space"
	"github.com/euc-ai/xugo/library/proofs/analysis/lp_quotient"
	"github.com/euc-ai/xugo/library/proofs/analysis/lp_space"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_abs"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_field"
	"github.com/euc-ai/xugo/library/proofs/measure/almost_everywhere_function"
	"github.com/euc-ai/xugo/library/proofs/measure/complex_measure_integral"
	"github.com/euc-ai/xugo/library/proofs/measure/measure_space"
	"github.com/euc-ai/xugo/library/proofs/real/real_pow"
	"github.com/euc-ai/xugo/library/proofs/real/real_rpow"
	"github.com/euc-ai/xugo/library/proofs/real/real_sqrt"
	"github.com/euc-ai/xugo/library/proofs/relations/equivalence"
	"github.com/euc-ai/xugo/library/proofs/topology/complete_metric"
	"github.com/euc-ai/xugo/library/registry"
)

// L2SemiInner gives the integral pairing on normalized square-integrable
// functions. Its diagonal is the square of the L2 seminorm.
var L2SemiInner = l2SemiInnerThm{family.Add(registry.ProofEntry{
	Name: "L2SemiInner",
	Key:  "prop_56bd5694a010cee0",
	Build: family.Sections(Statement{
		Binders:    "∀Ω:set(A). ∀S:set(set(A)). ∀μ:(set(A) → extended_nonneg_real).",
		Hypotheses: []string{"measure_on(Ω, S, μ)"},
		Conclusion: "complex_semi_inner(lp_function_module(Ω, S, μ, &2), l2_function_inner(Ω, S, μ)) ∧ " +
			"(∀f:(A → complex). " +
			"    f ∈ lp_functions(Ω, S, μ, &2) ⇒ " +
			"    hilbert_norm(l2_function_inner(Ω, S, μ), f) = lp_seminorm(Ω, S, μ, &2, f))",
		Abbrev: Abbrev{
			{Name: "MagnitudeSquare", Text: "λu:(A → complex). λx:A. |u(x)| * |u(x)|"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		squareIntegrable := ctx.Lemma(Statement{
			Binders:    "∀Ω:set(A). ∀S:set(set(A)). ∀μ:(set(A) → extended_nonneg_real). ∀f:(A → complex).",
			Hypotheses: []string{"measure_on(Ω, S, μ)", "f ∈ «Functions»"},
			Conclusion: "complex_measurable(Ω, S, f) ∧ " +
				"real_integrable(Ω, S, μ, «MagnitudeSquare»(f)) ∧ " +
				"measure_integral(Ω, S, μ, «MagnitudeSquare»(f)) = «Seminorm»(f) * «Seminorm»(f)",
		}, func(
			a *Argument, Ω *Expr[Set[A]], S *Expr[Set[Set[A]]],
			μ *Arrow[Set[A], ExtendedNonnegReal], f *Arrow[A, Complex], h Fact,
		) {
			twoReal := a.TermAs[Real]("&2")
			twoNat := a.TermAs[Nat]("2")
			seminorm := a.TermAs[Real]("«Seminorm»(f)")
			measurable := a.Have(
				"square-integrable functions are measurable",
				"complex_measurable(Ω, S, f)",
				BySets(
					h,
					lp_space.LpFunctionsDef.At(Ω, S, μ, twoReal),
					almost_everywhere_function.MeasurableFunctionsDef.At(Ω, S)))
			sigma := a.Have(
				"the measure supplies a sigma algebra",
				"sigma_algebra_on(Ω, S)",
				By(h, measure_space.MeasureSigmaAlgebra.At(Ω, S, μ)))
			positive := a.Have(
				"the exponent 2 is positive",
				"&0 < &2",
				ByArith())
			power := a.Have(
				"the power in the integral is the squared magnitude",
				"(λx:A. real_rpow(|f(x)|, &2)) = «MagnitudeSquare»(f)",
				Funext(),
				Derive(func(b *Argument) {
					x := b.FixAs[A]("x")
					magnitude := b.TermAs[Real]("|f(x)|")
					b.Show(
						"the real power with exponent 2 is the ordinary square",
						By(
							complex_abs.AbsNonneg.At(f.Apply(x)),
							real_rpow.RpowNat.At(magnitude, twoNat),
							real_pow.PowTwo.At(magnitude)))
				}))
			seminormPower := a.Have(
				"the power of the L2 seminorm is its square",
				"real_rpow(«Seminorm»(f), &2) = «Seminorm»(f) * «Seminorm»(f)",
				By(
					lp_space.LpSeminormNonneg.At(Ω, S, μ, twoReal, f),
					real_rpow.RpowNat.At(seminorm, twoNat),
					real_pow.PowTwo.At(seminorm)))
			a.Show(
				"integrating the squared magnitude gives the squared seminorm",
				By(
					h,
					measurable,
					positive,
					sigma,
					seminormPower,
					power,
					lp_space.LpPowerIntegral.At(Ω, S, μ, twoReal, f)))
		})
		productIntegrable := ctx.Lemma(Statement{
			Binders:    "∀Ω:set(A). ∀S:set(set(A)). ∀μ:(set(A) → extended_nonneg_real). ∀f g:(A → complex).",
			Hypotheses: []string{"measure_on(Ω, S, μ)", "f ∈ «Functions»", "g ∈ «Functions»"},
			Conclusion: "complex_integrable(Ω, S, μ, λx:A. f(x) * conj(g(x)))",
		}, func(
			a *Argument, Ω *Expr[Set[A]], S *Expr[Set[Set[A]]],
			μ *Arrow[Set[A], ExtendedNonnegReal], f, g *Arrow[A, Complex], h Fact,
		) {
			squares := ctx.AtTypeVars(squareIntegrable, TypeBinder.BindA[A]())
			a.Show(
				"the two magnitude squares control the conjugate product",
				By(
					h,
					At(squares, Ω, S, μ, f),
					At(squares, Ω, S, μ, g),
					complex_measure_integral.SquareProductIntegrable.At(Ω, S, μ, f, g)))
		})
		diagonal := ctx.Lemma(Statement{
			Binders:    "∀Ω:set(A). ∀S:set(set(A)). ∀μ:(set(A) → extended_nonneg_real). ∀f:(A → complex).",
			Hypotheses: []string{"measure_on(Ω, S, μ)", "f ∈ «Functions»"},
			Conclusion: "&0 ≤ re(l2_function_inner(Ω, S, μ, f, f)) ∧ " +
				"hilbert_norm(l2_function_inner(Ω, S, μ), f) = «Seminorm»(f)",
		}, func(
			a *Argument, Ω *Expr[Set[A]], S *Expr[Set[Set[A]]],
			μ *Arrow[Set[A], ExtendedNonnegReal], f *Arrow[A, Complex], h Fact,
		) {
			two := a.TermAs[Real]("&2")
			seminorm := a.TermAs[Real]("«Seminorm»(f)")
			diagonalReal := a.TermAs[Real]("re(l2_function_inner(Ω, S, μ, f, f))")
			inner := a.TermAs[Fun2[Fun[A, Complex], Fun[A, Complex], Complex]]("l2_function_inner(Ω, S, μ)")
			embeddedSquare := a.Have(
				"a function times its conjugate is its squared magnitude embedded in ℂ",
				"(λx:A. f(x) * conj(f(x))) = λx:A. complex_of_real(|f(x)| * |f(x)|)",
				Funext(),
				Derive(func(b *Argument) {
					x := b.FixAs[A]("x")
					fx := f.Apply(x)
					b.Show(
						"the product with the conjugate is the real magnitude square",
						By(complex_field.MulConj.At(fx), complex_abs.AbsSquare.At(fx)))
				}))
			squared := a.Have(
				"the real part of the diagonal is the squared L2 seminorm",
				"re(l2_function_inner(Ω, S, μ, f, f)) = «Seminorm»(f) * «Seminorm»(f)",
				Simp(Fwd(L2FunctionInnerDef)),
				By(
					h,
					embeddedSquare,
					At(ctx.AtTypeVars(squareIntegrable, TypeBinder.BindA[A]()), Ω, S, μ, f),
					measure_space.MeasureSigmaAlgebra.At(Ω, S, μ),
					complex_measure_integral.ComplexRealEmbedding.At(
						Ω, S, μ, a.TermAs[Fun[A, Real]]("«MagnitudeSquare»(f)")),
					complex_field.PartsOfReal.At(a.TermAs[Real]("measure_integral(Ω, S, μ, «MagnitudeSquare»(f))"))))
			a.Show(
				"the diagonal is nonnegative and its square root is the seminorm",
				ByArith(
					squared,
					lp_space.LpSeminormNonneg.At(Ω, S, μ, two, f),
					real_sqrt.SqrtUnique.At(diagonalReal, seminorm),
					real_pow.PowTwo.At(seminorm),
					hilbert_space.HilbertNormDef.At(inner, f)))
		})
		conjugateSymmetry := ctx.Lemma(Statement{
			Binders:    "∀Ω:set(A). ∀S:set(set(A)). ∀μ:(set(A) → extended_nonneg_real). ∀f g:(A → complex).",
			Hypotheses: []string{"measure_on(Ω, S, μ)", "f ∈ «Functions»", "g ∈ «Functions»"},
			Conclusion: "l2_function_inner(Ω, S, μ, f, g) = conj(l2_function_inner(Ω, S, μ, g, f))",
		}, func(
			a *Argument, Ω *Expr[Set[A]], S *Expr[Set[Set[A]]],
			μ *Arrow[Set[A], ExtendedNonnegReal], f, g *Arrow[A, Complex], h Fact,
		) {
			reverseProduct := a.TermAs[Fun[A, Complex]]("λx:A. g(x) * conj(f(x))")
			products := a.Have(
				"swapping the arguments conjugates their pointwise product",
				"(λx:A. f(x) * conj(g(x))) = λx:A. conj(g(x) * conj(f(x)))",
				Funext(),
				Derive(func(b *Argument) {
					x := b.FixAs[A]("x")
					b.Show(
						"conjugate the product and cancel the double conjugation",
						ByArith(
							complex_field.ConjMul.At(g.Apply(x), b.TermAs[Complex]("conj(f(x))")),
							complex_field.ConjConj.At(f.Apply(x))))
				}))
			a.Show(
				"conjugation passes through the complex integral",
				Simp(Fwd(L2FunctionInnerDef)),
				By(
					h,
					products,
					At(ctx.AtTypeVars(productIntegrable, TypeBinder.BindA[A]()), Ω, S, μ, g, f),
					measure_space.MeasureSigmaAlgebra.At(Ω, S, μ),
					complex_measure_integral.ComplexIntegralConjugate.At(Ω, S, μ, reverseProduct)))
		})
		sumPairing := ctx.Lemma(Statement{
			Binders: "∀Ω:set(A). ∀S:set(set(A)). ∀μ:(set(A) → extended_nonneg_real). ∀f g h:(A → complex).",
			Hypotheses: []string{
				"measure_on(Ω, S, μ)",
				"f ∈ «Functions»",
				"g ∈ «Functions»",
				"h ∈ «Functions»",
			},
			Conclusion: "l2_function_inner(Ω, S, μ, λx:A. f(x) + g(x), h) = " +
				"l2_function_inner(Ω, S, μ, f, h) + l2_function_inner(Ω, S, μ, g, h)",
		}, func(
			a *Argument, Ω *Expr[Set[A]], S *Expr[Set[Set[A]]], μ *Arrow[Set[A], ExtendedNonnegReal],
			f, g, h *Arrow[A, Complex], given Fact,
		) {
			first := a.TermAs[Fun[A, Complex]]("λx:A. f(x) * conj(h(x))")
			second := a.TermAs[Fun[A, Complex]]("λx:A. g(x) * conj(h(x))")
			products := a.Have(
				"the conjugate product distributes over the sum",
				"(λx:A. (f(x) + g(x)) * conj(h(x))) = λx:A. f(x) * conj(h(x)) + g(x) * conj(h(x))",
				Funext(),
				StripQuant(),
				ByArith())
			integrable := ctx.AtTypeVars(productIntegrable, TypeBinder.BindA[A]())
			a.Show(
				"integrate the two products term by term",
				Simp(Fwd(L2FunctionInnerDef)),
				By(
					given,
					products,
					At(integrable, Ω, S, μ, f, h),
					At(integrable, Ω, S, μ, g, h),
					complex_measure_integral.ComplexIntegralAdd.At(Ω, S, μ, first, second)))
		})
		scaledPairing := ctx.Lemma(Statement{
			Binders: "∀Ω:set(A). " +
				"∀S:set(set(A)). " +
				"∀μ:(set(A) → extended_nonneg_real). " +
				"∀c:complex. " +
				"∀f h:(A → complex).",
			Hypotheses: []string{
				"measure_on(Ω, S, μ)",
				"f ∈ «Functions»",
				"h ∈ «Functions»",
			},
			Conclusion: "l2_function_inner(Ω, S, μ, λx:A. c * f(x), h) = c * l2_function_inner(Ω, S, μ, f, h)",
		}, func(
			a *Argument, Ω *Expr[Set[A]], S *Expr[Set[Set[A]]], μ *Arrow[Set[A], ExtendedNonnegReal],
			c *Expr[Complex], f, h *Arrow[A, Complex], given Fact,
		) {
			product := a.TermAs[Fun[A, Complex]]("λx:A. f(x) * conj(h(x))")
			scaledProduct := a.Have(
				"the scalar comes out of the conjugate product",
				"(λx:A. (c * f(x)) * conj(h(x))) = λx:A. c * (f(x) * conj(h(x)))",
				Funext(),
				StripQuant(),
				ByArith())
			a.Show(
				"the scalar comes out of the integral of the product",
				Simp(Fwd(L2FunctionInnerDef)),
				By(
					given,
					scaledProduct,
					At(ctx.AtTypeVars(productIntegrable, TypeBinder.BindA[A]()), Ω, S, μ, f, h),
					complex_measure_integral.ComplexIntegralScale.At(Ω, S, μ, product, c)))
		})
		return ctx.Theorem(headline, func(
			a *Argument, Ω *Expr[Set[A]], S *Expr[Set[Set[A]]],
			μ *Arrow[Set[A], ExtendedNonnegReal], measure Fact,
		) {
			two := a.TermAs[Real]("&2")
			ambient := a.TermAs[module_record.ModuleOps[Complex, Fun[A, Complex]]]("«FunctionModule»")
			inner := a.TermAs[Fun2[Fun[A, Complex], Fun[A, Complex], Complex]]("l2_function_inner(Ω, S, μ)")
			seminorm := a.TermAs[Fun[Fun[A, Complex], Real]]("«Seminorm»")
			carrier := a.Have(
				"the restricted carrier is the square-integrable functions",
				"«FunctionModule».carrier = «Functions»",
				Simp(Fwd(lp_space.LpFunctionModuleDef)),
				Basic())
			exponent := a.Have(
				"2 is an admissible exponent",
				"&1 ≤ &2",
				ByArith())
			moduleOn := a.Have(
				"the L2 functions carry the complex module operations",
				"module_on(complex_ring, «FunctionModule»)",
				By(
					measure,
					exponent,
					lp_space.LpSeminorm.At(Ω, S, μ, two),
					hilbert_space.SeminormDef.At(ambient, seminorm)))
			symmetric := a.Have(
				"the pairing is conjugate symmetric on the carrier",
				Statement{
					Binders:    "∀f g:(A → complex).",
					Hypotheses: []string{"f ∈ «FunctionModule».carrier", "g ∈ «FunctionModule».carrier"},
					Conclusion: "l2_function_inner(Ω, S, μ, f, g) = conj(l2_function_inner(Ω, S, μ, g, f))",
				},
				By(measure, carrier, At(ctx.AtTypeVars(conjugateSymmetry, TypeBinder.BindA[A]()), Ω, S, μ)))
			additive := a.Have(
				"the pairing preserves addition in its first argument",
				Statement{
					Binders: "∀f g h:(A → complex).",
					Hypotheses: []string{
						"f ∈ «FunctionModule».carrier", "g ∈ «FunctionModule».carrier", "h ∈ «FunctionModule».carrier",
					},
					Conclusion: "l2_function_inner(Ω, S, μ, «FunctionModule».add(f, g), h) = " +
						"l2_function_inner(Ω, S, μ, f, h) + l2_function_inner(Ω, S, μ, g, h)",
				},
				Derive(func(b *Argument) {
					f := b.FixAs[Fun[A, Complex]]("f")
					g := b.FixAs[Fun[A, Complex]]("g")
					h := b.FixAs[Fun[A, Complex]]("h")
					members := b.Assume()
					sum := b.Have(
						"the module sum is the pointwise sum",
						"«FunctionModule».add(f, g) = λx:A. f(x) + g(x)",
						Funext(),
						StripQuant(),
						Simp(
							Fwd(lp_space.LpFunctionModuleDef),
							Fwd(almost_everywhere_function.MeasurableFunctionModuleDef),
							Fwd(complex_field.ComplexRingDef),
							Fwd(module_record.RestrictModuleDef),
							Fwd(module_record.ModAddDef),
							Fwd(function_module.FunAddDef)),
						Refl())
					b.Show(
						"the pairing of the pointwise sum is the sum of the pairings",
						By(
							measure,
							carrier,
							members,
							sum,
							At(ctx.AtTypeVars(sumPairing, TypeBinder.BindA[A]()), Ω, S, μ, f, g, h)))
				}))
			scaled := a.Have(
				"the pairing preserves scaling in its first argument",
				Statement{
					Binders:    "∀c:complex. ∀f h:(A → complex).",
					Hypotheses: []string{"f ∈ «FunctionModule».carrier", "h ∈ «FunctionModule».carrier"},
					Conclusion: "l2_function_inner(Ω, S, μ, «FunctionModule».smul(c, f), h) = " +
						"c * l2_function_inner(Ω, S, μ, f, h)",
				},
				Derive(func(b *Argument) {
					c := b.FixAs[Complex]("c")
					f := b.FixAs[Fun[A, Complex]]("f")
					h := b.FixAs[Fun[A, Complex]]("h")
					members := b.Assume()
					scaledFunction := b.Have(
						"the module scalar multiple is the pointwise multiple",
						"«FunctionModule».smul(c, f) = λx:A. c * f(x)",
						Funext(),
						StripQuant(),
						Simp(
							Fwd(lp_space.LpFunctionModuleDef),
							Fwd(almost_everywhere_function.MeasurableFunctionModuleDef),
							Fwd(complex_field.ComplexRingDef),
							Fwd(module_record.RestrictModuleDef),
							Fwd(module_record.ModSmulDef),
							Fwd(function_module.FunctionModuleDef),
							Fwd(function_module.FunSmulDef)),
						Refl())
					b.Show(
						"the pairing of the pointwise multiple is the multiple of the pairing",
						By(
							measure,
							carrier,
							members,
							scaledFunction,
							At(ctx.AtTypeVars(scaledPairing, TypeBinder.BindA[A]()), Ω, S, μ, c, f, h)))
				}))
			diagonalAtMeasure := At(ctx.AtTypeVars(diagonal, TypeBinder.BindA[A]()), Ω, S, μ)
			nonnegative := a.Have(
				"the diagonal is nonnegative on the carrier",
				"∀f:(A → complex). f ∈ «FunctionModule».carrier ⇒ &0 ≤ re(l2_function_inner(Ω, S, μ, f, f))",
				By(measure, carrier, diagonalAtMeasure))
			norm := a.Have(
				"the diagonal norm agrees with the L2 seminorm",
				"∀f:(A → complex). f ∈ «Functions» ⇒ hilbert_norm(l2_function_inner(Ω, S, μ), f) = «Seminorm»(f)",
				By(measure, diagonalAtMeasure))
			a.Show(
				"the pairing has the semi-inner laws and the stated norm",
				By(
					moduleOn,
					symmetric,
					additive,
					scaled,
					nonnegative,
					norm,
					hilbert_space.SemiInnerDef.At(ambient, inner)))
		})
	}),
})}

// L2Hilbert gives the square-integrable classes their Hilbert structure.
// The quotient pairing induces the same norm as the p = 2 Banach space.
var L2Hilbert = l2HilbertThm{family.Add(registry.ProofEntry{
	Name:    "L2Hilbert",
	Key:     "prop_66beaec5858278d",
	Reading: "It holds for any measure; no finiteness or sigma-finiteness is read.",
	Build: family.Sections(Statement{
		Binders:    "∀Ω:set(A). ∀S:set(set(A)). ∀μ:(set(A) → extended_nonneg_real).",
		Hypotheses: []string{"measure_on(Ω, S, μ)"},
		Conclusion: "complex_hilbert_space(lp_module(Ω, S, μ, &2), l2_inner(Ω, S, μ)) ∧ " +
			"(∀Q:set(A → complex). " +
			"    Q ∈ lp_module(Ω, S, μ, &2).carrier ⇒ " +
			"    hilbert_norm(l2_inner(Ω, S, μ), Q) = lp_norm(Ω, S, μ, &2, Q))",
		Abbrev: Abbrev{
			{Name: "Diagonal", Text: "hilbert_norm(l2_function_inner(Ω, S, μ))"},
			{Name: "QuotientPairing", Text: "quotient_inner(l2_function_inner(Ω, S, μ))"},
			{Name: "DiagonalKernel", Text: "seminorm_kernel(«FunctionModule», «Diagonal»)"},
			{Name: "LpKernel", Text: "seminorm_kernel(«FunctionModule», «Seminorm»)"},
			{Name: "Module", Text: "lp_module(Ω, S, μ, &2)"},
			{Name: "LpNorm", Text: "lp_norm(Ω, S, μ, &2)"},
			{Name: "HilbertNorm", Text: "hilbert_norm(l2_inner(Ω, S, μ))"},
			{Name: "LpDistance", Text: "norm_distance(«Module», «LpNorm»)"},
			{Name: "HilbertDistance", Text: "norm_distance(«Module», «HilbertNorm»)"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		quotientNormsAgree := ctx.Lemma(Statement{
			Binders: "∀M:module_ops(complex, A). ∀v w:(A → real). ∀K Q:set(A).",
			Hypotheses: []string{
				"complex_seminorm(M, v)",
				"complex_seminorm(M, w)",
				"seminorm_kernel(M, v) = K",
				"seminorm_kernel(M, w) = K",
				"Q ∈ quotient_module(M, K).carrier",
				"∀x:A. x ∈ M.carrier ⇒ v(x) = w(x)",
			},
			Conclusion: "quotient_norm(v, Q) = quotient_norm(w, Q)",
		}, func(
			a *Argument, M *Expr[module_record.ModuleOps[Complex, A]], v, w *Arrow[A, Real],
			K, Q *Expr[Set[A]], h Fact,
		) {
			ring := a.TermAs[module_record.RingOps[Complex]]("complex_ring")
			moduleOn := a.Have(
				"the seminorm is on a complex module",
				"module_on(complex_ring, M)",
				By(h, hilbert_space.SeminormDef.At(M, v)))
			sub := a.Have(
				"the common kernel is a submodule",
				"submodule(complex_ring, M, K)",
				By(Normalized, h, hilbert_space.SeminormQuotientNormed.At(M, v)))
			_, coset := a.ObtainAs[A](
				"Q, a class of the quotient by the kernel, is the coset of a vector x",
				"∃x:A. Q = left_coset(M.add, x, K) ∧ x ∈ M.carrier",
				By(
					h,
					sub,
					submodule.SubmoduleSubset.At(ring, M, K),
					submodule.QuotientCarrierCoset.Read(moduleOn).At(K, Q)))
			atV := a.Have(
				"evaluate the first quotient norm at x",
				"quotient_norm(v, Q) = v(x)",
				By(Normalized, h, coset, hilbert_space.SeminormQuotientNormed.At(M, v)))
			atW := a.Have(
				"evaluate the second quotient norm at the same x",
				"quotient_norm(w, Q) = w(x)",
				By(Normalized, h, coset, hilbert_space.SeminormQuotientNormed.At(M, w)))
			a.Show(
				"the seminorms agree at the common representative",
				By(Normalized, h, atV, atW, coset))
		})
		completeUnderEqualDistances := ctx.Lemma(Statement{
			Binders: "∀C:set(A). ∀d e:(A → A → real).",
			Hypotheses: []string{
				"metric_complete(C, d)",
				"∀x y:A. x ∈ C ∧ y ∈ C ⇒ d(x, y) = e(x, y)",
			},
			Conclusion: "metric_complete(C, e)",
		}, func(a *Argument, C *Expr[Set[A]], d, e *Arrow2[A, A, Real], _ Fact) {
			a.Do(Unfold(complete_metric.MetricCompleteDef))
			x := a.FixAs[Fun[Nat, A]]()
			cauchyE := a.Assume()
			distances := a.Hyp("∀u v:A. u ∈ C ∧ v ∈ C ⇒ d(u, v) = e(u, v)")
			completeD := a.Hyp("∀s:(num → A). metric_cauchy(C, d, s) ⇒ ∃l:A. metric_converges_to(C, d, s, l)")
			cauchyD := a.Have(
				"the same sequence is Cauchy for d",
				"metric_cauchy(C, d, x)",
				By(
					cauchyE,
					distances,
					complete_metric.MetricCauchyDef.At(C, d, x),
					complete_metric.MetricCauchyDef.At(C, e, x)))
			l, limit := a.ObtainAs[A](
				"completeness for d supplies a limit",
				"∃l:A. metric_converges_to(C, d, x, l)",
				By(cauchyD, completeD.At(x)))
			a.Take(l)
			a.Show(
				"the sequence converges to the same limit for e",
				By(
					limit,
					distances,
					complete_metric.MetricConvergesToDef.At(C, d, x, l),
					complete_metric.MetricConvergesToDef.At(C, e, x, l)))
		})
		equalNormDistances := ctx.Lemma(Statement{
			Binders: "∀M:module_ops(complex, A). ∀v w:(A → real). ∀x y:A.",
			Hypotheses: []string{
				"module_on(complex_ring, M)",
				"∀u:A. u ∈ M.carrier ⇒ v(u) = w(u)",
				"x ∈ M.carrier",
				"y ∈ M.carrier",
			},
			Conclusion: "norm_distance(M, v, x, y) = norm_distance(M, w, x, y)",
		}, func(
			a *Argument,
			M *Expr[module_record.ModuleOps[Complex, A]],
			v, w *Arrow[A, Real],
			x, y *Expr[A],
			h Fact,
		) {
			ring := a.TermAs[module_record.RingOps[Complex]]("complex_ring")
			additive := a.TermAs[group.GroupOps[A]]("module_additive_group(M)")
			negativeY := a.TermAs[A]("module_additive_group(M).inv(y)")
			additiveGroup := a.Have(
				"the module vectors form an additive group",
				"group_on(module_additive_group(M))",
				By(h, module.AddGroupOn.At(ring, M)))
			carrier := a.Have(
				"the module and its additive group have the same carrier",
				"module_additive_group(M).carrier = M.carrier",
				Simp(Fwd(module_record.ModuleAdditiveGroupDef), Fwd(group.GroupCarrierDef)),
				Basic())
			difference := a.Have(
				"x minus y lies in the additive carrier",
				"module_additive_group(M).mul(x, module_additive_group(M).inv(y)) ∈ "+
					"module_additive_group(M).carrier",
				By(additiveGroup, h, carrier, group.InvIn.At(additive, y), group.MulIn.At(additive, x, negativeY)))
			inModule := a.Simplified(
				difference,
				Fwd(module_record.ModuleAdditiveGroupDef),
				Fwd(group.GroupCarrierDef),
				Fwd(group.GroupMulDef),
				Fwd(group.GroupInvDef))
			a.Show(
				"both distances read their norm at the same module vector",
				By(
					h,
					inModule,
					hilbert_space.NormDistanceDef.At(M, v, x, y),
					hilbert_space.NormDistanceDef.At(M, w, x, y)))
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			Ω *Expr[Set[A]],
			S *Expr[Set[Set[A]]],
			μ *Arrow[Set[A], ExtendedNonnegReal],
			measure Fact,
		) {
			two := a.TermAs[Real]("&2")
			ambient := a.TermAs[module_record.ModuleOps[Complex, Fun[A, Complex]]]("«FunctionModule»")
			lp := a.TermAs[module_record.ModuleOps[Complex, Set[Fun[A, Complex]]]]("«Module»")
			pairing := a.TermAs[Fun2[Fun[A, Complex], Fun[A, Complex], Complex]]("l2_function_inner(Ω, S, μ)")
			inner := a.TermAs[Fun2[Set[Fun[A, Complex]], Set[Fun[A, Complex]], Complex]]("l2_inner(Ω, S, μ)")
			seminorm := a.TermAs[Fun[Fun[A, Complex], Real]]("«Seminorm»")
			diagonal := a.TermAs[Fun[Fun[A, Complex], Real]]("«Diagonal»")
			null := a.TermAs[Set[Fun[A, Complex]]]("null_functions(Ω, S, μ)")
			lpNorm := a.TermAs[Fun[Set[Fun[A, Complex]], Real]]("«LpNorm»")
			hNorm := a.TermAs[Fun[Set[Fun[A, Complex]], Real]]("«HilbertNorm»")
			exponent := a.Have(
				"2 is an admissible exponent",
				"&1 ≤ &2",
				ByArith())
			seminormFacts := a.Have(
				"the Lp seminorm has the null functions as its kernel",
				"complex_seminorm(«FunctionModule», «Seminorm») ∧ «LpKernel» = null_functions(Ω, S, μ)",
				By(measure, exponent, lp_space.LpSeminorm.At(Ω, S, μ, two)))
			semiInner := a.Have(
				"the pairing is semi-inner and its diagonal norm is the Lp seminorm",
				"complex_semi_inner(«FunctionModule», l2_function_inner(Ω, S, μ)) ∧ "+
					"(∀f:(A → complex). f ∈ «Functions» ⇒ «Diagonal»(f) = «Seminorm»(f))",
				By(measure, L2SemiInner.At(Ω, S, μ)))
			functionCarrier := a.Have(
				"the restricted module carrier is the square-integrable functions",
				"«FunctionModule».carrier = «Functions»",
				Simp(Fwd(lp_space.LpFunctionModuleDef)),
				Basic())
			agree := a.Have(
				"the seminorms agree on the module carrier",
				"∀f:(A → complex). f ∈ «FunctionModule».carrier ⇒ «Diagonal»(f) = «Seminorm»(f)",
				By(functionCarrier, semiInner))
			sameKernel := a.Have(
				"the pairing descends through the common null kernel",
				"«DiagonalKernel» = null_functions(Ω, S, μ)",
				BySets(
					agree,
					seminormFacts,
					hilbert_space.SeminormKernelDef.At(ambient, diagonal),
					hilbert_space.SeminormKernelDef.At(ambient, seminorm)))
			quotient := a.Have(
				"the semi-inner product descends to an inner product and its norm descends too",
				"complex_seminorm(«FunctionModule», «Diagonal») ∧ "+
					"complex_inner_space(quotient_module(«FunctionModule», «DiagonalKernel»), «QuotientPairing») ∧ "+
					"(∀Q:set(A → complex). "+
					"    Q ∈ quotient_module(«FunctionModule», «DiagonalKernel»).carrier ⇒ "+
					"    hilbert_norm(«QuotientPairing», Q) = quotient_norm(«Diagonal», Q))",
				By(semiInner, hilbert_space.SemiInnerQuotient.At(ambient, pairing)))
			l2Quotient := a.Have(
				"the L2 module is the quotient by the null functions",
				"«Module» = quotient_module(«FunctionModule», null_functions(Ω, S, μ))",
				Simp(Fwd(lp_space.LpModuleDef)),
				Basic())
			l2Pairing := a.Have(
				"the L2 pairing is the quotient pairing",
				"l2_inner(Ω, S, μ) = «QuotientPairing»",
				Unfold(L2InnerDef))
			lpQuotientNorm := a.Have(
				"the Lp norm is its descended seminorm",
				"«LpNorm» = quotient_norm(«Seminorm»)",
				Unfold(lp_space.LpNormDef),
				Unfold(hilbert_space.QuotientNormDef))
			innerSpace := a.Have(
				"the quotient inner product and diagonal norm are on the L2 module",
				"complex_inner_space(«Module», l2_inner(Ω, S, μ)) ∧ "+
					"(∀Q:set(A → complex). Q ∈ «Module».carrier ⇒ «HilbertNorm»(Q) = quotient_norm(«Diagonal», Q))",
				By(sameKernel, l2Quotient, l2Pairing, quotient))
			normAgreement := a.Have(
				"the two quotient norms agree on every L2 class",
				"∀Q:set(A → complex). Q ∈ «Module».carrier ⇒ «HilbertNorm»(Q) = «LpNorm»(Q)",
				Derive(func(b *Argument) {
					Q := b.FixAs[Set[Fun[A, Complex]]]()
					member := b.Assume()
					sameNorm := b.Have(
						"compute both descended seminorms at a common representative",
						"quotient_norm(«Diagonal», Q) = quotient_norm(«Seminorm», Q)",
						By(
							sameKernel,
							l2Quotient,
							seminormFacts,
							quotient,
							agree,
							member,
							At(ctx.AtTypeVars(quotientNormsAgree, TypeBinder.BindA[Fun[A, Complex]]()),
								ambient, diagonal, seminorm, null, Q)))
					b.Show(
						"the descended norms are the Hilbert and Lp norms",
						By(innerSpace, lpQuotientNorm, sameNorm, member))
				}))
			lpComplete := a.Have(
				"the Lp Banach theorem supplies completeness at exponent 2",
				"metric_complete(«Module».carrier, «LpDistance»)",
				By(
					measure,
					exponent,
					lp_quotient.LpBanach.At(Ω, S, μ, two),
					hilbert_space.BanachSpace.At(lp, lpNorm)))
			moduleOn := a.Have(
				"the L2 inner product lives on a complex module",
				"module_on(complex_ring, «Module»)",
				By(innerSpace, hilbert_space.InnerProductSpace.At(lp, inner)))
			distanceAgreement := a.Have(
				"the Lp and Hilbert distances agree on pairs of classes",
				Statement{
					Binders: "∀X Y:set(A → complex).",
					Hypotheses: []string{
						"X ∈ «Module».carrier",
						"Y ∈ «Module».carrier",
					},
					Conclusion: "«LpDistance»(X, Y) = «HilbertDistance»(X, Y)",
				},
				By(
					moduleOn,
					normAgreement,
					At(
						ctx.AtTypeVars(equalNormDistances, TypeBinder.BindA[Set[Fun[A, Complex]]]()), lp, lpNorm, hNorm)))
			hilbertComplete := a.Have(
				"completeness transfers to the Hilbert distance",
				"metric_complete(«Module».carrier, «HilbertDistance»)",
				By(
					lpComplete,
					distanceAgreement,
					At(ctx.AtTypeVars(completeUnderEqualDistances, TypeBinder.BindA[Set[Fun[A, Complex]]]()),
						a.TermAs[Set[Set[Fun[A, Complex]]]]("«Module».carrier"),
						a.TermAs[Fun2[Set[Fun[A, Complex]], Set[Fun[A, Complex]], Real]]("«LpDistance»"),
						a.TermAs[Fun2[Set[Fun[A, Complex]], Set[Fun[A, Complex]], Real]]("«HilbertDistance»"))))
			a.Show(
				"the complete inner product space has the stated norm",
				By(innerSpace, normAgreement, hilbertComplete, hilbert_space.HilbertSpace.At(lp, inner)))
		})
	}),
})}

// L2InnerClasses — the inner product of the classes of two measurable
// functions is the integral of the product of one with the conjugate of the
// other. By definition the inner product of two classes pairs
// representatives chosen from them; each chosen representative agrees with
// the given function almost everywhere, so the two products agree almost
// everywhere and have the same integral.
var L2InnerClasses = l2InnerClassesThm{family.Add(registry.ProofEntry{
	Name: "L2InnerClasses",
	Key:  "prop_33ea1527816b2597",
	Build: family.Theorem(Statement{
		Binders: "∀Ω:set(A). ∀S:set(set(A)). ∀μ:(set(A) → extended_nonneg_real). ∀f g:(A → complex).",
		Hypotheses: []string{
			"measure_on(Ω, S, μ)",
			"f ∈ measurable_functions(Ω, S)",
			"g ∈ measurable_functions(Ω, S)",
		},
		Conclusion: "l2_inner(Ω, S, μ, ae_class(Ω, S, μ, f), ae_class(Ω, S, μ, g)) = " +
			"l2_function_inner(Ω, S, μ, f, g)",
		Abbrev: Abbrev{
			{Name: "Product", Text: "λu:(A → complex). λv:(A → complex). λx:A. u(x) * conj(v(x))"},
		},
	}, func(
		a *Argument,
		Ω *Expr[Set[A]],
		S *Expr[Set[Set[A]]],
		μ *Arrow[Set[A], ExtendedNonnegReal],
		f, g *Arrow[A, Complex],
		measure, fIn, gIn Fact,
	) {
		F, selectedF := a.LetAs[Fun[A, Complex]]("F", "εu:(A → complex). u ∈ ae_class(Ω, S, μ, f)")
		G, selectedG := a.LetAs[Fun[A, Complex]]("G", "εu:(A → complex). u ∈ ae_class(Ω, S, μ, g)")
		a.Do(Suffices(
			MakeProp(a.Term("l2_function_inner(Ω, S, μ, F, G) = l2_function_inner(Ω, S, μ, f, g)")),
			"by definition the inner product of two classes pairs representatives F and G chosen from them",
			Given(func(b *Argument, chosen Fact) {
				b.Do(Simp(Fwd(L2InnerDef), Fwd(hilbert_space.QuotientInnerDef), Fwd(equivalence.InducedMapDef)))
				b.Show(
					"the representatives F and G are the ones chosen",
					By(Normalized, chosen, selectedF, selectedG))
			})))
		inF := a.Have(
			"f lies in its class, so the representative chosen from it does too",
			"F ∈ ae_class(Ω, S, μ, f)",
			selectedF.Rw(),
			By(measure, fIn, almost_everywhere_function.AEClassOwn.At(Ω, S, μ, f)))
		inG := a.Have(
			"g lies in its class, so the representative chosen from it does too",
			"G ∈ ae_class(Ω, S, μ, g)",
			selectedG.Rw(),
			By(measure, gIn, almost_everywhere_function.AEClassOwn.At(Ω, S, μ, g)))
		agreeF := a.Have(
			"the representative F agrees with f almost everywhere",
			"complex_measurable(Ω, S, F) ∧ measure_ae_eq(Ω, S, μ, F, f)",
			By(measure, fIn, inF, almost_everywhere_function.AEClassMember.At(Ω, S, μ, f, F)))
		agreeG := a.Have(
			"the representative G agrees with g almost everywhere",
			"complex_measurable(Ω, S, G) ∧ measure_ae_eq(Ω, S, μ, G, g)",
			By(measure, gIn, inG, almost_everywhere_function.AEClassMember.At(Ω, S, μ, g, G)))
		productsAgree := a.Have(
			"so the two products agree almost everywhere",
			"measure_ae_eq(Ω, S, μ, «Product»(F, G), «Product»(f, g))",
			By(
				measure,
				agreeF,
				agreeG,
				measure_space.AEOperation.At(Ω, S, μ, F, f, G, g,
					a.TermAs[Op[Complex]]("λx:complex. λy:complex. x * conj(y)"))))
		sigma := measure_space.MeasureSigmaAlgebra.Read(measure)
		selectedMeasurable := a.Have(
			"the product of the chosen representatives is measurable",
			"complex_measurable(Ω, S, «Product»(F, G))",
			By(
				sigma,
				agreeF,
				agreeG,
				complex_measure_integral.ComplexMeasurableConj.At(Ω, S, G),
				complex_measure_integral.ComplexMeasurableMul.At(Ω, S, F,
					a.TermAs[Fun[A, Complex]]("λx:A. conj(G(x))"))))
		measurable := a.Have(
			"the given functions are measurable",
			"complex_measurable(Ω, S, f) ∧ complex_measurable(Ω, S, g)",
			BySets(fIn, gIn, almost_everywhere_function.MeasurableFunctionsDef.At(Ω, S)))
		productMeasurable := a.Have(
			"the product of the given functions is measurable",
			"complex_measurable(Ω, S, «Product»(f, g))",
			By(
				sigma,
				measurable,
				complex_measure_integral.ComplexMeasurableConj.At(Ω, S, g),
				complex_measure_integral.ComplexMeasurableMul.At(Ω, S, f,
					a.TermAs[Fun[A, Complex]]("λx:A. conj(g(x))"))))
		a.Show(
			"almost everywhere equal products have equal complex integrals",
			Simp(Fwd(L2FunctionInnerDef)),
			By(
				measure,
				productsAgree,
				selectedMeasurable,
				productMeasurable,
				complex_measure_integral.ComplexIntegralAE.At(Ω, S, μ,
					a.TermAs[Fun[A, Complex]]("«Product»(F, G)"), a.TermAs[Fun[A, Complex]]("«Product»(f, g)"))))
	}),
})}
