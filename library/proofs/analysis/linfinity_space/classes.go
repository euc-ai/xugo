// classes.go — the class layer of L∞ and its inclusion into Lᵖ. L∞ is the
// quotient of the essentially bounded functions by the null functions, and
// its classes are classes of the one almost-everywhere quotient every Lᵖ
// shares. The members here pass the function layer of linfinity.go to
// classes through a representative: completeness passes to the quotient,
// every class has a representative, the norm of a class is the essential
// supremum of its representative, and on a finite measure L∞ lies in each
// Lᵖ.

package linfinity_space

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/function_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/submodule"
	"github.com/euc-ai/xugo/library/proofs/analysis/hilbert_space"
	"github.com/euc-ai/xugo/library/proofs/analysis/lp_quotient"
	"github.com/euc-ai/xugo/library/proofs/analysis/lp_space"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_abs"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_field"
	"github.com/euc-ai/xugo/library/proofs/measure/almost_everywhere_function"
	"github.com/euc-ai/xugo/library/proofs/measure/measure_space"
	"github.com/euc-ai/xugo/library/proofs/measure/nonneg_integral"
	"github.com/euc-ai/xugo/library/proofs/real/extended_nonneg_real"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_field"
	"github.com/euc-ai/xugo/library/proofs/real/real_rpow"
	"github.com/euc-ai/xugo/library/proofs/real/tower/real_construction"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/sigma_algebra"
	"github.com/euc-ai/xugo/library/registry"
)

// LInfinityBanach gives completeness of the essential-supremum norm and
// identifies each L∞ class with a class of the ambient almost-everywhere
// quotient.
var LInfinityBanach = lInfinityBanachThm{family.Add(registry.ProofEntry{
	Name: "LInfinityBanach",
	Key:  "prop_ca850cbc5b296410",
	Build: family.Theorem(Statement{
		Binders:    "∀Ω:set(A). ∀S:set(set(A)). ∀μ:(set(A) → extended_nonneg_real).",
		Hypotheses: []string{"measure_on(Ω, S, μ)"},
		Conclusion: "complex_banach_space(linfinity_module(Ω, S, μ), linfinity_norm(Ω, S, μ)) ∧ " +
			"linfinity_module(Ω, S, μ).carrier ⊆ ae_module(Ω, S, μ).carrier",
		Abbrev: Abbrev{
			{Name: "v", Text: "«essSupNorm»(Ω, S, μ)"},
			{Name: "d", Text: "norm_distance(linfinity_function_module(Ω, S, μ), «v»)"},
		},
	}, func(
		a *Argument,
		Ω *Expr[Set[A]],
		S *Expr[Set[Set[A]]],
		μ *Arrow[Set[A], ExtendedNonnegReal],
		measure Fact,
	) {
		M := a.TermAs[module_record.ModuleOps[Complex, Fun[A, Complex]]](
			"linfinity_function_module(Ω, S, μ)")
		v := a.TermAs[Fun[Fun[A, Complex], Real]]("«v»")
		seminorm := a.Have(
			"the essential supremum gives a seminorm with kernel the null functions",
			"complex_seminorm(linfinity_function_module(Ω, S, μ), «v») ∧ "+
				"seminorm_kernel(linfinity_function_module(Ω, S, μ), «v») = null_functions(Ω, S, μ)",
			By(measure, LInfinitySeminorm.At(Ω, S, μ)))
		restriction := a.Have(
			"the restriction keeps the ambient addition on the essentially bounded functions",
			"linfinity_function_module(Ω, S, μ).carrier = linfinity_functions(Ω, S, μ) ∧ "+
				"linfinity_function_module(Ω, S, μ).add = measurable_function_module(Ω, S).add",
			Simp(Fwd(lp_space.LInfinityFunctionModuleDef), Fwd(module_record.RestrictModuleFields)),
			Basic())
		a.Do(SplitConj(
			Case(
				"completeness for the essential-supremum seminorm passes to the quotient",
				Derive(func(b *Argument) {
					difference := b.Have(
						"subtraction of essentially bounded functions is pointwise",
						"∀u w:(A → complex). "+
							"    linfinity_function_module(Ω, S, μ).add(u, linfinity_function_module(Ω, S, μ).neg(w)) = "+
							"    λx:A. u(x) - w(x)",
						Simp(
							Fwd(lp_space.LInfinityFunctionModuleDef),
							Fwd(almost_everywhere_function.MeasurableFunctionModuleDef),
							Fwd(complex_field.ComplexRingDef),
							Fwd(complex_field.ComplexSubDef),
							Fwd(module_record.RestrictModuleFields),
							Fwd(module_record.ModAddDef),
							Fwd(module_record.ModNegDef),
							Fwd(function_module.FunAddDef),
							Fwd(function_module.FunNegDef)),
						Basic())
					pointwiseLimits := b.Have(
						"Cauchy sequences have essentially bounded limits in the seminorm of pointwise differences",
						Statement{
							Binders:    "∀f:(num → A → complex).",
							Hypotheses: []string{"metric_cauchy(linfinity_function_module(Ω, S, μ).carrier, «d», f)"},
							Conclusion: "∃g:(A → complex). " +
								"    g ∈ linfinity_functions(Ω, S, μ) ∧ (λn:num. «v»(λx:A. f(n, x) - g(x))) ⟶ &0",
						},
						By(measure, LInfinitySeminorm.At(Ω, S, μ)))
					limits := b.Have(
						"the limits are limits for subtraction in the module",
						Statement{
							Binders:    "∀f:(num → A → complex).",
							Hypotheses: []string{"metric_cauchy(linfinity_function_module(Ω, S, μ).carrier, «d», f)"},
							Conclusion: "∃g:(A → complex). " +
								"    g ∈ linfinity_function_module(Ω, S, μ).carrier ∧ " +
								"    (λn:num. " +
								"        «v»(linfinity_function_module(Ω, S, μ).add(f(n), " +
								"                linfinity_function_module(Ω, S, μ).neg(g)))) ⟶ " +
								"    &0",
						},
						Derive(func(c *Argument) {
							f := c.FixAs[Fun2[Nat, A, Complex]]("f")
							cauchy := c.Assume()
							g, limit := c.ObtainAs[Fun[A, Complex]](
								"choose an essentially bounded limit",
								"∃g:(A → complex). g ∈ linfinity_functions(Ω, S, μ) ∧ (λn:num. «v»(λx:A. f(n, x) - g(x))) ⟶ &0",
								By(cauchy, pointwiseLimits.At(f)))
							sameDistances := c.Have(
								"the seminorm differences agree term by term",
								"(λn:num. "+
									"    «v»(linfinity_function_module(Ω, S, μ).add(f(n), "+
									"            linfinity_function_module(Ω, S, μ).neg(g)))) = "+
									"(λn:num. «v»(λx:A. f(n, x) - g(x)))",
								Funext(),
								Derive(func(e *Argument) {
									e.FixAs[Nat]("n")
									e.Show(
										"pointwise subtraction gives the same argument of the seminorm",
										By(Normalized, difference.At(e.TermAs[Fun[A, Complex]]("f(n)"), g)))
								}))
							c.Take(g)
							c.Show(
								"g belongs to the module and is a limit for its seminorm",
								By(restriction, sameDistances, limit))
						}))
					sameNorm := b.Have(
						"both norms are induced by the essential-supremum seminorm",
						"linfinity_norm(Ω, S, μ) = quotient_norm(«v»)",
						Funext(),
						Simp(Fwd(lp_space.LInfinityNormDef), Fwd(hilbert_space.QuotientNormDef)),
						Basic())
					b.Show(
						"the seminorm quotient is a Banach space",
						By(
							limits,
							sameNorm,
							seminorm,
							hilbert_space.SeminormQuotientComplete.At(M, v),
							lp_space.LInfinityModuleDef.At(Ω, S, μ)))
				})),
			Case(
				"a coset of an essentially bounded function is a coset of a measurable function",
				Derive(func(b *Argument) {
					nulls := b.TermAs[Set[Fun[A, Complex]]]("null_functions(Ω, S, μ)")
					boundedCarrier := b.TermAs[Set[Fun[A, Complex]]]("linfinity_function_module(Ω, S, μ).carrier")
					ambientCarrier := b.TermAs[Set[Fun[A, Complex]]]("measurable_function_module(Ω, S).carrier")
					sigma := measure_space.MeasureSigmaAlgebra.Read(measure)
					modules := b.Conjuncts(
						b.Have(
							"both representative carriers are complex modules",
							"module_on(complex_ring, linfinity_function_module(Ω, S, μ)) ∧ "+
								"module_on(complex_ring, measurable_function_module(Ω, S))",
							By(
								sigma,
								seminorm,
								hilbert_space.SeminormDef.At(M, v),
								almost_everywhere_function.MeasurableFunctionModule.At(Ω, S))),
						"the essentially bounded functions form a complex module",
						"the measurable functions form a complex module")
					inclusions := b.Have(
						"the null functions are essentially bounded, and the bounded carrier lies in the ambient carrier",
						"null_functions(Ω, S, μ) ⊆ linfinity_function_module(Ω, S, μ).carrier ∧ "+
							"linfinity_function_module(Ω, S, μ).carrier ⊆ measurable_function_module(Ω, S).carrier ∧ "+
							"null_functions(Ω, S, μ) ⊆ measurable_function_module(Ω, S).carrier",
						BySets(
							seminorm,
							hilbert_space.SeminormKernelDef.At(M, v),
							lp_space.LInfinityFunctionsDef.At(Ω, S, μ)))
					b.Show(
						"each class of L∞ is the coset of an essentially bounded u, and u is measurable",
						Simp(
							Fwd(lp_space.LInfinityModuleDef),
							Fwd(almost_everywhere_function.AEModuleDef),
							Fwd(set_basic.SubsetDef)),
						By(
							restriction,
							inclusions,
							set_basic.SubsetDef.At(boundedCarrier, ambientCarrier),
							submodule.QuotientCarrierCoset.Read(modules[0]).AsFact().At(nulls),
							submodule.QuotientCarrierCoset.Read(modules[1]).AsFact().At(nulls)))
				})),
		))
	}),
})}

// LInfinityClassRepresentative — every class of L∞ is the almost-everywhere
// class of an essentially bounded function. A class of the quotient is the
// coset of an essentially bounded function f modulo the null functions, and
// that coset is the almost-everywhere class of f: f vanishes off Ω, so the
// extension by zero that defines the class leaves it unchanged.
var LInfinityClassRepresentative = lInfinityClassRepresentativeThm{family.Add(registry.ProofEntry{
	Name: "LInfinityClassRepresentative",
	Key:  "prop_da6a0a74ca8ad1d4",
	Build: family.Theorem(Statement{
		Binders: "∀Ω:set(A). ∀S:set(set(A)). ∀μ:(set(A) → extended_nonneg_real). ∀Q:set(A → complex).",
		Hypotheses: []string{
			"measure_on(Ω, S, μ)",
			"Q ∈ linfinity_module(Ω, S, μ).carrier",
		},
		Conclusion: "∃f:(A → complex). f ∈ linfinity_functions(Ω, S, μ) ∧ Q = ae_class(Ω, S, μ, f)",
		Abbrev: Abbrev{
			{Name: "v", Text: "«essSupNorm»(Ω, S, μ)"},
		},
	}, func(
		a *Argument,
		Ω *Expr[Set[A]],
		S *Expr[Set[Set[A]]],
		μ *Arrow[Set[A], ExtendedNonnegReal],
		Q *Expr[Set[Fun[A, Complex]]],
		measure, inLInfinity Fact,
	) {
		M := a.TermAs[module_record.ModuleOps[Complex, Fun[A, Complex]]](
			"linfinity_function_module(Ω, S, μ)")
		v := a.TermAs[Fun[Fun[A, Complex], Real]]("«v»")
		nulls := a.TermAs[Set[Fun[A, Complex]]]("null_functions(Ω, S, μ)")
		seminorm := a.Have(
			"the essential supremum gives a seminorm with the null functions as its kernel",
			"complex_seminorm(linfinity_function_module(Ω, S, μ), «v») ∧ "+
				"seminorm_kernel(linfinity_function_module(Ω, S, μ), «v») = null_functions(Ω, S, μ)",
			By(measure, LInfinitySeminorm.At(Ω, S, μ)))
		restriction := a.Have(
			"the restriction keeps the ambient addition on the essentially bounded functions",
			"linfinity_function_module(Ω, S, μ).carrier = linfinity_functions(Ω, S, μ) ∧ "+
				"linfinity_function_module(Ω, S, μ).add = measurable_function_module(Ω, S).add",
			Simp(Fwd(lp_space.LInfinityFunctionModuleDef), Fwd(module_record.RestrictModuleFields)),
			Basic())
		modules := a.Have(
			"the essentially bounded functions form a complex module",
			"module_on(complex_ring, linfinity_function_module(Ω, S, μ))",
			By(seminorm, hilbert_space.SeminormDef.At(M, v)))
		nullsIn := a.Have(
			"the null functions are essentially bounded",
			"null_functions(Ω, S, μ) ⊆ linfinity_function_module(Ω, S, μ).carrier",
			BySets(seminorm, hilbert_space.SeminormKernelDef.At(M, v)))
		f, coset := a.ObtainAs[Fun[A, Complex]](
			"so Q, a class of the quotient by the null functions, is the coset of an essentially bounded f",
			"∃f:(A → complex). "+
				"    Q = left_coset(linfinity_function_module(Ω, S, μ).add, f, null_functions(Ω, S, μ)) ∧ "+
				"    f ∈ linfinity_functions(Ω, S, μ)",
			By(
				inLInfinity,
				nullsIn,
				restriction,
				lp_space.LInfinityModuleDef.At(Ω, S, μ),
				submodule.QuotientCarrierCoset.Read(modules).At(nulls, Q)))
		a.Take(f)
		a.Show(
			"and f is measurable, so its coset is its almost-everywhere class",
			BySets(
				coset,
				restriction,
				lp_space.LInfinityFunctionsDef.At(Ω, S, μ),
				almost_everywhere_function.AEClassCoset.At(Ω, S, μ, f)))
	}),
})}

// LInfinityNormClass — the almost-everywhere class of an essentially bounded
// function f is a class of L∞, and its norm is the essential supremum of f.
// Restricting to the essentially bounded functions preserves addition, so the
// coset of f modulo the null functions is its class, which the quotient
// projection puts in L∞, and the quotient norm of the essential-supremum
// seminorm evaluates on that coset at f.
var LInfinityNormClass = lInfinityNormClassThm{family.Add(registry.ProofEntry{
	Name: "LInfinityNormClass",
	Key:  "prop_212b0a9a42f1f272",
	Build: family.Theorem(Statement{
		Binders: "∀Ω:set(A). ∀S:set(set(A)). ∀μ:(set(A) → extended_nonneg_real). ∀f:(A → complex).",
		Hypotheses: []string{
			"measure_on(Ω, S, μ)",
			"f ∈ linfinity_functions(Ω, S, μ)",
		},
		Conclusion: "ae_class(Ω, S, μ, f) ∈ linfinity_module(Ω, S, μ).carrier ∧ " +
			"linfinity_norm(Ω, S, μ, ae_class(Ω, S, μ, f)) = «essSupNorm»(Ω, S, μ, f)",
		Abbrev: Abbrev{
			{Name: "v", Text: "«essSupNorm»(Ω, S, μ)"},
			{Name: "Q", Text: "quotient_module(linfinity_function_module(Ω, S, μ), null_functions(Ω, S, μ))"},
			{Name: "π", Text: "coset_map(linfinity_function_module(Ω, S, μ).add, null_functions(Ω, S, μ))"},
			{Name: "C", Text: "left_coset(linfinity_function_module(Ω, S, μ).add, f, null_functions(Ω, S, μ))"},
		},
	}, func(
		a *Argument,
		Ω *Expr[Set[A]],
		S *Expr[Set[Set[A]]],
		μ *Arrow[Set[A], ExtendedNonnegReal],
		f *Arrow[A, Complex],
		measure, bounded Fact,
	) {
		M := a.TermAs[module_record.ModuleOps[Complex, Fun[A, Complex]]](
			"linfinity_function_module(Ω, S, μ)")
		v := a.TermAs[Fun[Fun[A, Complex], Real]]("«v»")
		nulls := a.TermAs[Set[Fun[A, Complex]]]("null_functions(Ω, S, μ)")
		seminorm := a.Have(
			"the essential supremum gives a seminorm with the null functions as its kernel",
			"complex_seminorm(linfinity_function_module(Ω, S, μ), «v») ∧ "+
				"seminorm_kernel(linfinity_function_module(Ω, S, μ), «v») = null_functions(Ω, S, μ)",
			By(measure, LInfinitySeminorm.At(Ω, S, μ)))
		restriction := a.Have(
			"the restriction keeps the ambient addition on the essentially bounded functions",
			"linfinity_function_module(Ω, S, μ).carrier = linfinity_functions(Ω, S, μ) ∧ "+
				"linfinity_function_module(Ω, S, μ).add = measurable_function_module(Ω, S).add",
			Simp(Fwd(lp_space.LInfinityFunctionModuleDef), Fwd(module_record.RestrictModuleFields)),
			Basic())
		sameClass := a.Have(
			"f is measurable, so its almost-everywhere class is its coset in the restricted module",
			"ae_class(Ω, S, μ, f) = «C»",
			BySets(
				bounded,
				restriction,
				lp_space.LInfinityFunctionsDef.At(Ω, S, μ),
				almost_everywhere_function.AEClassCoset.At(Ω, S, μ, f)))
		inCarrier := a.Have(
			"f belongs to the restricted module",
			"f ∈ linfinity_function_module(Ω, S, μ).carrier",
			By(bounded, restriction))
		quotient := a.Have(
			"the null functions form a submodule and the quotient norm evaluates on the coset at f",
			"submodule(complex_ring, linfinity_function_module(Ω, S, μ), null_functions(Ω, S, μ)) ∧ "+
				"quotient_norm(«v», «C») = «v»(f)",
			By(inCarrier, seminorm, hilbert_space.SeminormQuotientNormed.At(M, v)))
		projection := a.Have(
			"the coset map is the quotient projection",
			"module_homomorphism(complex_ring, linfinity_function_module(Ω, S, μ), «Q», «π»)",
			By(
				seminorm,
				quotient,
				hilbert_space.SeminormDef.At(M, v),
				module_homomorphism.ProjectionHom.At(
					a.TermAs[module_record.RingOps[Complex]]("complex_ring"), M, nulls)))
		projected := a.Have(
			"the projection sends f into the quotient carrier",
			"«π»(f) ∈ «Q».carrier",
			By(inCarrier, module_homomorphism.HomIn.Read(projection).AsFact().At(f)))
		cosetIn := a.Simplified(projected, Fwd(group.CosetMapDef))
		inQuotient := a.Have(
			"so the class of f, its projected coset, lies in L∞",
			"ae_class(Ω, S, μ, f) ∈ linfinity_module(Ω, S, μ).carrier",
			By(sameClass, cosetIn, lp_space.LInfinityModuleDef.At(Ω, S, μ)))
		a.Show(
			"and its norm is the quotient norm on the coset of f",
			By(
				inQuotient,
				sameClass,
				quotient,
				lp_space.LInfinityNormDef.At(Ω, S, μ, a.TermAs[Set[Fun[A, Complex]]]("ae_class(Ω, S, μ, f)")),
				hilbert_space.QuotientNormDef.At(v, a.TermAs[Set[Fun[A, Complex]]]("«C»"))))
	}),
})}

// LInfinityToLp bounds the Lp norm by the essential-supremum norm times the
// pth root of the total mass. Both norms are evaluated on the same class.
var LInfinityToLp = lInfinityToLpThm{family.Add(registry.ProofEntry{
	Name:    "LInfinityToLp",
	Reading: "Finiteness of μ is load-bearing, since extended_to_real reads infinity as zero.",
	Key:     "prop_d7d348a530bc0669",
	Build: family.Sections(Statement{
		Binders: "∀Ω:set(A). ∀S:set(set(A)). ∀μ:(set(A) → extended_nonneg_real). ∀p:real.",
		Hypotheses: []string{
			"finite_measure_on(Ω, S, μ)",
			"&1 ≤ p",
		},
		Conclusion: "linfinity_module(Ω, S, μ).carrier ⊆ lp_module(Ω, S, μ, p).carrier ∧ " +
			"(∀Q:set(A → complex). " +
			"    Q ∈ linfinity_module(Ω, S, μ).carrier ⇒ " +
			"    lp_norm(Ω, S, μ, p, Q) ≤ " +
			"    real_rpow(extended_to_real(μ(Ω)), real_inv(p)) * linfinity_norm(Ω, S, μ, Q))",
	},
		func(ctx *Script, headline string) *GoalStackNode {
			boundedIntegral := ctx.Lemma(Statement{
				Binders: "∀Ω:set(A). " +
					"∀S:set(set(A)). " +
					"∀μ:(set(A) → extended_nonneg_real). " +
					"∀u:(A → extended_nonneg_real). " +
					"∀c:extended_nonneg_real.",
				Hypotheses: []string{
					"measure_on(Ω, S, μ)",
					"measure_ae(Ω, S, μ, λx:A. u(x) ≤ c)",
				},
				Conclusion: "nonneg_integral(Ω, S, μ, u) ≤ c * μ(Ω)",
			},
				func(
					a *Argument,
					Ω *Expr[Set[A]],
					S *Expr[Set[Set[A]]],
					μ *Arrow[Set[A], ExtendedNonnegReal],
					u *Arrow[A, ExtendedNonnegReal],
					c *Expr[ExtendedNonnegReal],
					measure, bounded Fact,
				) {
					capped := a.TermAs[Fun[A, ExtendedNonnegReal]]("λx:A. COND(u(x) ≤ c, u(x), c)")
					indicator := a.TermAs[Fun[A, ExtendedNonnegReal]]("λx:A. COND(x ∈ Ω, c, extended_of_real(&0))")
					unchanged := a.Have(
						"where u is at most c, capping u at c leaves it unchanged",
						"∀x:A. x ∈ Ω ∧ u(x) ≤ c ⇒ u(x) = COND(u(x) ≤ c, u(x), c)",
						Derive(func(b *Argument) {
							b.FixAs[A]("x")
							below := b.Assume()
							b.Show(
								"the condition holds, so the cap takes the value u(x)",
								By(below))
						}))
					sameAE := a.Have(
						"so u and its cap agree almost everywhere",
						"measure_ae_eq(Ω, S, μ, u, λx:A. COND(u(x) ≤ c, u(x), c))",
						By(
							bounded,
							unchanged,
							measure_space.AEMono.At(
								Ω,
								S,
								μ,
								a.TermAs[Set[A]]("λx:A. u(x) ≤ c"),
								a.TermAs[Set[A]]("λx:A. u(x) = COND(u(x) ≤ c, u(x), c)")),
							measure_space.AEEqualDef.At(Ω, S, μ, u, capped)))
					belowIndicator := a.Have(
						"on Ω the cap is at most c, the value there of c times the indicator of Ω",
						"∀x:A. x ∈ Ω ⇒ COND(u(x) ≤ c, u(x), c) ≤ COND(x ∈ Ω, c, extended_of_real(&0))",
						Derive(func(b *Argument) {
							b.FixAs[A]("x")
							inΩ := b.Assume()
							b.Cases(b.Term("u(x) ≤ c"))
							b.When(
								"where u(x) is at most c, the cap is u(x)",
								func(d *Argument, below Fact) {
									d.Show(
										"and u(x) is at most c",
										By(inΩ, below))
								})
							b.Otherwise(
								"where u(x) exceeds c, the cap is c",
								func(d *Argument, above Fact) {
									d.Show(
										"and c is at most itself",
										By(inΩ, above, extended_nonneg_real.LeRefl.At(c)))
								})
						}))
					measurableΩ := a.Have(
						"Ω is measurable",
						"Ω ∈ S",
						By(measure_space.MeasureSigmaAlgebra.Read(measure), sigma_algebra.SigmaAlgebraOnDef.At(Ω, S)))
					sameIntegral := a.Have(
						"functions equal almost everywhere have the same integral",
						"nonneg_integral(Ω, S, μ, u) = nonneg_integral(Ω, S, μ, λx:A. COND(u(x) ≤ c, u(x), c))",
						By(measure, sameAE, nonneg_integral.NonnegIntegralAE.At(Ω, S, μ, u, capped)))
					monotone := a.Have(
						"the integral is monotone, so the cap integrates to at most c times the indicator of Ω",
						"nonneg_integral(Ω, S, μ, λx:A. COND(u(x) ≤ c, u(x), c)) ≤ "+
							"nonneg_integral(Ω, S, μ, λx:A. COND(x ∈ Ω, c, extended_of_real(&0)))",
						By(belowIndicator, nonneg_integral.NonnegIntegralMono.At(Ω, S, μ, capped, indicator)))
					a.Show(
						"which integrates to c μ(Ω)",
						By(
							measure,
							measurableΩ,
							sameIntegral,
							monotone,
							nonneg_integral.NonnegIntegralIndicator.At(Ω, S, μ, Ω, c)))
				})
			representativeEstimate := ctx.Lemma(Statement{
				Binders: "∀Ω:set(A). " +
					"∀S:set(set(A)). " +
					"∀μ:(set(A) → extended_nonneg_real). " +
					"∀p:real. " +
					"∀f:(A → complex).",
				Hypotheses: []string{
					"finite_measure_on(Ω, S, μ)",
					"&0 < p",
					"f ∈ linfinity_functions(Ω, S, μ)",
				},
				Conclusion: "f ∈ lp_functions(Ω, S, μ, p) ∧ " +
					"lp_seminorm(Ω, S, μ, p, f) ≤ " +
					"real_rpow(extended_to_real(μ(Ω)), real_inv(p)) * «essSupNorm»(Ω, S, μ, f)",
			},
				func(
					a *Argument,
					Ω *Expr[Set[A]],
					S *Expr[Set[Set[A]]],
					μ *Arrow[Set[A], ExtendedNonnegReal],
					p *Expr[Real],
					f *Arrow[A, Complex],
					finite, positive, bounded Fact,
				) {
					supremum := a.TermAs[ExtendedNonnegReal]("essential_sup(Ω, S, μ, f)")
					M := a.TermAs[Real]("«essSupNorm»(Ω, S, μ, f)")
					Mp := a.TermAs[Real]("real_rpow(«essSupNorm»(Ω, S, μ, f), p)")
					mass := a.TermAs[Real]("extended_to_real(μ(Ω))")
					product := a.TermAs[Real](
						"real_rpow(«essSupNorm»(Ω, S, μ, f), p) * extended_to_real(μ(Ω))")
					integral := a.TermAs[ExtendedNonnegReal]("«absPowIntegral»(Ω, S, μ, p, f)")
					inverseP := a.TermAs[Real]("real_inv(p)")
					finiteMass := a.Have(
						"μ is a measure of finite total mass",
						"measure_on(Ω, S, μ) ∧ μ(Ω) ≠ extended_infinity",
						By(finite, measure_space.FiniteMeasureDef.At(Ω, S, μ)))
					members := a.Have(
						"f is measurable with a finite essential supremum M",
						"f ∈ measurable_functions(Ω, S) ∧ essential_sup(Ω, S, μ, f) ≠ extended_infinity",
						BySets(bounded, lp_space.LInfinityFunctionsDef.At(Ω, S, μ)))
					boundAE := a.Have(
						"so |f| is at most M almost everywhere",
						"measure_ae(Ω, S, μ, λx:A. |f(x)| ≤ «essSupNorm»(Ω, S, μ, f))",
						By(finiteMass, members, lp_space.EssentialSupBound.At(Ω, S, μ, f)))
					pointwise := a.Have(
						"where |f(x)| is at most M, its pth power is at most the pth power of M",
						Statement{
							Binders: "∀x:A.",
							Hypotheses: []string{
								"x ∈ Ω",
								"|f(x)| ≤ «essSupNorm»(Ω, S, μ, f)",
							},
							Conclusion: "extended_of_real(«absPow»(p, f, x)) ≤ " +
								"extended_of_real(real_rpow(«essSupNorm»(Ω, S, μ, f), p))",
						},
						Derive(func(b *Argument) {
							x := b.FixAs[A]("x")
							below := b.Assume()
							modulus := b.TermAs[Real]("|f(x)|")
							b.Show(
								"the positive power p preserves the order of nonnegative bases, and so does the embedding",
								By(
									below,
									positive,
									complex_abs.AbsNonneg.At(f.Apply(x)),
									real_rpow.RpowLessEqBase.At(modulus, M, p),
									extended_nonneg_real.OfRealMono.At(b.TermAs[Real]("real_rpow(|f(x)|, p)"), Mp)))
						}))
					powerAE := a.Have(
						"so the pth power of |f| is at most that of M almost everywhere",
						"measure_ae(Ω, "+
							"    S, "+
							"    μ, "+
							"    λx:A. "+
							"        extended_of_real(«absPow»(p, f, x)) ≤ "+
							"        extended_of_real(real_rpow(«essSupNorm»(Ω, S, μ, f), p)))",
						By(
							boundAE,
							pointwise,
							measure_space.AEMono.At(
								Ω,
								S,
								μ,
								a.TermAs[Set[A]]("λx:A. |f(x)| ≤ «essSupNorm»(Ω, S, μ, f)"),
								a.TermAs[Set[A]](
									"λx:A. "+
										"    extended_of_real(«absPow»(p, f, x)) ≤ "+
										"    extended_of_real(real_rpow(«essSupNorm»(Ω, S, μ, f), p))"))))
					integralBound := a.Have(
						"bound the power integral by the pth power of M times the mass",
						"«absPowIntegral»(Ω, S, μ, p, f) ≤ extended_of_real(real_rpow(«essSupNorm»(Ω, S, μ, f), p)) * μ(Ω)",
						By(
							finiteMass,
							powerAE,
							At(
								boundedIntegral,
								Ω,
								S,
								μ,
								a.TermAs[Fun[A, ExtendedNonnegReal]]("λx:A. extended_of_real(«absPow»(p, f, x))"),
								a.TermAs[ExtendedNonnegReal](
									"extended_of_real(real_rpow(«essSupNorm»(Ω, S, μ, f), p))"))))
					nonnegative := a.Have(
						"M, its pth power and the mass are nonnegative",
						"&0 ≤ «essSupNorm»(Ω, S, μ, f) ∧ "+
							"&0 ≤ real_rpow(«essSupNorm»(Ω, S, μ, f), p) ∧ "+
							"&0 ≤ extended_to_real(μ(Ω))",
						By(
							extended_nonneg_real.ToRealNonneg.At(supremum),
							extended_nonneg_real.ToRealNonneg.At(a.TermAs[ExtendedNonnegReal]("μ(Ω)")),
							real_rpow.RpowNonneg.At(M, p)))
					embedded := a.Have(
						"the finite mass makes the upper bound the image of a real product",
						"extended_of_real(real_rpow(«essSupNorm»(Ω, S, μ, f), p)) * μ(Ω) = "+
							"extended_of_real(real_rpow(«essSupNorm»(Ω, S, μ, f), p) * extended_to_real(μ(Ω)))",
						By(
							nonnegative,
							finiteMass,
							extended_nonneg_real.OfRealToReal.At(a.TermAs[ExtendedNonnegReal]("μ(Ω)")),
							extended_nonneg_real.OfRealMul.At(Mp, mass)))
					productNonneg := a.Have(
						"the real product is nonnegative",
						"&0 ≤ real_rpow(«essSupNorm»(Ω, S, μ, f), p) * extended_to_real(μ(Ω))",
						ByArith(nonnegative))
					finiteIntegral := a.Have(
						"so the power integral is finite, its real value at most that product",
						"«absPowIntegral»(Ω, S, μ, p, f) ≠ extended_infinity ∧ "+
							"extended_to_real(«absPowIntegral»(Ω, S, μ, p, f)) ≤ "+
							"real_rpow(«essSupNorm»(Ω, S, μ, f), p) * extended_to_real(μ(Ω))",
						By(
							integralBound,
							embedded,
							productNonneg,
							extended_nonneg_real.LeOfRealFinite.At(integral, product)))
					inversePositive := a.Have(
						"1/p is positive",
						"&0 < real_inv(p)",
						By(positive, real_order_field.InvPos.At(p)))
					inLp := a.Have(
						"a measurable f with finite power integral is in Lᵖ",
						"f ∈ lp_functions(Ω, S, μ, p)",
						BySets(members, finiteIntegral, lp_space.LpFunctionsDef.At(Ω, S, μ, p)))
					root := a.Have(
						"the (1/p)th power preserves the integral bound",
						"real_rpow(extended_to_real(«absPowIntegral»(Ω, S, μ, p, f)), real_inv(p)) ≤ "+
							"real_rpow(real_rpow(«essSupNorm»(Ω, S, μ, f), p) * extended_to_real(μ(Ω)), real_inv(p))",
						By(
							finiteIntegral,
							inversePositive,
							extended_nonneg_real.ToRealNonneg.At(integral),
							real_rpow.RpowLessEqBase.At(
								a.TermAs[Real]("extended_to_real(«absPowIntegral»(Ω, S, μ, p, f))"),
								product,
								inverseP)))
					reciprocal := a.Have(
						"p and 1/p are reciprocal",
						"p * real_inv(p) = &1",
						ByArith(positive, real_construction.MulLeftInverse.At(p)))
					rootOfPower := a.Have(
						"the (1/p)th power undoes the pth power of M",
						"real_rpow(real_rpow(«essSupNorm»(Ω, S, μ, f), p), real_inv(p)) = «essSupNorm»(Ω, S, μ, f)",
						By(nonnegative, reciprocal, real_rpow.RpowRpow.At(M, p, inverseP), real_rpow.RpowOneExponent.At(M)))
					splitRoot := a.Have(
						"the root of the product is the product of the roots",
						"real_rpow(real_rpow(«essSupNorm»(Ω, S, μ, f), p) * extended_to_real(μ(Ω)), real_inv(p)) = "+
							"real_rpow(extended_to_real(μ(Ω)), real_inv(p)) * «essSupNorm»(Ω, S, μ, f)",
						ByArith(nonnegative, rootOfPower, real_rpow.RpowMulBase.At(Mp, mass, inverseP)))
					a.Show(
						"the Lᵖ seminorm is that root of the power integral",
						Simp(Fwd(lp_space.LpSeminormDef)),
						By(inLp, root, splitRoot))
				})
			return ctx.Theorem(headline,
				func(
					a *Argument,
					Ω *Expr[Set[A]],
					S *Expr[Set[Set[A]]],
					μ *Arrow[Set[A], ExtendedNonnegReal],
					p *Expr[Real],
					finite, atLeastOne Fact,
				) {
					measure := a.Have(
						"a finite measure is a measure",
						"measure_on(Ω, S, μ)",
						By(finite, measure_space.FiniteMeasureDef.At(Ω, S, μ)))
					positive := a.Have(
						"p is positive",
						"&0 < p",
						ByArith(atLeastOne))
					classes := a.Have(
						"every class of L∞ lies in Lᵖ, with the norm bound",
						Statement{
							Binders: "∀Q:set(A → complex).",
							Hypotheses: []string{
								"Q ∈ linfinity_module(Ω, S, μ).carrier",
							},
							Conclusion: "Q ∈ lp_module(Ω, S, μ, p).carrier ∧ " +
								"lp_norm(Ω, S, μ, p, Q) ≤ " +
								"real_rpow(extended_to_real(μ(Ω)), real_inv(p)) * linfinity_norm(Ω, S, μ, Q)",
						},
						Derive(func(b *Argument) {
							Q := b.FixAs[Set[Fun[A, Complex]]]("Q")
							member := b.Assume()
							f, representative := b.ObtainAs[Fun[A, Complex]](
								"choose an essentially bounded representative f of the class",
								"∃f:(A → complex). f ∈ linfinity_functions(Ω, S, μ) ∧ Q = ae_class(Ω, S, μ, f)",
								By(measure, member, LInfinityClassRepresentative.At(Ω, S, μ, Q)))
							estimate := b.Have(
								"f lies in Lᵖ, its seminorm bounded by the root of the mass times its essential supremum",
								"f ∈ lp_functions(Ω, S, μ, p) ∧ "+
									"lp_seminorm(Ω, S, μ, p, f) ≤ "+
									"real_rpow(extended_to_real(μ(Ω)), real_inv(p)) * «essSupNorm»(Ω, S, μ, f)",
								By(finite, positive, representative, At(representativeEstimate, Ω, S, μ, p, f)))
							b.Show(
								"both norms of the class are those of its representative",
								By(
									Normalized,
									measure,
									atLeastOne,
									representative,
									estimate,
									lp_quotient.LpNormClass.At(Ω, S, μ, p, f),
									LInfinityNormClass.At(Ω, S, μ, f)))
						}))
					a.Show(
						"the inclusion is the first half of that",
						By(
							classes,
							set_basic.SubsetDef.At(
								a.TermAs[Set[Set[Fun[A, Complex]]]]("linfinity_module(Ω, S, μ).carrier"),
								a.TermAs[Set[Set[Fun[A, Complex]]]]("lp_module(Ω, S, μ, p).carrier"))))
				})
		}),
})}
