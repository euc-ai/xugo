// quotient.go — the class layer of Lᵖ. Each Lᵖ is the quotient of its
// function module by the null functions, and its classes are classes of the
// one almost-everywhere quotient. The members here pass the function layer
// to classes through a representative: the seminorm is the norm of a class,
// every class has a representative, the integral descends to L¹, Lᵖ is
// nested in L^q with the estimate LpSeminormNested proves on functions,
// completeness passes to the quotient, and the classes with a real
// representative form a real submodule.

package lp_quotient

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/function_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/hom_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/submodule"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/analysis/hilbert_space"
	"github.com/euc-ai/xugo/library/proofs/analysis/lp_space"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_abs"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_field"
	"github.com/euc-ai/xugo/library/proofs/measure/almost_everywhere_function"
	"github.com/euc-ai/xugo/library/proofs/measure/complex_measure_integral"
	"github.com/euc-ai/xugo/library/proofs/measure/measurable_function"
	"github.com/euc-ai/xugo/library/proofs/measure/measure_space"
	"github.com/euc-ai/xugo/library/proofs/measure/nonneg_integral"
	"github.com/euc-ai/xugo/library/proofs/real/extended_nonneg_real"
	"github.com/euc-ai/xugo/library/proofs/real/real_rpow"
	"github.com/euc-ai/xugo/library/proofs/real/tower/real_construction"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/measurable_space"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/proofs/sets/sigma_algebra"
	"github.com/euc-ai/xugo/library/proofs/topology/complete_metric"
	"github.com/euc-ai/xugo/library/registry"
)

// LpNormClass gives the norm of an almost-everywhere class from the seminorm
// of its representative. Restricting to p-integrable functions preserves
// addition, so the coset modulo the null functions is the ambient class.
var LpNormClass = lpNormClassThm{family.Add(registry.ProofEntry{
	Name: "LpNormClass",
	Key:  "prop_30b3317826c998ff",
	Build: family.Theorem(Statement{
		Binders: "∀Ω:set(A). " +
			"∀S:set(set(A)). " +
			"∀μ:(set(A) → extended_nonneg_real). " +
			"∀p:real. " +
			"∀f:(A → complex).",
		Hypotheses: []string{"measure_on(Ω, S, μ)", "&1 ≤ p", "f ∈ lp_functions(Ω, S, μ, p)"},
		Conclusion: "ae_class(Ω, S, μ, f) ∈ lp_module(Ω, S, μ, p).carrier ∧ " +
			"lp_norm(Ω, S, μ, p, ae_class(Ω, S, μ, f)) = lp_seminorm(Ω, S, μ, p, f)",
		Abbrev: Abbrev{
			{Name: "M", Text: "lp_function_module(Ω, S, μ, p)"},
			{Name: "v", Text: "lp_seminorm(Ω, S, μ, p)"},
			{Name: "Q", Text: "quotient_module(«M», null_functions(Ω, S, μ))"},
			{Name: "π", Text: "coset_map(«M».add, null_functions(Ω, S, μ))"},
			{Name: "C", Text: "left_coset(«M».add, f, null_functions(Ω, S, μ))"},
		},
	}, func(
		a *Argument,
		Ω *Expr[Set[A]],
		S *Expr[Set[Set[A]]],
		μ *Arrow[Set[A], ExtendedNonnegReal],
		p *Expr[Real],
		f *Arrow[A, Complex],
		measure, exponent, integrable Fact,
	) {
		M := a.TermAs[module_record.ModuleOps[Complex, Fun[A, Complex]]]("«M»")
		v := a.TermAs[Fun[Fun[A, Complex], Real]]("«v»")
		nulls := a.TermAs[Set[Fun[A, Complex]]]("null_functions(Ω, S, μ)")
		seminorm := a.Have(
			"the integral seminorm has the null functions as its kernel",
			"complex_seminorm(«M», «v») ∧ seminorm_kernel(«M», «v») = null_functions(Ω, S, μ)",
			By(exponent, measure, lp_space.LpSeminorm.At(Ω, S, μ, p)))
		restriction := a.Have(
			"the restriction keeps the ambient addition on the p-integrable functions",
			"«M».carrier = lp_functions(Ω, S, μ, p) ∧ «M».add = measurable_function_module(Ω, S).add",
			Simp(Fwd(lp_space.LpFunctionModuleDef), Fwd(module_record.RestrictModuleFields)),
			Basic())
		sameClass := a.Have(
			"f is measurable, so its almost-everywhere class is its coset in the restricted module",
			"ae_class(Ω, S, μ, f) = «C»",
			BySets(
				integrable,
				restriction,
				lp_space.LpFunctionsDef.At(Ω, S, μ, p),
				almost_everywhere_function.AEClassCoset.At(Ω, S, μ, f)))
		inCarrier := a.Have(
			"f belongs to the restricted module",
			"f ∈ «M».carrier",
			By(integrable, restriction))
		quotient := a.Have(
			"the null functions form a submodule and the quotient norm evaluates on f",
			"submodule(complex_ring, «M», null_functions(Ω, S, μ)) ∧ quotient_norm(«v», «C») = «v»(f)",
			By(inCarrier, seminorm, hilbert_space.SeminormQuotientNormed.At(M, v)))
		projection := a.Have(
			"the coset map is the quotient projection",
			"module_homomorphism(complex_ring, «M», «Q», «π»)",
			By(
				seminorm,
				quotient,
				hilbert_space.SeminormDef.At(M, v),
				module_homomorphism.ProjectionHom.At(
					a.TermAs[module_record.RingOps[Complex]]("complex_ring"), M, nulls)))
		a.Do(SplitConj(
			Case(
				"the class belongs to the quotient by projection",
				Derive(func(b *Argument) {
					projected := b.Have(
						"the image of f under the projection lies in the quotient carrier",
						"«π»(f) ∈ «Q».carrier",
						By(inCarrier, module_homomorphism.HomIn.Read(projection).AsFact().At(f)))
					cosetIn := b.Simplified(projected, Fwd(group.CosetMapDef))
					b.Show(
						"the projected coset is the almost-everywhere class",
						By(sameClass, cosetIn, lp_space.LpModuleDef.At(Ω, S, μ, p)))
				})),
			Case(
				"the induced norm is the quotient norm on the coset",
				By(
					sameClass,
					quotient,
					lp_space.LpNormDef.At(Ω, S, μ, p, a.TermAs[Set[Fun[A, Complex]]]("ae_class(Ω, S, μ, f)")),
					hilbert_space.QuotientNormDef.At(v, a.TermAs[Set[Fun[A, Complex]]]("«C»")))),
		))
	}),
})}

// LpClassDistance — passing to classes keeps distances: the classes of f and
// g in Lᵖ lie ‖f − g‖ₚ apart. The projection π onto the quotient by the null
// functions is a homomorphism carrying each p-integrable function to its
// class, so the class of f + (−g) is the class of f plus the negative of the
// class of g. The norm of that class is the seminorm of f + (−g)
// (LpNormClass), the distance of f and g, which is ‖f − g‖ₚ (LpDistance).
var LpClassDistance = lpClassDistanceThm{family.Add(registry.ProofEntry{
	Name: "LpClassDistance",
	Key:  "prop_bbcb858b597dabcf",
	Build: family.Theorem(Statement{
		Binders: "∀Ω:set(A). " +
			"∀S:set(set(A)). " +
			"∀μ:(set(A) → extended_nonneg_real). " +
			"∀p:real. " +
			"∀f g:(A → complex).",
		Hypotheses: []string{
			"measure_on(Ω, S, μ)",
			"&1 ≤ p",
			"f ∈ lp_functions(Ω, S, μ, p)",
			"g ∈ lp_functions(Ω, S, μ, p)",
		},
		Conclusion: "norm_distance(lp_module(Ω, S, μ, p), " +
			"    lp_norm(Ω, S, μ, p), " +
			"    ae_class(Ω, S, μ, f), " +
			"    ae_class(Ω, S, μ, g)) = " +
			"lp_seminorm(Ω, S, μ, p, λx:A. f(x) - g(x))",
		Abbrev: Abbrev{
			{Name: "M", Text: "lp_function_module(Ω, S, μ, p)"},
			{Name: "v", Text: "lp_seminorm(Ω, S, μ, p)"},
			{Name: "π", Text: "coset_map(«M».add, null_functions(Ω, S, μ))"},
		},
	}, func(
		a *Argument,
		Ω *Expr[Set[A]],
		S *Expr[Set[Set[A]]],
		μ *Arrow[Set[A], ExtendedNonnegReal],
		p *Expr[Real],
		f, g *Expr[Fun[A, Complex]],
		measure, exponent, fIn, gIn Fact,
	) {
		ring := a.TermAs[module_record.RingOps[Complex]]("complex_ring")
		MS := a.TermAs[module_record.ModuleOps[Complex, Fun[A, Complex]]](
			"measurable_function_module(Ω, S)")
		M := a.TermAs[module_record.ModuleOps[Complex, Fun[A, Complex]]]("«M»")
		W := a.TermAs[module_record.ModuleOps[Complex, Set[Fun[A, Complex]]]]("lp_module(Ω, S, μ, p)")
		π := a.TermAs[Fun[Fun[A, Complex], Set[Fun[A, Complex]]]]("«π»")
		add := a.TermAs[Op[Fun[A, Complex]]]("«M».add")
		lp := a.TermAs[Set[Fun[A, Complex]]]("lp_functions(Ω, S, μ, p)")
		v := a.TermAs[Fun[Fun[A, Complex], Real]]("«v»")
		norm := a.TermAs[Fun[Set[Fun[A, Complex]], Real]]("lp_norm(Ω, S, μ, p)")
		nulls := a.TermAs[Set[Fun[A, Complex]]]("null_functions(Ω, S, μ)")
		negG := a.TermAs[Fun[A, Complex]]("«M».neg(g)")
		difference := a.TermAs[Fun[A, Complex]]("«M».add(f, «M».neg(g))")
		classF := a.TermAs[Set[Fun[A, Complex]]]("ae_class(Ω, S, μ, f)")
		classG := a.TermAs[Set[Fun[A, Complex]]]("ae_class(Ω, S, μ, g)")
		lpModule := lp_space.LpFunctionModuleDef.At(Ω, S, μ, p)
		fields := module_record.RestrictModuleFields.At(MS, lp)
		inMeasurable := a.Have(
			"Lᵖ is a submodule of the measurable functions",
			"submodule(complex_ring, measurable_function_module(Ω, S), lp_functions(Ω, S, μ, p))",
			By(measure, exponent, lp_space.LpSeminorm.At(Ω, S, μ, p)))
		kernel := a.Have(
			"the p-seminorm on «M» has the null functions as its kernel",
			"complex_seminorm(«M», «v») ∧ seminorm_kernel(«M», «v») = null_functions(Ω, S, μ)",
			By(measure, exponent, lp_space.LpSeminorm.At(Ω, S, μ, p)))
		nullSubmodule := a.Have(
			"so the null functions form a submodule of «M»",
			"submodule(complex_ring, «M», null_functions(Ω, S, μ))",
			By(kernel, hilbert_space.SeminormQuotientNormed.At(M, v)))
		projection := a.Have(
			"and π, the projection onto the quotient by them, is a homomorphism onto Lᵖ",
			"module_homomorphism(complex_ring, «M», lp_module(Ω, S, μ, p), «π»)",
			By(
				kernel,
				nullSubmodule,
				hilbert_space.SeminormDef.At(M, v),
				module_homomorphism.ProjectionHom.At(ring, M, nulls),
				lp_space.LpModuleDef.At(Ω, S, μ, p)))
		projectsToClass := a.Have(
			"π carries each p-integrable function to its class",
			"∀h:(A → complex). h ∈ lp_functions(Ω, S, μ, p) ⇒ «π»(h) = ae_class(Ω, S, μ, h)",
			Derive(func(b *Argument) {
				h := b.FixAs[Fun[A, Complex]]("h")
				integrable := b.Assume()
				measurable := b.Have(
					"h is measurable and vanishes off Ω",
					"h ∈ measurable_functions(Ω, S)",
					BySets(integrable, lp_space.LpFunctionsDef.At(Ω, S, μ, p)))
				b.Show(
					"«M» adds as the measurable functions do, so π(h) is the coset of h there, its class",
					By(
						measurable,
						lpModule,
						fields,
						group.CosetMapDef.At(add, nulls),
						almost_everywhere_function.AEClassCoset.At(Ω, S, μ, h)))
			}))
		fm := a.MemberOf[on.Any](f, fIn)
		gm := a.MemberOf[on.Any](g, gIn)
		members := a.Have(
			"f, g and −g lie in «M»",
			"f ∈ «M».carrier ∧ g ∈ «M».carrier ∧ «M».neg(g) ∈ «M».carrier",
			By(fm, submodule.SubmoduleNeg.Read(inMeasurable).At(gm), lpModule, fields))
		differenceIn := a.Have(
			"and f + (−g) lies in Lᵖ",
			"«M».add(f, «M».neg(g)) ∈ lp_functions(Ω, S, μ, p)",
			By(submodule.SubmoduleSub.Read(inMeasurable).At(fm, gm), lpModule, fields))
		classOfDifference := a.Have(
			"the class of f + (−g) is the class of f plus the negative of the class of g",
			"ae_class(Ω, S, μ, «M».add(f, «M».neg(g))) = "+
				"lp_module(Ω, S, μ, p).add(ae_class(Ω, S, μ, f), lp_module(Ω, S, μ, p).neg(ae_class(Ω, S, μ, g)))",
			CalcEq(
				Leg(
					a.TermAs[Set[Fun[A, Complex]]]("«π»(«M».add(f, «M».neg(g)))"),
					"f + (−g) lies in Lᵖ, so its class is its projection",
					By(differenceIn, projectsToClass.At(difference))),
				Leg(
					a.TermAs[Set[Fun[A, Complex]]]("lp_module(Ω, S, μ, p).add(«π»(f), «π»(«M».neg(g)))"),
					"π preserves sums",
					By(projection, members, module_homomorphism.HomAdd.At(ring, M, W, π, f, negG))),
				Leg(
					a.TermAs[Set[Fun[A, Complex]]](
						"lp_module(Ω, S, μ, p).add(«π»(f), lp_module(Ω, S, μ, p).neg(«π»(g)))"),
					"and negatives",
					By(projection, members, module_homomorphism.HomNeg.At(ring, M, W, π, g))),
				FinalLeg(
					"the projections of f and g are their classes",
					By(fIn, gIn, projectsToClass.At(f), projectsToClass.At(g)))))
		a.Show(
			"the classes lie as far apart as the norm of the class of "+
				"f + (−g), which is ‖f + (−g)‖ₚ, the distance of f and g",
			By(
				classOfDifference,
				measure,
				exponent,
				differenceIn,
				LpNormClass.At(Ω, S, μ, p, difference),
				hilbert_space.NormDistanceDef.At(W, norm, classF, classG),
				hilbert_space.NormDistanceDef.At(M, v, f, g),
				lp_space.LpDistance.At(Ω, S, μ, p)))
	}),
})}

// LpClassRepresentative — every class of Lᵖ is the almost-everywhere class
// of a p-integrable function. A class of the quotient is the coset of a
// p-integrable function f modulo the null functions, and that coset is the
// almost-everywhere class of f: f vanishes off Ω, so the extension by zero
// that defines the class leaves it unchanged.
var LpClassRepresentative = lpClassRepresentativeThm{family.Add(registry.ProofEntry{
	Name: "LpClassRepresentative",
	Key:  "prop_ef3b4b7358fdf860",
	Build: family.Theorem(Statement{
		Binders: "∀Ω:set(A). " +
			"∀S:set(set(A)). " +
			"∀μ:(set(A) → extended_nonneg_real). " +
			"∀p:real. " +
			"∀Q:set(A → complex).",
		Hypotheses: []string{
			"measure_on(Ω, S, μ)",
			"&1 ≤ p",
			"Q ∈ lp_module(Ω, S, μ, p).carrier",
		},
		Conclusion: "∃f:(A → complex). f ∈ lp_functions(Ω, S, μ, p) ∧ Q = ae_class(Ω, S, μ, f)",
		Abbrev: Abbrev{
			{Name: "M", Text: "lp_function_module(Ω, S, μ, p)"},
			{Name: "v", Text: "lp_seminorm(Ω, S, μ, p)"},
		},
	}, func(
		a *Argument,
		Ω *Expr[Set[A]],
		S *Expr[Set[Set[A]]],
		μ *Arrow[Set[A], ExtendedNonnegReal],
		p *Expr[Real],
		Q *Expr[Set[Fun[A, Complex]]],
		measure, exponent, inLp Fact,
	) {
		M := a.TermAs[module_record.ModuleOps[Complex, Fun[A, Complex]]]("«M»")
		v := a.TermAs[Fun[Fun[A, Complex], Real]]("«v»")
		nulls := a.TermAs[Set[Fun[A, Complex]]]("null_functions(Ω, S, μ)")
		seminorm := a.Have(
			"the p-seminorm has the null functions as its kernel",
			"complex_seminorm(«M», «v») ∧ seminorm_kernel(«M», «v») = null_functions(Ω, S, μ)",
			By(measure, exponent, lp_space.LpSeminorm.At(Ω, S, μ, p)))
		restriction := a.Have(
			"the restriction keeps the ambient addition on the p-integrable functions",
			"«M».carrier = lp_functions(Ω, S, μ, p) ∧ «M».add = measurable_function_module(Ω, S).add",
			Simp(Fwd(lp_space.LpFunctionModuleDef), Fwd(module_record.RestrictModuleFields)),
			Basic())
		modules := a.Have(
			"the p-integrable functions form a complex module",
			"module_on(complex_ring, «M»)",
			By(seminorm, hilbert_space.SeminormDef.At(M, v)))
		nullsIn := a.Have(
			"the null functions are p-integrable",
			"null_functions(Ω, S, μ) ⊆ «M».carrier",
			BySets(seminorm, hilbert_space.SeminormKernelDef.At(M, v)))
		f, coset := a.ObtainAs[Fun[A, Complex]](
			"so Q, a class of the quotient by the null functions, is the coset of a p-integrable f",
			"∃f:(A → complex). "+
				"    Q = left_coset(«M».add, f, null_functions(Ω, S, μ)) ∧ f ∈ lp_functions(Ω, S, μ, p)",
			By(
				inLp,
				nullsIn,
				restriction,
				lp_space.LpModuleDef.At(Ω, S, μ, p),
				submodule.QuotientCarrierCoset.Read(modules).At(nulls, Q)))
		a.Take(f)
		a.Show(
			"and f is measurable, so its coset is its almost-everywhere class",
			BySets(
				coset,
				restriction,
				lp_space.LpFunctionsDef.At(Ω, S, μ, p),
				almost_everywhere_function.AEClassCoset.At(Ω, S, μ, f)))
	}),
})}

// IntegralOnClasses descends the linear integral through the null
// submodule. Evaluation and the modulus estimate are read on any
// integrable representative of the almost-everywhere class.
var IntegralOnClasses = integralOnClassesThm{family.Add(registry.ProofEntry{
	Name: "IntegralOnClasses",
	Key:  "prop_e63666936129d1fb",
	Build: family.Theorem(Statement{
		Binders:    "∀Ω:set(A). ∀S:set(set(A)). ∀μ:(set(A) → extended_nonneg_real).",
		Hypotheses: []string{"measure_on(Ω, S, μ)"},
		Conclusion: "module_homomorphism(complex_ring, " +
			"    lp_module(Ω, S, μ, &1), " +
			"    regular_module(complex_ring), " +
			"    lp_integral(Ω, S, μ)) ∧ " +
			"(∀f:(A → complex). " +
			"    f ∈ lp_functions(Ω, S, μ, &1) ⇒ " +
			"    lp_integral(Ω, S, μ, ae_class(Ω, S, μ, f)) = complex_measure_integral(Ω, S, μ, f)) ∧ " +
			"(∀Q:set(A → complex). " +
			"    Q ∈ lp_module(Ω, S, μ, &1).carrier ⇒ |lp_integral(Ω, S, μ, Q)| ≤ lp_norm(Ω, S, μ, &1, Q))",
		Abbrev: Abbrev{
			{Name: "P", Text: "lp_functions(Ω, S, μ, &1)"},
			{Name: "M", Text: "lp_function_module(Ω, S, μ, &1)"},
			{Name: "L", Text: "lp_module(Ω, S, μ, &1)"},
			{Name: "v", Text: "lp_seminorm(Ω, S, μ, &1)"},
			{Name: "Qmod", Text: "quotient_module(«M», null_functions(Ω, S, μ))"},
		},
	}, func(
		a *Argument,
		Ω *Expr[Set[A]],
		S *Expr[Set[Set[A]]],
		μ *Arrow[Set[A], ExtendedNonnegReal],
		measure Fact,
	) {
		R := a.TermAs[module_record.RingOps[Complex]]("complex_ring")
		M := a.TermAs[module_record.ModuleOps[Complex, Fun[A, Complex]]]("«M»")
		T := a.TermAs[module_record.ModuleOps[Complex, Complex]]("regular_module(complex_ring)")
		v := a.TermAs[Fun[Fun[A, Complex], Real]]("«v»")
		nulls := a.TermAs[Set[Fun[A, Complex]]]("null_functions(Ω, S, μ)")
		integral := a.TermAs[Fun[Fun[A, Complex], Complex]]("complex_measure_integral(Ω, S, μ)")
		one := a.TermAs[Real]("&1")
		sigma := measure_space.MeasureSigmaAlgebra.Read(measure)
		oneFacts := a.Have(
			"one is an admissible positive exponent",
			"&0 < &1 ∧ &1 ≤ &1",
			ByArith())
		restriction := a.Have(
			"the restriction keeps the ambient addition on the integrable functions",
			"«M».carrier = «P» ∧ «M».add = measurable_function_module(Ω, S).add",
			Simp(Fwd(lp_space.LpFunctionModuleDef), Fwd(module_record.RestrictModuleFields)),
			Basic())
		targetOps := a.Have(
			"the target is the complex module with its ordinary operations",
			"regular_module(complex_ring).carrier = 𝕌 ∧ "+
				"regular_module(complex_ring).add = complex_add ∧ "+
				"regular_module(complex_ring).smul = complex_mul ∧ "+
				"regular_module(complex_ring).zero = complex_of_real(&0)",
			Simp(
				Fwd(complex_field.ComplexRingDef),
				Fwd(module_record.RegularModuleDef),
				Fwd(module_record.ModCarrierDef),
				Fwd(module_record.ModAddDef),
				Fwd(module_record.ModSmulDef),
				Fwd(module_record.ModZeroDef)),
			Basic())
		seminorm := a.Have(
			"the function module has the first-power seminorm and its null kernel",
			"complex_seminorm(«M», «v») ∧ seminorm_kernel(«M», «v») = null_functions(Ω, S, μ)",
			By(measure, oneFacts, lp_space.LpSeminorm.At(Ω, S, μ, one)))
		modules := a.Have(
			"the function module and the target are complex modules",
			"module_on(complex_ring, «M») ∧ module_on(complex_ring, regular_module(complex_ring))",
			By(seminorm, hilbert_space.SeminormDef.At(M, v), complex_field.CommRingOn, module.RegularModuleOn))
		nullSubmodule := a.Have(
			"the seminorm kernel is a submodule",
			"submodule(complex_ring, «M», null_functions(Ω, S, μ))",
			By(seminorm, hilbert_space.SeminormQuotientNormed.At(M, v)))
		representativeBound := a.Have(
			"a representative is complex integrable and its integral is bounded by its first-power seminorm",
			Statement{
				Binders:    "∀f:(A → complex).",
				Hypotheses: []string{"f ∈ «P»"},
				Conclusion: "complex_integrable(Ω, S, μ, f) ∧ |complex_measure_integral(Ω, S, μ, f)| ≤ «v»(f)",
			},
			Derive(func(b *Argument) {
				f := b.FixAs[Fun[A, Complex]]("f")
				inP := b.Assume()
				firstPower := b.Have(
					"the first power of the modulus is the modulus",
					"«absPow»(&1, f) = (λx:A. |f(x)|)",
					Funext(),
					Derive(func(c *Argument) {
						c.FixAs[A]("x")
						c.Show(
							"a nonnegative number is unchanged by the first power",
							By(
								complex_abs.AbsNonneg.At(c.TermAs[Complex]("f(x)")),
								real_rpow.RpowOneExponent.At(c.TermAs[Real]("|f(x)|"))))
					}))
				powerIntegral := b.Have(
					"the first power of the modulus is integrable with integral equal to the seminorm",
					"real_integrable(Ω, S, μ, «absPow»(&1, f)) ∧ measure_integral(Ω, S, μ, «absPow»(&1, f)) = «v»(f)",
					By(
						sigma,
						oneFacts,
						inP,
						lp_space.LpPowerIntegral.At(Ω, S, μ, one, f),
						lp_space.LpSeminormNonneg.At(Ω, S, μ, one, f),
						real_rpow.RpowOneExponent.At(b.TermAs[Real]("«v»(f)"))))
				absoluteIntegral := b.Simplified(powerIntegral, Fwd(firstPower))
				measurable := b.Have(
					"the representative is measurable",
					"complex_measurable(Ω, S, f)",
					BySets(
						inP,
						lp_space.LpFunctionsDef.At(Ω, S, μ, one),
						almost_everywhere_function.MeasurableFunctionsDef.At(Ω, S)))
				b.Show(
					"complex integrability gives the modulus estimate",
					By(
						measure,
						measurable,
						absoluteIntegral,
						complex_measure_integral.ComplexIntegrableDef.At(Ω, S, μ, f),
						complex_measure_integral.ComplexIntegralBound.At(Ω, S, μ, f)))
			}))
		carrier := a.Have(
			"the integral takes values in the complex scalar carrier",
			Statement{
				Binders:    "∀f:(A → complex).",
				Hypotheses: []string{"f ∈ «M».carrier"},
				Conclusion: "complex_measure_integral(Ω, S, μ, f) ∈ regular_module(complex_ring).carrier",
			},
			BySets())
		additive := a.Have(
			"integrating a sum adds the integrals",
			Statement{
				Binders:    "∀f g:(A → complex).",
				Hypotheses: []string{"f ∈ «M».carrier", "g ∈ «M».carrier"},
				Conclusion: "complex_measure_integral(Ω, S, μ, «M».add(f, g)) = " +
					"regular_module(complex_ring).add(complex_measure_integral(Ω, S, μ, f), " +
					"    complex_measure_integral(Ω, S, μ, g))",
			},
			Derive(func(b *Argument) {
				f := b.FixAs[Fun[A, Complex]]("f")
				g := b.FixAs[Fun[A, Complex]]("g")
				members := b.Assume()
				sum := b.Have(
					"the module sum is the pointwise sum",
					"«M».add(f, g) = (λx:A. f(x) + g(x))",
					Funext(),
					StripQuant(),
					Simp(
						Fwd(lp_space.LpFunctionModuleDef),
						Fwd(almost_everywhere_function.MeasurableFunctionModuleDef),
						Fwd(complex_field.ComplexRingDef),
						Fwd(module_record.RestrictModuleFields),
						Fwd(module_record.RegularModuleDef),
						Fwd(module_record.ModAddDef),
						Fwd(function_module.FunctionModuleDef),
						Fwd(function_module.FunAddDef)),
					Refl())
				b.Show(
					"the integral of a sum of integrable functions is the sum of their integrals",
					Simp(Fwd(sum), Fwd(targetOps)),
					By(
						measure,
						members,
						restriction,
						representativeBound.At(f),
						representativeBound.At(g),
						complex_measure_integral.ComplexIntegralAdd.At(Ω, S, μ, f, g)))
			}))
		scaling := a.Have(
			"integrating a scalar multiple scales the integral",
			Statement{
				Binders:    "∀c:complex. ∀f:(A → complex).",
				Hypotheses: []string{"c ∈ complex_ring.carrier", "f ∈ «M».carrier"},
				Conclusion: "complex_measure_integral(Ω, S, μ, «M».smul(c, f)) = " +
					"regular_module(complex_ring).smul(c, complex_measure_integral(Ω, S, μ, f))",
			},
			Derive(func(b *Argument) {
				c := b.FixAs[Complex]("c")
				f := b.FixAs[Fun[A, Complex]]("f")
				members := b.Assume()
				scale := b.Have(
					"the module scalar multiple is the pointwise multiple",
					"«M».smul(c, f) = (λx:A. c * f(x))",
					Funext(),
					StripQuant(),
					Simp(
						Fwd(lp_space.LpFunctionModuleDef),
						Fwd(almost_everywhere_function.MeasurableFunctionModuleDef),
						Fwd(complex_field.ComplexRingDef),
						Fwd(module_record.RestrictModuleFields),
						Fwd(module_record.RegularModuleDef),
						Fwd(module_record.ModSmulDef),
						Fwd(function_module.FunctionModuleDef),
						Fwd(function_module.FunSmulDef)),
					Refl())
				b.Show(
					"a complex factor moves through the integral of an integrable function",
					Simp(Fwd(scale), Fwd(targetOps)),
					By(
						measure,
						members,
						restriction,
						representativeBound.At(f),
						complex_measure_integral.ComplexIntegralScale.At(Ω, S, μ, f, c)))
			}))
		linear := a.Have(
			"the integral is a homomorphism on the function module",
			"module_homomorphism(complex_ring, "+
				"    «M», "+
				"    regular_module(complex_ring), "+
				"    complex_measure_integral(Ω, S, μ))",
			By(
				modules,
				carrier,
				additive,
				scaling,
				module_homomorphism.ModuleHomomorphismDef.At(R, M, T, integral)))

		kills := a.Have(
			"every null function belongs to the kernel of integration",
			"null_functions(Ω, S, μ) ⊆ "+
				"group_kernel(regular_module(complex_ring).zero, «M».carrier, complex_measure_integral(Ω, S, μ))",
			Simp(Fwd(set_basic.SubsetDef)),
			Derive(func(b *Argument) {
				f := b.FixAs[Fun[A, Complex]]("f")
				isNull := b.Assume()
				zeroSeminorm := b.Have(
					"the null function is in the carrier with seminorm zero",
					"f ∈ «M».carrier ∧ «v»(f) = &0",
					BySets(isNull, seminorm, hilbert_space.SeminormKernelDef.At(M, v)))
				value := b.TermAs[Complex]("complex_measure_integral(Ω, S, μ, f)")
				zeroModulus := b.Have(
					"the modulus of its integral is bounded by zero",
					"|complex_measure_integral(Ω, S, μ, f)| = &0",
					ByArith(zeroSeminorm, restriction, representativeBound.At(f), complex_abs.AbsNonneg.At(value)))
				b.Show(
					"zero modulus means zero integral, so the function lies in the kernel",
					By(
						zeroSeminorm,
						targetOps,
						zeroModulus,
						complex_abs.AbsEqZero.At(value),
						group_homomorphism.InKernel.At(
							b.TermAs[Complex]("regular_module(complex_ring).zero"),
							b.TermAs[Set[Fun[A, Complex]]]("«M».carrier"), integral, f)))
			}))
		induced := a.Have(
			"the induced map is a quotient homomorphism and evaluates on cosets",
			"module_homomorphism(complex_ring, "+
				"    «Qmod», "+
				"    regular_module(complex_ring), "+
				"    induced_map(complex_measure_integral(Ω, S, μ))) ∧ "+
				"(∀f:(A → complex). "+
				"    f ∈ «M».carrier ⇒ "+
				"    induced_map(complex_measure_integral(Ω, S, μ), "+
				"        left_coset(«M».add, f, null_functions(Ω, S, μ))) = "+
				"    complex_measure_integral(Ω, S, μ, f))",
			By(linear, nullSubmodule, kills, module_homomorphism.InducedMapHom.At(R, M, T, nulls, integral)))
		inducedParts := a.Conjuncts(
			induced,
			"linearity on the quotient",
			"evaluation on cosets")
		asInduced := a.Have(
			"the class integral is the map induced by the representative integral",
			"lp_integral(Ω, S, μ) = induced_map(complex_measure_integral(Ω, S, μ))",
			Funext(),
			Simp(Fwd(lp_space.LpIntegralDef)),
			Basic())
		quotientHom := a.Have(
			"the class integral is a complex module homomorphism",
			"module_homomorphism(complex_ring, «L», regular_module(complex_ring), lp_integral(Ω, S, μ))",
			By(inducedParts[0], asInduced, lp_space.LpModuleDef.At(Ω, S, μ, one)))
		classAsCoset := a.Have(
			"a representative is measurable, so its class is its coset in the restricted module",
			Statement{
				Binders:    "∀f:(A → complex).",
				Hypotheses: []string{"f ∈ «P»"},
				Conclusion: "ae_class(Ω, S, μ, f) = left_coset(«M».add, f, null_functions(Ω, S, μ))",
			},
			a.ForEach(func(f *Expr[Fun[A, Complex]]) Action {
				return BySets(
					restriction,
					lp_space.LpFunctionsDef.At(Ω, S, μ, one),
					almost_everywhere_function.AEClassCoset.At(Ω, S, μ, f))
			}))
		evaluate := a.Have(
			"the class integral evaluates at its representative",
			Statement{
				Binders:    "∀f:(A → complex).",
				Hypotheses: []string{"f ∈ «P»"},
				Conclusion: "lp_integral(Ω, S, μ, ae_class(Ω, S, μ, f)) = complex_measure_integral(Ω, S, μ, f)",
			},
			Derive(func(b *Argument) {
				f := b.FixAs[Fun[A, Complex]]("f")
				inP := b.Assume()
				b.Show(
					"evaluate the induced map on the coset",
					Simp(Fwd(classAsCoset), Fwd(asInduced)),
					By(inP, restriction, inducedParts[1].At(f)))
			}))
		classBound := a.Have(
			"the modulus of the class integral is bounded by the class norm",
			"∀Q:set(A → complex). Q ∈ «L».carrier ⇒ |lp_integral(Ω, S, μ, Q)| ≤ lp_norm(Ω, S, μ, &1, Q)",
			Derive(func(b *Argument) {
				Q := b.FixAs[Set[Fun[A, Complex]]]("Q")
				inL := b.Assume()
				f, representative := b.ObtainAs[Fun[A, Complex]](
					"choose an integrable representative f of the class",
					"∃f:(A → complex). f ∈ «P» ∧ Q = ae_class(Ω, S, μ, f)",
					By(measure, oneFacts, inL, LpClassRepresentative.At(Ω, S, μ, one, Q)))
				b.Show(
					"evaluate both sides on the representative and apply the integral bound",
					Simp(Fwd(representative)),
					By(
						representative,
						measure,
						oneFacts,
						evaluate.At(f),
						representativeBound.At(f),
						LpNormClass.At(Ω, S, μ, one, f)))
			}))
		a.Show(
			"the integral is linear on the quotient and has the stated evaluation and bound",
			By(quotientHom, evaluate, classBound))
	}),
})}

// LpSeminormNested — on a finite measure space, for 0 < p ≤ q, every
// function of L^q lies in Lᵖ, its p-seminorm at most its q-seminorm times a
// power of the total mass: the function layer of LpNested. At p = q the
// factor is one. For p < q, Hölder's inequality at the conjugate exponents
// s = q/p and r = q/(q − p), applied to |f|ᵖ and the indicator of Ω, bounds
// the integral of |f|ᵖ, and its pth root is the estimate.
var LpSeminormNested = lpSeminormNestedThm{family.Add(registry.ProofEntry{
	Name: "LpSeminormNested",
	Key:  "prop_b35cb899e2410882",
	Build: family.Theorem(Statement{
		Binders: "∀Ω:set(A). " +
			"∀S:set(set(A)). " +
			"∀μ:(set(A) → extended_nonneg_real). " +
			"∀p q:real. " +
			"∀f:(A → complex).",
		Hypotheses: []string{
			"finite_measure_on(Ω, S, μ)",
			"&0 < p",
			"p ≤ q",
			"f ∈ lp_functions(Ω, S, μ, q)",
		},
		Conclusion: "f ∈ lp_functions(Ω, S, μ, p) ∧ " +
			"lp_seminorm(Ω, S, μ, p, f) ≤ " +
			"real_rpow(extended_to_real(μ(Ω)), real_inv(p) - real_inv(q)) * lp_seminorm(Ω, S, μ, q, f)",
		Abbrev: Abbrev{
			{Name: "P", Text: "λa:real. lp_functions(Ω, S, μ, a)"},
			{Name: "v", Text: "λa:real. lp_seminorm(Ω, S, μ, a)"},
			{Name: "m", Text: "extended_to_real(μ(Ω))"},
			{Name: "c", Text: "real_rpow(«m», real_inv(p) - real_inv(q))"},
			{Name: "I", Text: "λu:(A → real). measure_integral(Ω, S, μ, u)"},
		},
	}, func(
		a *Argument,
		Ω *Expr[Set[A]],
		S *Expr[Set[Set[A]]],
		μ *Arrow[Set[A], ExtendedNonnegReal],
		p, q *Expr[Real],
		f *Arrow[A, Complex],
		finite, positive, ordered, inQ Fact,
	) {
		m := a.TermAs[Real]("«m»")
		mass := μ.Apply(Ω)
		measure := a.Have(
			"the measure of the carrier is finite",
			"measure_on(Ω, S, μ) ∧ μ(Ω) ≠ extended_infinity",
			By(finite, measure_space.FiniteMeasureDef.At(Ω, S, μ)))
		sigma := a.Have(
			"the measurable sets form a sigma algebra",
			"sigma_algebra_on(Ω, S)",
			By(measure, measure_space.MeasureSigmaAlgebra.At(Ω, S, μ)))
		carrierEvent := a.Have(
			"the carrier is measurable",
			"Ω ∈ S",
			By(sigma, sigma_algebra.SigmaAlgebraOnDef.At(Ω, S)))
		exponents := a.Have(
			"both exponents are positive",
			"&0 < p ∧ &0 < q",
			ByArith(positive, ordered))
		massNonnegative := a.Have(
			"the real mass is nonnegative",
			"&0 ≤ «m»",
			By(extended_nonneg_real.ToRealNonneg.At(mass)))
		distinct := a.Unless(
			a.TermAs[Bool]("p = q"),
			"at p = q the two carriers agree and the factor, the mass to the power zero, is one",
			Given(func(b *Argument, equal Fact) {
				equalInverse := b.Have(
					"the reciprocal difference is zero",
					"real_inv(p) - real_inv(q) = &0",
					ByArith(equal))
				b.Show(
					"raising the mass to zero gives one",
					ByArith(inQ, equal, equalInverse, real_rpow.RpowZeroExponent.At(m)))
			}))
		strict := a.Have(
			"so p is strictly smaller than q",
			"&0 < p ∧ p < q",
			ByArith(distinct, positive, ordered))
		s, sDef := a.LetAs[Real]("s", "q / p")
		r, rDef := a.LetAs[Real]("r", "q / (q - p)")
		conjugate := a.Have(
			"s and r are conjugate and relate the powers to p and q",
			"&1 < s ∧ "+
				"&1 < r ∧ "+
				"&0 < r ∧ "+
				"p * s = q ∧ "+
				"real_inv(s) + real_inv(r) = &1 ∧ "+
				"real_inv(s) = real_inv(q) * p ∧ "+
				"(real_inv(p) - real_inv(q)) * p = real_inv(r)",
			Simp(Fwd(sDef), Fwd(rDef)),
			ByArith(strict))
		fFacts := a.Have(
			"f is a measurable representative with finite qth power integral",
			"f ∈ measurable_functions(Ω, S) ∧ «absPowIntegral»(Ω, S, μ, q, f) ≠ extended_infinity",
			BySets(inQ, lp_space.LpFunctionsDef.At(Ω, S, μ, q)))
		fMeas := a.Have(
			"f is measurable",
			"complex_measurable(Ω, S, f)",
			BySets(fFacts, almost_everywhere_function.MeasurableFunctionsDef.At(Ω, S)))
		h, hDef := a.LetAs[Fun[A, Complex]]("h", "λx:A. complex_of_real(«absPow»(p, f, x))")
		hMeas := a.Have(
			"the embedded pth power is complex measurable",
			"complex_measurable(Ω, S, h)",
			Simp(Fwd(hDef), Fwd(complex_measure_integral.ComplexMeasurableDef), Fwd(complex_field.PartsOfReal)),
			By(
				sigma,
				fMeas,
				exponents,
				complex_measure_integral.ComplexMeasurableAbs.At(Ω, S, f),
				lp_space.RealMeasurableRpow.At(Ω, S, a.TermAs[Fun[A, Real]]("λx:A. |f(x)|"), p),
				measurable_function.RealMeasurableConst.At(Ω, S, a.TermAs[Real]("&0"))))
		hOutside := a.Have(
			"a positive power of a normalized representative vanishes off the carrier",
			"∀x:A. x ∉ Ω ⇒ h(x) = complex_of_real(&0)",
			Derive(func(b *Argument) {
				b.FixAs[A]("x")
				outside := b.Assume()
				fZero := b.Have(
					"f vanishes at this point",
					"f(x) = complex_of_real(&0)",
					BySets(fFacts, outside, almost_everywhere_function.MeasurableFunctionsDef.At(Ω, S)))
				b.Show(
					"a positive power of zero is zero",
					ByArith(hDef, fZero, exponents, real_rpow.RpowZeroBase.At(p)))
			}))
		hRep := a.Have(
			"the power function is a normalized measurable representative",
			"h ∈ measurable_functions(Ω, S)",
			BySets(hMeas, hOutside, almost_everywhere_function.MeasurableFunctionsDef.At(Ω, S)))
		hMod := a.Have(
			"the magnitude of the power function is the original pth power",
			"∀x:A. |h(x)| = «absPow»(p, f, x)",
			Derive(func(b *Argument) {
				b.FixAs[A]("x")
				b.Show(
					"the complex embedding preserves a nonnegative real's modulus",
					By(
						Normalized,
						hDef,
						real_rpow.RpowNonneg.At(b.TermAs[Real]("|f(x)|"), p),
						complex_abs.AbsOfNonnegReal.At(b.TermAs[Real]("«absPow»(p, f, x)"))))
			}))
		hPower := a.Have(
			"the embedded sth power of the magnitude of h is the qth power of the magnitude of f",
			"(λx:A. extended_of_real(«absPow»(s, h, x))) = (λx:A. extended_of_real(«absPow»(q, f, x)))",
			Funext(),
			Derive(func(b *Argument) {
				x := b.FixAs[A]("x")
				b.Show(
					"raising the pth power to s gives the qth power",
					By(
						Normalized,
						conjugate,
						hMod.At(x),
						complex_abs.AbsNonneg.At(b.TermAs[Complex]("f(x)")),
						real_rpow.RpowRpow.At(b.TermAs[Real]("|f(x)|"), p, s)))
			}))
		hIntegral := a.Have(
			"equal power integrands give equal nonnegative integrals",
			"«absPowIntegral»(Ω, S, μ, s, h) = «absPowIntegral»(Ω, S, μ, q, f)",
			Simp(Fwd(hPower)),
			Basic())
		hIn := a.Have(
			"the power function belongs to the first Hölder carrier",
			"h ∈ «P»(s)",
			BySets(hRep, fFacts, hIntegral, lp_space.LpFunctionsDef.At(Ω, S, μ, s)))
		hNorm := a.Have(
			"the s-seminorm of the power function is the q-seminorm of f raised to p",
			"«v»(s, h) = real_rpow(«v»(q, f), p)",
			By(
				conjugate,
				hIntegral,
				lp_space.LpSeminormDef.At(Ω, S, μ, s, h),
				lp_space.LpSeminormDef.At(Ω, S, μ, q, f),
				extended_nonneg_real.ToRealNonneg.At(
					a.TermAs[ExtendedNonnegReal]("«absPowIntegral»(Ω, S, μ, q, f)")),
				real_rpow.RpowRpow.At(
					a.TermAs[Real]("extended_to_real(«absPowIntegral»(Ω, S, μ, q, f))"),
					a.TermAs[Real]("real_inv(q)"), p)))

		k, kDef := a.LetAs[Fun[A, Complex]]("k", "λx:A. complex_of_real(COND(x ∈ Ω, &1, &0))")
		kMeas := a.Have(
			"the complex indicator has the real indicator as its real part and zero imaginary part",
			"complex_measurable(Ω, S, k)",
			Simp(Fwd(kDef), Fwd(complex_measure_integral.ComplexMeasurableDef), Fwd(complex_field.PartsOfReal)),
			By(
				sigma,
				carrierEvent,
				measurable_function.RealMeasurableIndicator.At(Ω, S, Ω, a.TermAs[Real]("&1")),
				measurable_function.RealMeasurableConst.At(Ω, S, a.TermAs[Real]("&0"))))
		kInside := a.Have(
			"the indicator is one on the carrier",
			"∀x:A. x ∈ Ω ⇒ k(x) = complex_of_real(&1)",
			Derive(func(b *Argument) {
				b.FixAs[A]("x")
				inside := b.Assume()
				b.Show(
					"take the value of the indicator on Ω",
					By(kDef, inside))
			}))
		kOutside := a.Have(
			"the indicator is zero off the carrier",
			"∀x:A. x ∉ Ω ⇒ k(x) = complex_of_real(&0)",
			Derive(func(b *Argument) {
				b.FixAs[A]("x")
				outside := b.Assume()
				b.Show(
					"take the value of the indicator off Ω",
					By(kDef, outside))
			}))
		kRep := a.Have(
			"the indicator is a normalized measurable representative",
			"k ∈ measurable_functions(Ω, S)",
			BySets(kMeas, kOutside, almost_everywhere_function.MeasurableFunctionsDef.At(Ω, S)))
		agreement := a.Have(
			"on the carrier the embedded power of the modulus agrees with the extended indicator",
			Statement{
				Binders:    "∀x:A.",
				Hypotheses: []string{"x ∈ Ω"},
				Conclusion: "extended_of_real(«absPow»(r, k, x)) = " +
					"COND(x ∈ Ω, extended_of_real(&1), extended_of_real(&0))",
			},
			Derive(func(b *Argument) {
				x := b.FixAs[A]("x")
				inside := b.Assume()
				b.Show(
					"one stays one under the real power",
					ByArith(
						inside,
						kInside.At(x),
						complex_abs.AbsOfNonnegReal.At(b.TermAs[Real]("&1")),
						real_rpow.RpowOneBase.At(r)))
			}))
		kIntegral := a.Have(
			"the nonnegative integral of the indicator power is the mass of the carrier",
			"«absPowIntegral»(Ω, S, μ, r, k) = μ(Ω)",
			By(
				measure,
				carrierEvent,
				agreement,
				nonneg_integral.NonnegIntegralEqOn.At(Ω, S, μ,
					a.TermAs[Fun[A, ExtendedNonnegReal]]("λx:A. extended_of_real(«absPow»(r, k, x))"),
					a.TermAs[Fun[A, ExtendedNonnegReal]](
						"λx:A. COND(x ∈ Ω, extended_of_real(&1), extended_of_real(&0))")),
				nonneg_integral.NonnegIntegralIndicator.At(Ω, S, μ, Ω,
					a.TermAs[ExtendedNonnegReal]("extended_of_real(&1)")),
				extended_nonneg_real.MulComm.At(a.TermAs[ExtendedNonnegReal]("extended_of_real(&1)"), mass),
				extended_nonneg_real.MulOne.At(mass)))
		kIn := a.Have(
			"finite mass puts the indicator in the second Hölder carrier",
			"k ∈ «P»(r)",
			BySets(kRep, measure, kIntegral, lp_space.LpFunctionsDef.At(Ω, S, μ, r)))
		kNorm := a.Have(
			"the indicator's r-seminorm is the real mass to the reciprocal exponent",
			"«v»(r, k) = real_rpow(«m», real_inv(r))",
			By(kIntegral, lp_space.LpSeminormDef.At(Ω, S, μ, r, k)))
		productModulus := a.Have(
			"the modulus of the product is the pth power of the original modulus",
			"(λx:A. |h(x) * k(x)|) = «absPow»(p, f)",
			Funext(),
			Derive(func(b *Argument) {
				x := b.FixAs[A]("x")
				b.Cases(b.Term("x ∈ Ω"))
				b.When(
					"on the carrier the indicator is one",
					func(d *Argument, inside Fact) {
						d.Show(
							"multiplication by one preserves the modulus",
							ByArith(inside, hMod.At(x), kInside.At(x)))
					})
				b.Otherwise(
					"off the carrier the power function vanishes",
					func(d *Argument, outside Fact) {
						d.Show(
							"both moduli vanish",
							ByArith(outside, hMod.At(x), hOutside.At(x)))
					})
			}))
		holder := a.Have(
			"Hölder gives integrability and the integral bound for the product modulus",
			"real_integrable(Ω, S, μ, λx:A. |h(x) * k(x)|) ∧ «I»(λx:A. |h(x) * k(x)|) ≤ «v»(s, h) * «v»(r, k)",
			By(
				measure,
				conjugate,
				hIn,
				kIn,
				lp_space.LpHolder.At(Ω, S, μ, s, r, h, k),
				complex_measure_integral.ComplexIntegrableDef.At(Ω, S, μ,
					a.TermAs[Fun[A, Complex]]("λx:A. h(x) * k(x)"))))
		atPower := a.Simplified(holder, Fwd(productModulus))
		inP := a.Have(
			"f, measurable with integrable pth power, lies in Lᵖ",
			"f ∈ «P»(p)",
			By(fFacts, atPower, lp_space.LpFunctionsOfIntegrablePower.At(Ω, S, μ, p, f)))
		massFactor := a.TermAs[Real]("«c»")
		normQ := a.TermAs[Real]("«v»(q, f)")
		bound := a.TermAs[Real]("«c» * «v»(q, f)")
		normP := a.TermAs[Real]("«v»(p, f)")
		diff := a.TermAs[Real]("real_inv(p) - real_inv(q)")
		boundPower := a.Have(
			"the proposed bound to the pth power is the Hölder product",
			"real_rpow(«c» * «v»(q, f), p) = real_rpow(«v»(q, f), p) * real_rpow(«m», real_inv(r))",
			By(
				conjugate,
				massNonnegative,
				lp_space.LpSeminormNonneg.At(Ω, S, μ, q, f),
				real_rpow.RpowNonneg.At(m, diff),
				real_rpow.RpowMulBase.At(massFactor, normQ, p),
				real_rpow.RpowRpow.At(m, diff, p),
				real_construction.MulSym.At(a.TermAs[Real]("real_rpow(«m», real_inv(r))"),
					a.TermAs[Real]("real_rpow(«v»(q, f), p)"))))
		powerLe := a.Have(
			"Hölder bounds the pth power of the p-seminorm by the pth power of the proposed bound",
			"real_rpow(«v»(p, f), p) ≤ real_rpow(«c» * «v»(q, f), p)",
			ByArith(
				atPower,
				inP,
				exponents,
				sigma,
				hNorm,
				kNorm,
				boundPower,
				lp_space.LpPowerIntegral.At(Ω, S, μ, p, f)))
		notSmaller := a.Unless(
			a.TermAs[Bool]("«c» * «v»(q, f) < «v»(p, f)"),
			"a positive power is strictly increasing, so a smaller bound would have a smaller pth power",
			Given(func(b *Argument, smaller Fact) {
				b.Do(ByArith(
					inP,
					smaller,
					exponents,
					powerLe,
					lp_space.LpSeminormNonneg.At(Ω, S, μ, q, f),
					real_rpow.RpowNonneg.At(m, diff),
					real_construction.LessEqMul.At(massFactor, normQ),
					real_rpow.RpowLessBase.At(bound, normP, p)))
			}))
		a.Show(
			"so f lies in Lᵖ with the proposed bound on its p-seminorm",
			ByArith(inP, notSmaller))
	}),
})}

// LpNested compares Lᵖ and L^q on a finite measure space: the seminorm
// estimate of LpSeminormNested, read at a representative of each class of
// L^q, passes to the class.
var LpNested = lpNestedThm{family.Add(registry.ProofEntry{
	Name: "LpNested",
	Reading: "Finiteness of μ is needed for the inclusion and for the bound, since " +
		"extended_to_real reads infinity as zero. At p = q the factor is one even when μ(Ω) = 0.",
	Key: "prop_44eb9c852296bf4e",
	Build: family.Theorem(Statement{
		Binders:    "∀Ω:set(A). ∀S:set(set(A)). ∀μ:(set(A) → extended_nonneg_real). ∀p q:real.",
		Hypotheses: []string{"finite_measure_on(Ω, S, μ)", "&1 ≤ p", "p ≤ q"},
		Conclusion: "lp_module(Ω, S, μ, q).carrier ⊆ lp_module(Ω, S, μ, p).carrier ∧ " +
			"(∀Q:set(A → complex). " +
			"    Q ∈ lp_module(Ω, S, μ, q).carrier ⇒ " +
			"    lp_norm(Ω, S, μ, p, Q) ≤ " +
			"    real_rpow(extended_to_real(μ(Ω)), real_inv(p) - real_inv(q)) * lp_norm(Ω, S, μ, q, Q))",
		Abbrev: Abbrev{
			{Name: "P", Text: "λa:real. lp_functions(Ω, S, μ, a)"},
			{Name: "v", Text: "λa:real. lp_seminorm(Ω, S, μ, a)"},
			{Name: "L", Text: "λa:real. lp_module(Ω, S, μ, a)"},
			{Name: "N", Text: "λa:real. lp_norm(Ω, S, μ, a)"},
			{Name: "m", Text: "extended_to_real(μ(Ω))"},
			{Name: "c", Text: "real_rpow(«m», real_inv(p) - real_inv(q))"},
		},
	}, func(
		a *Argument,
		Ω *Expr[Set[A]],
		S *Expr[Set[Set[A]]],
		μ *Arrow[Set[A], ExtendedNonnegReal],
		p, q *Expr[Real],
		finite, oneLeP, ordered Fact,
	) {
		measure := a.Have(
			"a finite measure is a measure",
			"measure_on(Ω, S, μ)",
			By(finite, measure_space.FiniteMeasureDef.At(Ω, S, μ)))
		exponents := a.Have(
			"p is positive and q is at least one",
			"&0 < p ∧ &1 ≤ q",
			ByArith(oneLeP, ordered))
		classBound := a.Have(
			"each q-class lies in the p-carrier and its norm satisfies the same estimate",
			"∀Q:set(A → complex). Q ∈ «L»(q).carrier ⇒ Q ∈ «L»(p).carrier ∧ «N»(p, Q) ≤ «c» * «N»(q, Q)",
			Derive(func(b *Argument) {
				Q := b.FixAs[Set[Fun[A, Complex]]]("Q")
				inQ := b.Assume()
				f, representative := b.ObtainAs[Fun[A, Complex]](
					"choose a q-integrable representative f of the class",
					"∃f:(A → complex). f ∈ «P»(q) ∧ Q = ae_class(Ω, S, μ, f)",
					By(measure, exponents, inQ, LpClassRepresentative.At(Ω, S, μ, q, Q)))
				estimate := b.Have(
					"f lies in Lᵖ, with the seminorm estimate",
					"f ∈ «P»(p) ∧ «v»(p, f) ≤ «c» * «v»(q, f)",
					By(finite, exponents, ordered, representative, LpSeminormNested.At(Ω, S, μ, p, q, f)))
				norms := b.Have(
					"the class belongs to Lᵖ and both norms evaluate on the same representative",
					"Q ∈ «L»(p).carrier ∧ «N»(p, Q) = «v»(p, f) ∧ «N»(q, Q) = «v»(q, f)",
					Simp(Fwd(representative)),
					By(
						representative,
						measure,
						oneLeP,
						exponents,
						estimate,
						LpNormClass.At(Ω, S, μ, p, f),
						LpNormClass.At(Ω, S, μ, q, f)))
				b.Show(
					"the representative estimate gives the class estimate",
					By(estimate, norms))
			}))
		a.Show(
			"the class estimate gives inclusion of the carriers and the norm bound",
			BySets(classBound))
	}),
})}

// LpBanach gives completeness of Lᵖ and embeds its carrier in the ambient
// almost-everywhere quotient. Cauchy sequences have limits for the seminorm,
// and quotienting uses the same coset map on both representative carriers.
var LpBanach = lpBanachThm{family.Add(registry.ProofEntry{
	Name: "LpBanach",
	Key:  "prop_9bea7e5cf033a979",
	Build: family.Theorem(Statement{
		Binders:    "∀Ω:set(A). ∀S:set(set(A)). ∀μ:(set(A) → extended_nonneg_real). ∀p:real.",
		Hypotheses: []string{"measure_on(Ω, S, μ)", "&1 ≤ p"},
		Conclusion: "complex_banach_space(lp_module(Ω, S, μ, p), lp_norm(Ω, S, μ, p)) ∧ " +
			"lp_module(Ω, S, μ, p).carrier ⊆ ae_module(Ω, S, μ).carrier",
		Abbrev: Abbrev{
			{Name: "M", Text: "lp_function_module(Ω, S, μ, p)"},
			{Name: "v", Text: "lp_seminorm(Ω, S, μ, p)"},
			{Name: "d", Text: "norm_distance(«M», «v»)"},
		},
	}, func(
		a *Argument,
		Ω *Expr[Set[A]],
		S *Expr[Set[Set[A]]],
		μ *Arrow[Set[A], ExtendedNonnegReal],
		p *Expr[Real],
		measure, exponent Fact,
	) {
		M := a.TermAs[module_record.ModuleOps[Complex, Fun[A, Complex]]]("«M»")
		v := a.TermAs[Fun[Fun[A, Complex], Real]]("«v»")
		lpCarrier := a.TermAs[Set[Fun[A, Complex]]]("«M».carrier")
		seminorm := a.Have(
			"the p-integrable functions form a submodule with seminorm kernel the null functions",
			"submodule(complex_ring, measurable_function_module(Ω, S), lp_functions(Ω, S, μ, p)) ∧ "+
				"complex_seminorm(«M», «v») ∧ "+
				"seminorm_kernel(«M», «v») = null_functions(Ω, S, μ)",
			By(exponent, measure, lp_space.LpSeminorm.At(Ω, S, μ, p)))
		restriction := a.Have(
			"the restriction keeps the ambient addition on the p-integrable functions",
			"«M».carrier = lp_functions(Ω, S, μ, p) ∧ «M».add = measurable_function_module(Ω, S).add",
			Simp(Fwd(lp_space.LpFunctionModuleDef), Fwd(module_record.RestrictModuleFields)),
			Basic())
		sigma := measure_space.MeasureSigmaAlgebra.Read(measure)
		a.Do(SplitConj(
			Case(
				"every seminorm Cauchy sequence converges and completeness passes to the quotient",
				Derive(func(b *Argument) {
					difference := b.Have(
						"subtraction in the restricted function module is pointwise",
						"∀u w:(A → complex). «M».add(u, «M».neg(w)) = λx:A. u(x) - w(x)",
						Simp(
							Fwd(lp_space.LpFunctionModuleDef),
							Fwd(almost_everywhere_function.MeasurableFunctionModuleDef),
							Fwd(complex_field.ComplexRingDef),
							Fwd(complex_field.ComplexSubDef),
							Fwd(module_record.RestrictModuleFields),
							Fwd(module_record.ModAddDef),
							Fwd(module_record.ModNegDef),
							Fwd(function_module.FunAddDef),
							Fwd(function_module.FunNegDef)),
						Basic())
					limits := b.Have(
						"Cauchy sequences converge in the seminorm to a p-integrable function",
						Statement{
							Binders:    "∀f:(num → A → complex).",
							Hypotheses: []string{"metric_cauchy(«M».carrier, «d», f)"},
							Conclusion: "∃g:(A → complex). g ∈ «M».carrier ∧ (λn:num. «v»(«M».add(f(n), «M».neg(g)))) ⟶ &0",
						},
						Derive(func(c *Argument) {
							f := c.FixAs[Fun2[Nat, A, Complex]]("f")
							cauchy := c.Assume()
							d := c.TermAs[Fun2[Fun[A, Complex], Fun[A, Complex], Real]]("«d»")
							points := c.Have(
								"a Cauchy sequence consists of points of the function module",
								"∀n:num. f(n) ∈ «M».carrier",
								By(cauchy, complete_metric.MetricCauchyDef.At(lpCarrier, d, f)))
							measurable := c.Have(
								"every term is p-integrable and measurable",
								"∀n:num. f(n) ∈ lp_functions(Ω, S, μ, p) ∧ complex_measurable(Ω, S, f(n))",
								BySets(
									points,
									restriction,
									lp_space.LpFunctionsDef.At(Ω, S, μ, p),
									almost_everywhere_function.MeasurableFunctionsDef.At(Ω, S)))
							g, limit := c.ObtainAs[Fun[A, Complex]](
								"the Cauchy limit theorem on S gives a p-integrable limit",
								"∃g:(A → complex). g ∈ lp_functions(Ω, S, μ, p) ∧ (λn:num. «v»(λx:A. f(n, x) - g(x))) ⟶ &0",
								By(
									measurable,
									exponent,
									sigma,
									measure,
									cauchy,
									set_order.SubsetRefl.At(S),
									lp_space.FastCauchyLimit.At(Ω, S, μ, p, S, f)))
							sameDistances := c.Have(
								"the seminorm differences agree term by term",
								"(λn:num. «v»(«M».add(f(n), «M».neg(g)))) = (λn:num. «v»(λx:A. f(n, x) - g(x)))",
								Funext(),
								Derive(func(e *Argument) {
									e.FixAs[Nat]("n")
									e.Show(
										"pointwise subtraction gives the same function inside the seminorm",
										By(Normalized, difference.At(e.TermAs[Fun[A, Complex]]("f(n)"), g)))
								}))
							c.Take(g)
							c.Show(
								"g belongs to the carrier and is a limit for the module seminorm",
								By(restriction, sameDistances, limit))
						}))
					sameNorm := b.Have(
						"both norms are the map induced by the same seminorm",
						"lp_norm(Ω, S, μ, p) = quotient_norm(«v»)",
						Funext(),
						Simp(Fwd(lp_space.LpNormDef), Fwd(hilbert_space.QuotientNormDef)),
						Basic())
					b.Show(
						"the seminorm quotient is a Banach space",
						By(
							limits,
							sameNorm,
							seminorm,
							hilbert_space.SeminormQuotientComplete.At(M, v),
							lp_space.LpModuleDef.At(Ω, S, μ, p)))
				})),
			Case(
				"a coset of a p-integrable function is a coset of a measurable function",
				Derive(func(b *Argument) {
					V := b.TermAs[module_record.ModuleOps[Complex, Fun[A, Complex]]]("measurable_function_module(Ω, S)")
					nulls := b.TermAs[Set[Fun[A, Complex]]]("null_functions(Ω, S, μ)")
					ambientCarrier := b.TermAs[Set[Fun[A, Complex]]]("measurable_function_module(Ω, S).carrier")
					modules := b.Conjuncts(
						b.Have(
							"both representative carriers are complex modules",
							"module_on(complex_ring, «M») ∧ module_on(complex_ring, measurable_function_module(Ω, S))",
							By(
								sigma,
								seminorm,
								hilbert_space.SeminormDef.At(M, v),
								almost_everywhere_function.MeasurableFunctionModule.At(Ω, S))),
						"the p-integrable functions form a complex module",
						"the measurable functions form a complex module")
					inclusions := b.Have(
						"the null functions lie in the p-integrable carrier, which lies in the ambient carrier",
						"null_functions(Ω, S, μ) ⊆ «M».carrier ∧ "+
							"«M».carrier ⊆ measurable_function_module(Ω, S).carrier ∧ "+
							"null_functions(Ω, S, μ) ⊆ measurable_function_module(Ω, S).carrier",
						BySets(
							seminorm,
							hilbert_space.SeminormKernelDef.At(M, v),
							submodule.SubmoduleSubset.At(
								b.TermAs[module_record.RingOps[Complex]]("complex_ring"),
								V,
								b.TermAs[Set[Fun[A, Complex]]]("lp_functions(Ω, S, μ, p)"))))
					b.Show(
						"each class of Lᵖ is the coset of a p-integrable u, and u is measurable",
						Simp(
							Fwd(lp_space.LpModuleDef),
							Fwd(almost_everywhere_function.AEModuleDef),
							Fwd(set_basic.SubsetDef)),
						By(
							restriction,
							inclusions,
							set_basic.SubsetDef.At(lpCarrier, ambientCarrier),
							submodule.QuotientCarrierCoset.Read(modules[0]).AsFact().At(nulls),
							submodule.QuotientCarrierCoset.Read(modules[1]).AsFact().At(nulls)))
				})),
		))
	}),
})}

// LpRealSubmodule restricts the Lᵖ scalars to ℝ. The ambient quotient
// computes the same operations, and their real representatives are the
// pointwise real zero, sum and scalar multiple.
var LpRealSubmodule = lpRealSubmoduleThm{family.Add(registry.ProofEntry{
	Name: "LpRealSubmodule",
	Key:  "prop_f4c9f97bb5666b84",
	Build: family.Theorem(Statement{
		Binders:    "∀Ω:set(A). ∀S:set(set(A)). ∀μ:(set(A) → extended_nonneg_real). ∀p:real.",
		Hypotheses: []string{"measure_on(Ω, S, μ)", "&1 ≤ p"},
		Conclusion: "module_on(real_ring, lp_real_module(Ω, S, μ, p))",
		Abbrev: Abbrev{
			{Name: "L", Text: "lp_module(Ω, S, μ, p)"},
			{Name: "R", Text: "scalar_restriction(complex_of_real, «L»)"},
			{Name: "N", Text: "{Q:set(A → complex) | " +
				"    Q ∈ «L».carrier ∧ ∃f:(A → real). real_measurable(Ω, S, f) ∧ Q = real_ae_class(Ω, S, μ, f)}"},
			{Name: "π", Text: "coset_map(measurable_function_module(Ω, S).add, null_functions(Ω, S, μ))"},
			{Name: "e", Text: "λf:(A → real). λx:A. complex_of_real(f(x))"},
			{Name: "E", Text: "λf:(A → real). normalize_on(Ω, complex_of_real(&0), «e»(f))"},
			{Name: "ζ", Text: "λx:A. &0"},
		},
	}, func(
		a *Argument,
		Ω *Expr[Set[A]],
		S *Expr[Set[Set[A]]],
		μ *Arrow[Set[A], ExtendedNonnegReal],
		p *Expr[Real],
		measure, exponent Fact,
	) {
		complexRing := a.TermAs[module_record.RingOps[Complex]]("complex_ring")
		realRing := a.TermAs[module_record.RingOps[Real]]("real_ring")
		embedding := a.TermAs[Fun[Real, Complex]]("complex_of_real")
		M := a.TermAs[module_record.ModuleOps[Complex, Fun[A, Complex]]]("measurable_function_module(Ω, S)")
		nulls := a.TermAs[Set[Fun[A, Complex]]]("null_functions(Ω, S, μ)")
		V := a.TermAs[module_record.ModuleOps[Complex, Set[Fun[A, Complex]]]]("ae_module(Ω, S, μ)")
		L := a.TermAs[module_record.ModuleOps[Complex, Set[Fun[A, Complex]]]]("«L»")
		R := a.TermAs[module_record.ModuleOps[Real, Set[Fun[A, Complex]]]]("«R»")
		N := a.TermAs[Set[Set[Fun[A, Complex]]]]("«N»")
		projection := a.TermAs[Fun[Fun[A, Complex], Set[Fun[A, Complex]]]]("«π»")
		zero := a.TermAs[Complex]("complex_of_real(&0)")
		zeroReal := a.TermAs[Real]("&0")
		norm := a.TermAs[Fun[Set[Fun[A, Complex]], Real]]("lp_norm(Ω, S, μ, p)")
		sigma := measure_space.MeasureSigmaAlgebra.Read(measure)
		complexModule := a.Have(
			"the Banach space carries its complex module structure",
			"module_on(complex_ring, «L»)",
			By(
				measure,
				exponent,
				LpBanach.At(Ω, S, μ, p),
				hilbert_space.BanachSpace.At(L, norm),
				hilbert_space.NormedSpace.At(L, norm)))
		realModule := a.Have(
			"the complex module is a real module by scalar restriction",
			"module_on(real_ring, «R»)",
			By(
				complexModule,
				complex_field.OfRealRingHomomorphism,
				hom_module.RestrictScalarsModuleOn.At(realRing, complexRing, embedding, L)))
		quotientOperations := a.Have(
			"scalar restriction keeps the Lp carrier and uses the ambient class operations",
			"«R».carrier = «L».carrier ∧ "+
				"«R».zero = ae_module(Ω, S, μ).zero ∧ "+
				"«R».add = ae_module(Ω, S, μ).add ∧ "+
				"(∀c:real. ∀Q:set(A → complex). «R».smul(c, Q) = ae_module(Ω, S, μ).smul(complex_of_real(c), Q))",
			Simp(
				Fwd(module_record.ScalarRestrictionDef),
				Fwd(lp_space.LpModuleDef),
				Fwd(almost_everywhere_function.AEModuleDef),
				Fwd(submodule.QuotientModuleDef),
				Fwd(lp_space.LpFunctionModuleDef),
				Fwd(module_record.RestrictModuleFields),
				Fwd(module_record.ModAddDef),
				Fwd(module_record.ModZeroDef),
				Fwd(module_record.ModSmulDef),
				Fwd(module_record.ModCarrierDef)),
			Basic())
		measurableModule := a.Have(
			"the normalized measurable functions form a complex module",
			"module_on(complex_ring, measurable_function_module(Ω, S))",
			By(sigma, almost_everywhere_function.MeasurableFunctionModule.At(Ω, S)))
		project := a.Have(
			"the projection to the ambient quotient is linear",
			"module_homomorphism(complex_ring, measurable_function_module(Ω, S), ae_module(Ω, S, μ), «π»)",
			Simp(Fwd(almost_everywhere_function.AEModuleDef)),
			By(
				measurableModule,
				measure,
				almost_everywhere_function.NullFunctionSubmodule.At(Ω, S, μ),
				module_homomorphism.ProjectionHom.At(complexRing, M, nulls)))
		classOfEmbedding := a.Have(
			"the real class projects the normalized complex embedding",
			"∀f:(A → real). real_ae_class(Ω, S, μ, f) = «π»(«E»(f))",
			Simp(
				Fwd(almost_everywhere_function.RealAEClassDef),
				Fwd(almost_everywhere_function.AEClassDef),
				Fwd(group.CosetMapDef)),
			Basic())
		embedded := a.Have(
			"real measurable functions embed into the ambient function module",
			"∀f:(A → real). real_measurable(Ω, S, f) ⇒ «E»(f) ∈ measurable_function_module(Ω, S).carrier",
			Derive(func(b *Argument) {
				f := b.FixAs[Fun[A, Real]]("f")
				measurable := b.Assume()
				ef := b.TermAs[Fun[A, Complex]]("«E»(f)")
				raw := b.TermAs[Fun[A, Complex]]("«e»(f)")
				coordinates := b.Have(
					"on the carrier the real part is f and the imaginary part is zero",
					"∀x:A. x ∈ Ω ⇒ re(«E»(f)(x)) = f(x) ∧ im(«E»(f)(x)) = &0",
					Derive(func(c *Argument) {
						x := c.FixAs[A]("x")
						inside := c.Assume()
						c.Show(
							"normalization leaves the embedded value unchanged on Ω",
							By(
								inside,
								functions.NormalizeOnIn.At(Ω, zero, raw, x),
								complex_field.PartsOfReal.At(c.TermAs[Real]("f(x)"))))
					}))
				realPart := b.TermAs[Fun[A, Real]]("λx:A. re(«E»(f)(x))")
				imagPart := b.TermAs[Fun[A, Real]]("λx:A. im(«E»(f)(x))")
				constant := b.TermAs[Fun[A, Real]]("«ζ»")
				realLine := b.TermAs[Set[Real]]("𝕌")
				borel := b.TermAs[Set[Set[Real]]]("borel_sets(real_topology)")
				rmeas := b.Have(
					"the real part agrees with the measurable function on Ω",
					"real_measurable(Ω, S, λx:A. re(«E»(f)(x)))",
					By(
						measurable,
						coordinates,
						measurable_function.RealMeasurableDef.At(Ω, S, f),
						measurable_function.RealMeasurableDef.At(Ω, S, realPart),
						measurable_space.MeasurableCongruence.At(Ω, S, realLine, borel, f, realPart)))
				imeas := b.Have(
					"the imaginary part agrees with the measurable zero function on Ω",
					"real_measurable(Ω, S, λx:A. im(«E»(f)(x)))",
					By(
						sigma,
						coordinates,
						measurable_function.RealMeasurableConst.At(Ω, S, zeroReal),
						measurable_function.RealMeasurableDef.At(Ω, S, constant),
						measurable_function.RealMeasurableDef.At(Ω, S, imagPart),
						measurable_space.MeasurableCongruence.At(Ω, S, realLine, borel, constant, imagPart)))
				outside := b.Have(
					"the embedded function vanishes off Ω",
					"∀x:A. x ∉ Ω ⇒ «E»(f)(x) = complex_of_real(&0)",
					By(At(functions.NormalizeOnOut.Inst(
						TypeBinder.BindA[A](), TypeBinder.BindB[Complex]()), Ω, zero, raw)))
				b.Show(
					"both parts are measurable and normalization gives zero outside",
					Simp(
						Fwd(almost_everywhere_function.MeasurableFunctionModuleDef),
						Fwd(module_record.RestrictModuleFields)),
					BySets(
						rmeas,
						imeas,
						outside,
						complex_measure_integral.ComplexMeasurableDef.At(Ω, S, ef),
						almost_everywhere_function.MeasurableFunctionsDef.At(Ω, S)))
			}))
		pointwise := Simp(
			Fwd(almost_everywhere_function.MeasurableFunctionModuleDef),
			Fwd(module_record.RestrictModuleFields),
			Fwd(function_module.FunctionModuleDef),
			Fwd(function_module.FunAddDef),
			Fwd(function_module.FunSmulDef),
			Fwd(function_module.FunZeroDef),
			Fwd(module_record.RegularModuleDef),
			Fwd(complex_field.ComplexRingDef),
			Fwd(module_record.ModAddDef),
			Fwd(module_record.ModSmulDef),
			Fwd(module_record.ModZeroDef),
			Fwd(functions.NormalizeOnDef))
		zeroFunction := a.Have(
			"the embedded zero is the zero function of the measurable module",
			"«E»(«ζ») = measurable_function_module(Ω, S).zero",
			Funext(),
			StripQuant(),
			pointwise,
			Basic())
		zeroClass := a.Have(
			"the restricted module zero has the real zero representative",
			"«R».zero = real_ae_class(Ω, S, μ, «ζ»)",
			By(
				project,
				quotientOperations,
				zeroFunction,
				classOfEmbedding.At(a.TermAs[Fun[A, Real]]("«ζ»")),
				module_homomorphism.HomZero.At(complexRing, M, V, projection)))
		pointwiseSum := a.Have(
			"the normalized complex embedding preserves sums",
			"∀f g:(A → real). measurable_function_module(Ω, S).add(«E»(f), «E»(g)) = «E»(λx:A. f(x) + g(x))",
			StripQuant(),
			Funext(),
			Derive(func(b *Argument) {
				b.FixAs[A]("x")
				b.Cases(b.TermAs[Bool]("x ∈ Ω"))
				b.When(
					"on Ω the real embedding preserves pointwise addition",
					func(c *Argument, inside Fact) {
						c.Show(
							"add the embedded values",
							pointwise,
							By(inside, complex_field.OfRealAdd))
					})
				b.Otherwise(
					"off Ω all the normalized terms are zero",
					func(c *Argument, outside Fact) {
						c.Show(
							"the sum of the two zeros is zero",
							pointwise,
							ByArith(outside))
					})
			}))
		pointwiseScale := a.Have(
			"the normalized complex embedding preserves real scaling",
			"∀c:real. ∀f:(A → real). "+
				"    measurable_function_module(Ω, S).smul(complex_of_real(c), «E»(f)) = «E»(λx:A. c * f(x))",
			StripQuant(),
			Funext(),
			Derive(func(b *Argument) {
				b.FixAs[A]("x")
				b.Cases(b.TermAs[Bool]("x ∈ Ω"))
				b.When(
					"on Ω the real embedding preserves pointwise multiplication",
					func(c *Argument, inside Fact) {
						c.Show(
							"multiply the embedded values",
							pointwise,
							By(inside, complex_field.OfRealMul))
					})
				b.Otherwise(
					"off Ω the normalized function vanishes",
					func(c *Argument, outside Fact) {
						c.Show(
							"scaling zero gives zero",
							pointwise,
							ByArith(outside))
					})
			}))
		classSum := a.Have(
			"adding real classes gives the class of the pointwise real sum",
			Statement{
				Binders:    "∀f g:(A → real).",
				Hypotheses: []string{"real_measurable(Ω, S, f)", "real_measurable(Ω, S, g)"},
				Conclusion: "«R».add(real_ae_class(Ω, S, μ, f), real_ae_class(Ω, S, μ, g)) = " +
					"real_ae_class(Ω, S, μ, λx:A. f(x) + g(x))",
			},
			Derive(func(b *Argument) {
				f := b.FixAs[Fun[A, Real]]("f")
				g := b.FixAs[Fun[A, Real]]("g")
				measurable := b.Assume()
				ef := b.TermAs[Fun[A, Complex]]("«E»(f)")
				eg := b.TermAs[Fun[A, Complex]]("«E»(g)")
				sum := b.TermAs[Fun[A, Real]]("λx:A. f(x) + g(x)")
				projectSum := b.Have(
					"projection preserves the sum of the embedded representatives",
					"«π»(measurable_function_module(Ω, S).add(«E»(f), «E»(g))) = "+
						"ae_module(Ω, S, μ).add(«π»(«E»(f)), «π»(«E»(g)))",
					By(
						project,
						measurable,
						embedded.At(f),
						embedded.At(g),
						module_homomorphism.HomAdd.At(complexRing, M, V, projection, ef, eg)))
				b.Show(
					"the same sum acts on the restricted quotient and the ambient quotient",
					By(
						quotientOperations,
						projectSum,
						pointwiseSum.At(f, g),
						classOfEmbedding.At(f),
						classOfEmbedding.At(g),
						classOfEmbedding.At(sum)))
			}))
		classScale := a.Have(
			"real scaling of a class gives the class of the pointwise real multiple",
			Statement{
				Binders:    "∀c:real. ∀f:(A → real).",
				Hypotheses: []string{"c ∈ real_ring.carrier", "real_measurable(Ω, S, f)"},
				Conclusion: "«R».smul(c, real_ae_class(Ω, S, μ, f)) = real_ae_class(Ω, S, μ, λx:A. c * f(x))",
			},
			Derive(func(b *Argument) {
				c := b.FixAs[Real]("c")
				f := b.FixAs[Fun[A, Real]]("f")
				given := b.Assume()
				ef := b.TermAs[Fun[A, Complex]]("«E»(f)")
				ec := b.TermAs[Complex]("complex_of_real(c)")
				multiple := b.TermAs[Fun[A, Real]]("λx:A. c * f(x)")
				projectScale := b.Have(
					"projection takes the scaled embedding to the scaled class",
					"«π»(measurable_function_module(Ω, S).smul(complex_of_real(c), «E»(f))) = "+
						"ae_module(Ω, S, μ).smul(complex_of_real(c), «π»(«E»(f)))",
					By(
						project,
						given,
						embedded.At(f),
						complex_field.OfRealRingHomomorphism,
						ring_homomorphism.MapIn.At(realRing, complexRing, embedding, c),
						module_homomorphism.HomSmul.At(complexRing, M, V, projection, ec, ef)))
				scalings := b.Have(
					"real scalar action is complex action by the embedded scalar",
					"«R».smul(c, real_ae_class(Ω, S, μ, f)) = "+
						"ae_module(Ω, S, μ).smul(complex_of_real(c), real_ae_class(Ω, S, μ, f))",
					By(quotientOperations))
				b.Show(
					"apply the pointwise scaling identity under the projection",
					By(
						scalings,
						projectScale,
						pointwiseScale.At(c, f),
						classOfEmbedding.At(f),
						classOfEmbedding.At(multiple)))
			}))
		members := a.Have(
			"the carrier consists of Lp classes with a real measurable representative",
			"∀Q:set(A → complex). "+
				"    Q ∈ «N» ⇔ "+
				"    Q ∈ «R».carrier ∧ (∃f:(A → real). real_measurable(Ω, S, f) ∧ Q = real_ae_class(Ω, S, μ, f))",
			BySets())
		within := a.Have(
			"the real classes lie in the restricted Lp carrier",
			"«N» ⊆ «R».carrier",
			BySets())
		additive := module.AddGroupOn.Read(realModule)
		additiveOps := a.Have(
			"the additive group has the real module's carrier, zero and sum",
			"module_additive_group(«R»).carrier = «R».carrier ∧ "+
				"module_additive_group(«R»).one = «R».zero ∧ "+
				"module_additive_group(«R»).mul = «R».add",
			Simp(
				Fwd(module_record.ModuleAdditiveGroupDef),
				Fwd(group.GroupCarrierDef),
				Fwd(group.GroupOneDef),
				Fwd(group.GroupMulDef)),
			Basic())
		zeroIn := a.Have(
			"the zero class belongs to the real submodule carrier",
			"«R».zero ∈ «N»",
			Derive(func(b *Argument) {
				zeroTerm := b.TermAs[Set[Fun[A, Complex]]]("«R».zero")
				inCarrier := b.Have(
					"the additive identity belongs to the restricted Lp carrier",
					"«R».zero ∈ «R».carrier",
					By(additiveOps, group.OneIn.Read(additive)))
				representsZero := b.Have(
					"the constant zero function is a measurable real representative",
					"∃f:(A → real). real_measurable(Ω, S, f) ∧ «R».zero = real_ae_class(Ω, S, μ, f)",
					Witness(b.TermAs[Fun[A, Real]]("«ζ»")),
					By(sigma, zeroClass, measurable_function.RealMeasurableConst.At(Ω, S, zeroReal)))
				b.Show(
					"the zero has both carrier membership and the real representative",
					By(inCarrier, representsZero, members.At(zeroTerm)))
			}))
		addIn := a.Have(
			"the sum of two classes in the real carrier lies in the real carrier",
			"∀Q U:set(A → complex). Q ∈ «N» ∧ U ∈ «N» ⇒ «R».add(Q, U) ∈ «N»",
			Derive(func(b *Argument) {
				Q := b.FixAs[Set[Fun[A, Complex]]]("Q")
				U := b.FixAs[Set[Fun[A, Complex]]]("U")
				summands := b.Assume()
				f, fRep := b.ObtainAs[Fun[A, Real]](
					"choose a measurable real representative of the first summand",
					"∃f:(A → real). real_measurable(Ω, S, f) ∧ Q = real_ae_class(Ω, S, μ, f)",
					By(summands, members.At(Q)))
				g, gRep := b.ObtainAs[Fun[A, Real]](
					"choose a measurable real representative of the second summand",
					"∃g:(A → real). real_measurable(Ω, S, g) ∧ U = real_ae_class(Ω, S, μ, g)",
					By(summands, members.At(U)))
				inCarrier := b.Have(
					"the sum stays in the restricted Lp carrier",
					"«R».add(Q, U) ∈ «R».carrier",
					By(
						additiveOps,
						summands,
						members.At(Q),
						members.At(U),
						group.MulIn.Read(additive).AsFact().At(Q, U)))
				realSum := b.Have(
					"the sum has the pointwise real sum as a representative",
					"∃h:(A → real). real_measurable(Ω, S, h) ∧ «R».add(Q, U) = real_ae_class(Ω, S, μ, h)",
					Witness(b.TermAs[Fun[A, Real]]("λx:A. f(x) + g(x)")),
					By(sigma, fRep, gRep, classSum.At(f, g), measurable_function.RealMeasurableAdd.At(Ω, S, f, g)))
				b.Show(
					"the sum has both required properties",
					By(inCarrier, realSum, members.At(b.TermAs[Set[Fun[A, Complex]]]("«R».add(Q, U)"))))
			}))
		scaleIn := a.Have(
			"the real carrier is closed under real scalar multiplication",
			"∀c:real. ∀Q:set(A → complex). c ∈ real_ring.carrier ∧ Q ∈ «N» ⇒ «R».smul(c, Q) ∈ «N»",
			Derive(func(b *Argument) {
				c := b.FixAs[Real]("c")
				Q := b.FixAs[Set[Fun[A, Complex]]]("Q")
				given := b.Assume()
				f, representative := b.ObtainAs[Fun[A, Real]](
					"choose a measurable real representative of the class",
					"∃f:(A → real). real_measurable(Ω, S, f) ∧ Q = real_ae_class(Ω, S, μ, f)",
					By(given, members.At(Q)))
				inCarrier := b.Have(
					"real scalar multiplication stays in the restricted Lp carrier",
					"«R».smul(c, Q) ∈ «R».carrier",
					By(given, members.At(Q), module.SmulIn.Read(realModule).AsFact().At(c, Q)))
				realMultiple := b.Have(
					"the pointwise real multiple represents the scaled class",
					"∃h:(A → real). real_measurable(Ω, S, h) ∧ «R».smul(c, Q) = real_ae_class(Ω, S, μ, h)",
					Witness(b.TermAs[Fun[A, Real]]("λx:A. c * f(x)")),
					By(
						sigma,
						given,
						representative,
						classScale.At(c, f),
						measurable_function.RealMeasurableScale.At(Ω, S, f, c)))
				b.Show(
					"the multiple has both required properties",
					By(inCarrier, realMultiple, members.At(b.TermAs[Set[Fun[A, Complex]]]("«R».smul(c, Q)"))))
			}))
		realSubmodule := a.Have(
			"the classes with real representatives form a real submodule",
			"submodule(real_ring, «R», «N»)",
			By(realModule, within, zeroIn, addIn, scaleIn, submodule.SubmoduleCriterion.At(realRing, R, N)))
		a.Show(
			"restrict the real module to the submodule carrier",
			Simp(Fwd(lp_space.LpRealModuleDef)),
			By(realModule, realSubmodule, submodule.SubmoduleModuleOn.At(realRing, R, N)))
	}),
})}
