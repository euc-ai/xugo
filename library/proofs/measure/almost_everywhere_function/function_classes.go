// function_classes.go — the complex function modules over a measure space
// and the almost everywhere classes of their members: the measurable
// functions vanishing off Ω as a submodule of all functions vanishing there,
// the null functions as a submodule of them, extension by zero, and the
// classes as cosets of the null functions.

package almost_everywhere_function

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/quotient_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/function_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/submodule"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_field"
	"github.com/euc-ai/xugo/library/proofs/measure/complex_measure_integral"
	"github.com/euc-ai/xugo/library/proofs/measure/measurable_function"
	"github.com/euc-ai/xugo/library/proofs/measure/measure_space"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/measurable_space"
	"github.com/euc-ai/xugo/library/registry"
)

// ComplexFunctionModuleRecord reads the complex function module as the
// pointwise operations and the carrier of functions vanishing off Ω.
var ComplexFunctionModuleRecord = complexFunctionModuleRecordThm{family.Add(registry.ProofEntry{
	Name: "ComplexFunctionModuleRecord",
	Key:  "prop_9f371d608570fec",
	Build: family.Theorem("∀Ω:set(A). "+
		"    function_module(regular_module(complex_ring), Ω) = "+
		"    mk_module(λf:(A → complex). λg:(A → complex). λx:A. f(x) + g(x), "+
		"        λx:A. &0, "+
		"        λf:(A → complex). λx:A. -f(x), "+
		"        λc:complex. λf:(A → complex). λx:A. c * f(x), "+
		"        fun_module(complex_of_real(&0), 𝕌, Ω))",
		func(a *Argument, Ω *Expr[Set[A]]) {
			a.Do(
				Simp(
					Fwd(complex_field.ComplexRingDef),
					Fwd(function_module.FunctionModuleDef),
					Fwd(module_record.RegularModuleDef),
					Fwd(function_module.FunAddDef),
					Fwd(function_module.FunZeroDef),
					Fwd(function_module.FunNegDef),
					Fwd(function_module.FunSmulDef)),
				Basic(),
			)
		}),
})}

// MeasurableFunctionModuleRecord reads the measurable restriction with its
// pointwise operations and its measurable carrier.
var MeasurableFunctionModuleRecord = measurableFunctionModuleRecordThm{family.Add(registry.ProofEntry{
	Name: "MeasurableFunctionModuleRecord",
	Key:  "prop_284d5ce967d3afb2",
	Build: family.Theorem("∀Ω:set(A). ∀S:set(set(A)). "+
		"    measurable_function_module(Ω, S) = "+
		"    mk_module(λf:(A → complex). λg:(A → complex). λx:A. f(x) + g(x), "+
		"        λx:A. &0, "+
		"        λf:(A → complex). λx:A. -f(x), "+
		"        λc:complex. λf:(A → complex). λx:A. c * f(x), "+
		"        measurable_functions(Ω, S))",
		func(a *Argument, Ω *Expr[Set[A]], S *Expr[Set[Set[A]]]) {
			a.Do(
				Simp(
					Fwd(MeasurableFunctionModuleDef),
					Fwd(ComplexFunctionModuleRecord),
					Fwd(module_record.RestrictModuleDef),
					Fwd(module_record.ModAddDef),
					Fwd(module_record.ModZeroDef),
					Fwd(module_record.ModNegDef),
					Fwd(module_record.ModSmulDef)),
				Basic())
		}),
})}

// MeasurableFunctionModule equips the measurable functions vanishing
// off Ω with the operations of the ambient complex function module.
var MeasurableFunctionModule = measurableFunctionModuleThm{family.Add(registry.ProofEntry{
	Name: "MeasurableFunctionModule",
	Key:  "prop_77a293314edf05fa",
	Build: family.Theorem(Statement{
		Binders:    "∀Ω:set(A). ∀S:set(set(A)).",
		Hypotheses: []string{"sigma_algebra_on(Ω, S)"},
		Abbrev: Abbrev{
			{Name: "V", Text: "function_module(regular_module(complex_ring), Ω)"},
		},
		Conclusion: "submodule(complex_ring, «V», measurable_functions(Ω, S)) ∧ " +
			"module_on(complex_ring, measurable_function_module(Ω, S))",
	}, func(a *Argument, Ω *Expr[Set[A]], S *Expr[Set[Set[A]]], sigma Fact) {
		regular := module.RegularModuleOn.Read(complex_field.CommRingOn)
		ambient := a.Have(
			"the ambient functions form a complex module",
			"module_on(complex_ring, «V»)",
			By(function_module.FunModuleOn.Read(regular)))
		within := a.Have(
			"each measurable function in the restriction vanishes off Ω",
			"measurable_functions(Ω, S) ⊆ «V».carrier",
			Simp(
				Fwd(ComplexFunctionModuleRecord),
				Fwd(module_record.ModCarrierDef),
				Fwd(function_module.FunModuleDef),
				Fwd(MeasurableFunctionsDef)),
			BySets())
		zero := a.Have(
			"the zero function is measurable and vanishes off Ω",
			"«V».zero ∈ measurable_functions(Ω, S)",
			Simp(
				Fwd(ComplexFunctionModuleRecord),
				Fwd(module_record.ModZeroDef),
				Fwd(MeasurableFunctionsDef),
				Fwd(complex_measure_integral.ComplexMeasurableDef)),
			By(sigma, measurable_function.RealMeasurableConst))
		sums := a.Have(
			"sums are measurable and vanish off Ω",
			Statement{
				Binders: "∀f g:(A → complex).",
				Hypotheses: []string{
					"f ∈ measurable_functions(Ω, S)",
					"g ∈ measurable_functions(Ω, S)",
				},
				Conclusion: "«V».add(f, g) ∈ measurable_functions(Ω, S)",
			},
			Simp(Fwd(ComplexFunctionModuleRecord), Fwd(module_record.ModAddDef), Fwd(MeasurableFunctionsDef)),
			Derive(func(b *Argument) {
				f := b.FixAs[Fun[A, Complex]]("f")
				g := b.FixAs[Fun[A, Complex]]("g")
				members := b.Assume()
				addition := abelian_group.Group.Read(complex_field.AddGroup)
				zeroSum := b.Have(
					"the sum of two zeros is zero",
					"complex_of_real(&0) + &0 = &0",
					Simp(Fwd(group.LeftIdentity.Read(addition))),
					Basic())
				b.Show(
					"the pointwise sum lies in the measurable carrier",
					By(members, sigma, zeroSum, complex_measure_integral.ComplexMeasurableAdd.At(Ω, S, f, g)))
			}))
		multiples := a.Have(
			"constant multiples are measurable and vanish off Ω",
			Statement{
				Binders: "∀c:complex. ∀f:(A → complex).",
				Hypotheses: []string{
					"c ∈ complex_ring.carrier",
					"f ∈ measurable_functions(Ω, S)",
				},
				Conclusion: "«V».smul(c, f) ∈ measurable_functions(Ω, S)",
			},
			Simp(Fwd(ComplexFunctionModuleRecord), Fwd(module_record.ModSmulDef), Fwd(MeasurableFunctionsDef)),
			Derive(func(b *Argument) {
				c := b.FixAs[Complex]("c")
				f := b.FixAs[Fun[A, Complex]]("f")
				members := b.Assume()
				b.Show(
					"the pointwise multiple lies in the measurable carrier",
					By(
						members,
						sigma,
						comm_ring.MulRightZero.Read(complex_field.CommRing).At(c),
						complex_measure_integral.ComplexMeasurableScale.At(Ω, S, f, c)))
			}))
		sub := a.Have(
			"the measurable functions form a submodule",
			"submodule(complex_ring, «V», measurable_functions(Ω, S))",
			By(multiples, sums, ambient, zero, within, submodule.SubmoduleCriterion))
		a.Show(
			"the restricted operations give the measurable function module",
			Simp(Fwd(MeasurableFunctionModuleDef)),
			By(ambient, sub, submodule.SubmoduleModuleOn))
	}),
})}

// NullFunctionSubmodule equips the almost-everywhere classes with the quotient
// module structure, since sums and scalar multiples preserve vanishing almost
// everywhere.
var NullFunctionSubmodule = nullFunctionSubmoduleThm{family.Add(registry.ProofEntry{
	Name: "NullFunctionSubmodule",
	Key:  "prop_d49c835206d57419",
	Build: family.Theorem(Statement{
		Binders:    "∀Ω:set(A). ∀S:set(set(A)). ∀μ:(set(A) → extended_nonneg_real).",
		Hypotheses: []string{"measure_on(Ω, S, μ)"},
		Conclusion: "submodule(complex_ring, " +
			"    measurable_function_module(Ω, S), " +
			"    null_functions(Ω, S, μ)) ∧ " +
			"module_on(complex_ring, ae_module(Ω, S, μ))",
	}, func(
		a *Argument,
		Ω *Expr[Set[A]],
		S *Expr[Set[Set[A]]],
		μ *Arrow[Set[A], ExtendedNonnegReal],
		measure Fact,
	) {
		ambient := a.Have(
			"the measure's sigma algebra gives the measurable function module",
			"module_on(complex_ring, measurable_function_module(Ω, S))",
			By(measure_space.MeasureSigmaAlgebra.Read(measure), MeasurableFunctionModule.At(Ω, S)))
		additive := module.AddGroupOn.Read(ambient)
		null := a.Have(
			"null functions are measurable functions that vanish almost everywhere",
			"∀f:(A → complex). "+
				"    f ∈ null_functions(Ω, S, μ) ⇔ "+
				"    f ∈ measurable_function_module(Ω, S).carrier ∧ measure_ae(Ω, S, μ, λx:A. f(x) = &0)",
			Simp(Fwd(NullFunctionsDef), Fwd(MeasurableFunctionModuleRecord), Fwd(module_record.ModCarrierDef)),
			BySets())
		within := a.Have(
			"null functions lie in the measurable carrier",
			"null_functions(Ω, S, μ) ⊆ measurable_function_module(Ω, S).carrier",
			BySets(null))
		zero := a.Have(
			"the zero function vanishes everywhere",
			"measurable_function_module(Ω, S).zero ∈ null_functions(Ω, S, μ)",
			Derive(func(b *Argument) {
				vanishes := b.Have(
					"the zero function vanishes almost everywhere",
					"measure_ae(Ω, S, μ, λx:A. measurable_function_module(Ω, S).zero(x) = &0)",
					Simp(Fwd(MeasurableFunctionModuleRecord), Fwd(module_record.ModZeroDef)),
					By(measure, measure_space.AEOfEverywhere))
				zeroFunction := b.TermAs[Fun[A, Complex]]("measurable_function_module(Ω, S).zero")
				b.Show(
					"zero lies in the null submodule",
					By(vanishes, group.OneIn.Read(additive), null.At(zeroFunction)))
			}))
		sums := a.Have(
			"the sum vanishes almost everywhere when both summands do",
			Statement{
				Binders:    "∀f g:(A → complex).",
				Hypotheses: []string{"f ∈ null_functions(Ω, S, μ)", "g ∈ null_functions(Ω, S, μ)"},
				Conclusion: "measurable_function_module(Ω, S).add(f, g) ∈ null_functions(Ω, S, μ)",
			},
			Derive(func(b *Argument) {
				f := b.FixAs[Fun[A, Complex]]("f")
				g := b.FixAs[Fun[A, Complex]]("g")
				members := b.Assume()
				both := b.Have(
					"both summands vanish on the same full-measure set",
					"measure_ae(Ω, S, μ, λx:A. f(x) = &0 ∧ g(x) = &0)",
					By(
						measure,
						members,
						null.At(f),
						null.At(g),
						measure_space.AEConjunction.At(Ω, S, μ,
							b.TermAs[Set[A]]("λx:A. f(x) = &0"), b.TermAs[Set[A]]("λx:A. g(x) = &0"))))
				addition := abelian_group.Group.Read(complex_field.AddGroup)
				points := b.Have(
					"the pointwise sum is zero wherever both summands are zero",
					"∀x:A. x ∈ Ω ∧ (f(x) = &0 ∧ g(x) = &0) ⇒ measurable_function_module(Ω, S).add(f, g, x) = &0",
					Simp(Fwd(MeasurableFunctionModuleRecord), Fwd(module_record.ModAddDef)),
					By(Normalized, group.LeftIdentity.Read(addition).At(b.TermAs[Complex]("complex_of_real(&0)"))))
				sumIsZero := b.TermAs[Set[A]]("λx:A. measurable_function_module(Ω, S).add(f, g, x) = &0")
				vanishes := b.Have(
					"the sum vanishes on that full-measure set",
					"measure_ae(Ω, S, μ, λx:A. measurable_function_module(Ω, S).add(f, g, x) = &0)",
					By(
						points,
						both,
						measure_space.AEMono.At(Ω, S, μ,
							b.TermAs[Set[A]]("λx:A. f(x) = &0 ∧ g(x) = &0"), sumIsZero)))
				sum := b.TermAs[Fun[A, Complex]]("measurable_function_module(Ω, S).add(f, g)")
				b.Show(
					"the sum lies in the null submodule",
					By(members, null.At(f), null.At(g), At(group.MulIn.Read(additive), f, g), vanishes, null.At(sum)))
			}))
		multiples := a.Have(
			"scalar multiplication preserves vanishing almost everywhere",
			Statement{
				Binders:    "∀c:complex. ∀f:(A → complex).",
				Hypotheses: []string{"c ∈ complex_ring.carrier", "f ∈ null_functions(Ω, S, μ)"},
				Conclusion: "measurable_function_module(Ω, S).smul(c, f) ∈ null_functions(Ω, S, μ)",
			},
			Derive(func(b *Argument) {
				c := b.FixAs[Complex]("c")
				f := b.FixAs[Fun[A, Complex]]("f")
				members := b.Assume()
				points := b.Have(
					"a scalar multiple of zero is zero at each point",
					"∀x:A. x ∈ Ω ∧ f(x) = &0 ⇒ measurable_function_module(Ω, S).smul(c, f, x) = &0",
					Simp(Fwd(MeasurableFunctionModuleRecord), Fwd(module_record.ModSmulDef)),
					By(Normalized, comm_ring.MulRightZero.Read(complex_field.CommRing).At(c)))
				multipleIsZero := b.TermAs[Set[A]]("λx:A. measurable_function_module(Ω, S).smul(c, f, x) = &0")
				vanishes := b.Have(
					"the multiple vanishes wherever the function does",
					"measure_ae(Ω, S, μ, λx:A. measurable_function_module(Ω, S).smul(c, f, x) = &0)",
					By(
						points,
						members,
						null.At(f),
						measure_space.AEMono.At(Ω, S, μ,
							b.TermAs[Set[A]]("λx:A. f(x) = &0"), multipleIsZero)))
				multiple := b.TermAs[Fun[A, Complex]]("measurable_function_module(Ω, S).smul(c, f)")
				b.Show(
					"the multiple lies in the null submodule",
					By(members, null.At(f), At(module.SmulIn.Read(ambient), c, f), vanishes, null.At(multiple)))
			}))
		sub := a.Have(
			"the null functions form a submodule",
			"submodule(complex_ring, measurable_function_module(Ω, S), null_functions(Ω, S, μ))",
			By(ambient, within, zero, sums, multiples, submodule.SubmoduleCriterion))
		a.Show(
			"the almost-everywhere module is the quotient by the null submodule",
			SplitConj(
				Case(
					"they are a submodule of the measurable function module",
					By(sub)),
				Case(
					"the quotient inherits the complex module structure",
					Simp(Fwd(AEModuleDef)),
					By(ambient, sub, submodule.QuotientModuleOn))))
	}),
})}

// NullFunctionsSubgroup — under a measure the measurable functions form an
// additive group, and the null functions a subgroup of it. The measurable
// functions form a module over the measure's sigma algebra, its additive
// group is a group, and the null functions are a submodule, so an additive
// subgroup.
var NullFunctionsSubgroup = nullFunctionsSubgroupThm{family.Add(registry.ProofEntry{
	Name: "NullFunctionsSubgroup",
	Key:  "prop_99a8d77474e9c358",
	Build: family.Theorem(Statement{
		Binders:    "∀Ω:set(A). ∀S:set(set(A)). ∀μ:(set(A) → extended_nonneg_real).",
		Hypotheses: []string{"measure_on(Ω, S, μ)"},
		Conclusion: "group_on(«AdditiveGroup») ∧ subgroup(«AdditiveGroup», null_functions(Ω, S, μ))",
		Abbrev: Abbrev{
			{Name: "AdditiveGroup", Text: "module_additive_group(measurable_function_module(Ω, S))"},
		},
	}, func(
		a *Argument,
		Ω *Expr[Set[A]],
		S *Expr[Set[Set[A]]],
		μ *Arrow[Set[A], ExtendedNonnegReal],
		measure Fact,
	) {
		ring := a.TermAs[module_record.RingOps[Complex]]("complex_ring")
		M := a.TermAs[module_record.ModuleOps[Complex, Fun[A, Complex]]]("measurable_function_module(Ω, S)")
		nulls := a.TermAs[Set[Fun[A, Complex]]]("null_functions(Ω, S, μ)")
		ambient := a.Have(
			"the measurable functions form a complex module",
			"module_on(complex_ring, measurable_function_module(Ω, S))",
			By(measure_space.MeasureSigmaAlgebra.Read(measure), MeasurableFunctionModule.At(Ω, S)))
		a.Show(
			"its additive group is a group, and the null submodule an additive subgroup",
			By(
				measure,
				module.AddGroupOn.Read(ambient),
				NullFunctionSubmodule.At(Ω, S, μ),
				submodule.SubmoduleSubgroup.At(ring, M, nulls)))
	}),
})}

// NormalizeOnMeasurable — extending a complex-measurable function by zero
// off Ω gives a member of measurable_functions. On Ω the extension keeps the
// values of f, so each real component of it agrees there with the measurable
// component of f, and off Ω it is zero.
var NormalizeOnMeasurable = normalizeOnMeasurableThm{family.Add(registry.ProofEntry{
	Name: "NormalizeOnMeasurable",
	Key:  "prop_5e41b86d37f0f6b3",
	Build: family.Theorem(Statement{
		Binders:    "∀Ω:set(A). ∀S:set(set(A)). ∀f:(A → complex).",
		Hypotheses: []string{"complex_measurable(Ω, S, f)"},
		Conclusion: "normalize_on(Ω, &0, f) ∈ measurable_functions(Ω, S)",
	}, func(a *Argument, Ω *Expr[Set[A]], S *Expr[Set[Set[A]]], f *Arrow[A, Complex], measurable Fact) {
		zero := a.TermAs[Complex]("complex_of_real(&0)")
		components := a.Have(
			"real-valued components preserve measurability under the extension",
			Statement{
				Binders:    "∀k:(complex → real).",
				Hypotheses: []string{"real_measurable(Ω, S, λx:A. k(f(x)))"},
				Conclusion: "real_measurable(Ω, S, λx:A. k(normalize_on(Ω, &0, f, x)))",
			},
			Derive(func(b *Argument) {
				b.FixAs[Fun[Complex, Real]]("k")
				realMeasurable := b.Assume()
				agree := b.Have(
					"the component depends only on values on Ω",
					"∀x:A. x ∈ Ω ⇒ k(f(x)) = k(normalize_on(Ω, &0, f, x))",
					b.ForEach(func(x *Expr[A]) Action {
						return By(Normalized, functions.NormalizeOnIn.At(Ω, zero, f, x))
					}))
				b.Show(
					"pointwise agreement on Ω preserves real measurability",
					By(
						agree,
						realMeasurable,
						measurable_function.RealMeasurableDef,
						measurable_space.MeasurableCongruence.At(
							Ω, S,
							b.TermAs[Set[Real]]("𝕌"),
							b.TermAs[Set[Set[Real]]]("borel_sets(real_topology)"),
							b.TermAs[Fun[A, Real]]("λx:A. k(f(x))"),
							b.TermAs[Fun[A, Real]]("λx:A. k(normalize_on(Ω, &0, f, x))"))))
			}))
		extended := a.TermAs[Fun[A, Complex]]("normalize_on(Ω, &0, f)")
		extendedMeasurable := a.Have(
			"both components of the extension are measurable",
			"complex_measurable(Ω, S, normalize_on(Ω, &0, f))",
			By(
				measurable,
				components.At(a.TermAs[Fun[Complex, Real]]("complex_re")),
				components.At(a.TermAs[Fun[Complex, Real]]("complex_im")),
				complex_measure_integral.ComplexMeasurableDef.At(Ω, S, f),
				complex_measure_integral.ComplexMeasurableDef.At(Ω, S, extended)))
		a.Show(
			"the extension is measurable and zero off Ω",
			BySets(
				extendedMeasurable,
				MeasurableFunctionsDef.At(Ω, S),
				At(functions.NormalizeOnOut.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[Complex]()), Ω, zero, f)))
	}),
})}

// MeasurableNormalizeOn — extending a measurable function by zero off Ω
// leaves it unchanged. On Ω normalization keeps its values, and off Ω both
// sides are zero, since a measurable function of the family vanishes there.
var MeasurableNormalizeOn = measurableNormalizeOnThm{family.Add(registry.ProofEntry{
	Name: "MeasurableNormalizeOn",
	Key:  "prop_6665fae35c1ea2c7",
	Build: family.Theorem(Statement{
		Binders:    "∀Ω:set(A). ∀S:set(set(A)). ∀f:(A → complex).",
		Hypotheses: []string{"f ∈ measurable_functions(Ω, S)"},
		Conclusion: "normalize_on(Ω, &0, f) = f",
	}, func(a *Argument, Ω *Expr[Set[A]], S *Expr[Set[Set[A]]], f *Arrow[A, Complex], measurable Fact) {
		vanishes := a.Have(
			"f vanishes off Ω",
			"∀x:A. x ∉ Ω ⇒ f(x) = &0",
			BySets(measurable, MeasurableFunctionsDef.At(Ω, S)))
		a.Show(
			"normalization keeps f on Ω and is zero off Ω, where f is zero",
			By(vanishes, functions.NormalizeOnIn, functions.NormalizeOnOut))
	}),
})}

// AEClassCoset — the class of a measurable function is its own coset of the
// null functions. The class is defined as the coset of the function extended
// by zero off Ω, and that extension is the function itself.
var AEClassCoset = aEClassCosetThm{family.Add(registry.ProofEntry{
	Name: "AEClassCoset",
	Key:  "prop_bee5f8206e4f9ac3",
	Build: family.Theorem(Statement{
		Binders:    "∀Ω:set(A). ∀S:set(set(A)). ∀μ:(set(A) → extended_nonneg_real). ∀f:(A → complex).",
		Hypotheses: []string{"f ∈ measurable_functions(Ω, S)"},
		Conclusion: "ae_class(Ω, S, μ, f) = " +
			"left_coset(measurable_function_module(Ω, S).add, f, null_functions(Ω, S, μ))",
	}, func(
		a *Argument,
		Ω *Expr[Set[A]],
		S *Expr[Set[Set[A]]],
		μ *Arrow[Set[A], ExtendedNonnegReal],
		f *Arrow[A, Complex],
		measurable Fact,
	) {
		a.Show(
			"the class is the coset of f extended by zero, which is f",
			By(Normalized, measurable, MeasurableNormalizeOn.At(Ω, S, f), AEClassDef.At(Ω, S, μ, f)))
	}),
})}

// ClassEqIffAE — a measurable function defines a quotient class, and two
// such functions define the same class exactly when they agree almost everywhere.
// The normalized representatives differ by a null function precisely in that case.
var ClassEqIffAE = classEqIffAEThm{family.Add(registry.ProofEntry{
	Name: "ClassEqIffAE",
	Key:  "prop_d83cbb4771f7e291",
	Build: family.Theorem(Statement{
		Binders: "∀Ω:set(A). ∀S:set(set(A)). ∀μ:(set(A) → extended_nonneg_real). ∀f g:(A → complex).",
		Hypotheses: []string{
			"measure_on(Ω, S, μ)",
			"complex_measurable(Ω, S, f)",
			"complex_measurable(Ω, S, g)",
		},
		Conclusion: "ae_class(Ω, S, μ, f) ∈ ae_module(Ω, S, μ).carrier ∧ " +
			"(ae_class(Ω, S, μ, f) = ae_class(Ω, S, μ, g) ⇔ measure_ae_eq(Ω, S, μ, f, g))",
	}, func(
		a *Argument,
		Ω *Expr[Set[A]],
		S *Expr[Set[Set[A]]],
		μ *Arrow[Set[A], ExtendedNonnegReal],
		f, g *Arrow[A, Complex],
		measure, fMeasurable, gMeasurable Fact,
	) {
		_, moduleDef := a.LetAs[module_record.ModuleOps[Complex, Fun[A, Complex]]](
			"M", "measurable_function_module(Ω, S)")
		N, nullDef := a.LetAs[Set[Fun[A, Complex]]]("N", "null_functions(Ω, S, μ)")
		carrier := a.Have(
			"the carrier of the measurable function module is the measurable functions",
			"M.carrier = measurable_functions(Ω, S)",
			moduleDef.Rw(),
			Simp(Fwd(MeasurableFunctionModuleRecord), Fwd(module_record.ModCarrierDef)),
			Basic())
		ambient := a.Have(
			"the measurable function module is defined over the measure's sigma algebra",
			"module_on(complex_ring, M)",
			By(
				Normalized,
				moduleDef,
				measure_space.MeasureSigmaAlgebra.Read(measure),
				MeasurableFunctionModule.At(Ω, S)))
		nullSubmodule := a.Have(
			"the null functions are a submodule of the measurable functions",
			"submodule(complex_ring, M, N)",
			By(Normalized, nullDef, moduleDef, measure, NullFunctionSubmodule.At(Ω, S, μ)))
		additive := module.AddGroupOn.Read(ambient)
		u, uDef := a.LetAs[Fun[A, Complex]]("u", "normalize_on(Ω, &0, f)")
		v, vDef := a.LetAs[Fun[A, Complex]]("v", "normalize_on(Ω, &0, g)")
		uIn := a.Have(
			"u, f extended by zero off Ω, is in the measurable module",
			"u ∈ M.carrier",
			By(Normalized, uDef, carrier, fMeasurable, NormalizeOnMeasurable.At(Ω, S, f)))
		vIn := a.Have(
			"v, g extended by zero off Ω, is in the measurable module",
			"v ∈ M.carrier",
			By(Normalized, vDef, carrier, gMeasurable, NormalizeOnMeasurable.At(Ω, S, g)))
		uMember, vMember := a.MemberOf[on.Any](u, uIn), a.MemberOf[on.Any](v, vIn)
		a.Show(
			"the class belongs to the quotient and equality is agreement almost everywhere",
			SplitConj(
				Case(
					"the class lies in the quotient carrier",
					Derive(func(b *Argument) {
						coset := b.Have(
							"u gives a left coset of the null submodule",
							"left_coset(M.add, u, N) ∈ left_cosets(M.add, M.carrier, N)",
							By(
								submodule.SubmoduleSubset.Read(nullSubmodule),
								quotient_group.LeftCosetInLeftCosets.Read(additive).At(N, uMember)))
						b.Show(
							"the quotient carrier consists of those cosets",
							Simp(
								Fwd(AEClassDef),
								Fwd(AEModuleDef),
								Fwd(submodule.QuotientModuleDef),
								Fwd(module_record.ModCarrierDef)),
							By(Normalized, coset, uDef, nullDef, moduleDef))
					})),
				Case(
					"two classes coincide exactly when the functions agree almost everywhere",
					Derive(func(b *Argument) {
						cosetEq := b.Have(
							"the cosets coincide exactly when their representatives differ by a null function",
							"left_coset(M.add, u, N) = left_coset(M.add, v, N) ⇔ M.add(u, M.neg(v)) ∈ N",
							By(nullSubmodule, submodule.SubmoduleCosetEq.Read(ambient).At(N, uMember, vMember)))
						_, dDef := b.LetAs[Fun[A, Complex]]("d", "M.add(u, M.neg(v))")
						dIn := b.Have(
							"the difference is in the measurable module",
							"d ∈ M.carrier",
							By(
								Normalized,
								dDef,
								group.MulIn.Read(additive).At(uMember, group.InvIn.Read(additive).At(vMember))))
						pointwise := b.Have(
							"on Ω the difference vanishes exactly at points of agreement",
							"∀x:A. x ∈ Ω ⇒ (d(x) = &0 ⇔ f(x) = g(x))",
							Derive(func(c *Argument) {
								x := c.FixAs[A]("x")
								c.Assume()
								value := c.Have(
									"on Ω, u and v take the values of f and g, so d(x) is f(x) + -g(x)",
									"d(x) = f(x) + -g(x)",
									dDef.Rw(),
									moduleDef.Rw(),
									uDef.Rw(),
									vDef.Rw(),
									Simp(
										Fwd(MeasurableFunctionModuleRecord),
										Fwd(module_record.ModAddDef),
										Fwd(module_record.ModNegDef),
										Fwd(functions.NormalizeOnIn)),
									Basic())
								fx, gx := f.Apply(x), g.Apply(x)
								c.Show(
									"a sum with the additive inverse is zero exactly at equality",
									By(
										Normalized,
										value,
										abelian_group.Comm.Read(complex_field.AddGroup).At(fx, c.TermAs[Complex]("-g(x)")),
										group.InvMulEqOne.Read(abelian_group.Group.Read(complex_field.AddGroup)).At(gx, fx)))
							}))
						null := b.Have(
							"the measurable difference is null exactly when it vanishes almost everywhere",
							"d ∈ N ⇔ measure_ae(Ω, S, μ, λx:A. d(x) = &0)",
							nullDef.Rw(),
							Simp(Fwd(NullFunctionsDef)),
							BySets(dIn, carrier))
						zeroDifference := b.TermAs[Set[A]]("λx:A. d(x) = &0")
						agreement := b.TermAs[Set[A]]("λx:A. f(x) = g(x)")
						ae := b.Have(
							"pointwise equivalence on Ω gives almost-everywhere equivalence",
							"measure_ae(Ω, S, μ, λx:A. d(x) = &0) ⇔ measure_ae_eq(Ω, S, μ, f, g)",
							Simp(Fwd(measure_space.AEEqualDef)),
							Derive(func(c *Argument) {
								c.Iff()
								c.Forward(
									"vanishing almost everywhere gives agreement almost everywhere",
									func(q *Argument, vanishing Fact) {
										q.Show(
											"apply the pointwise equivalence on the carrier",
											By(pointwise, vanishing, measure_space.AEMono.At(Ω, S, μ, zeroDifference, agreement)))
									})
								c.Backward(
									"agreement almost everywhere makes the difference vanish almost everywhere",
									func(q *Argument, equal Fact) {
										q.Show(
											"apply the pointwise equivalence in reverse",
											By(pointwise, equal, measure_space.AEMono.At(Ω, S, μ, agreement, zeroDifference)))
									})
							}))
						b.Show(
							"compare the two cosets through their difference",
							Simp(Fwd(AEClassDef)),
							By(Normalized, cosetEq, uDef, vDef, nullDef, moduleDef, null, ae))
					}))))
	}),
})}

// AEClassRepresentative — every almost-everywhere class has a measurable
// representative vanishing off the carrier. The underlying coset representative
// already vanishes there, so normalizing it leaves the class fixed.
var AEClassRepresentative = aEClassRepresentativeThm{family.Add(registry.ProofEntry{
	Name: "AEClassRepresentative",
	Key:  "prop_d38d908472492de5",
	Build: family.Theorem(Statement{
		Binders:    "∀Ω:set(A). ∀S:set(set(A)). ∀μ:(set(A) → extended_nonneg_real). ∀Q:set(A → complex).",
		Hypotheses: []string{"sigma_algebra_on(Ω, S)", "Q ∈ ae_module(Ω, S, μ).carrier"},
		Conclusion: "∃f:(A → complex). f ∈ measurable_functions(Ω, S) ∧ Q = ae_class(Ω, S, μ, f)",
	},
		func(
			a *Argument,
			Ω *Expr[Set[A]],
			S *Expr[Set[Set[A]]],
			μ *Arrow[Set[A], ExtendedNonnegReal],
			Q *Expr[Set[Fun[A, Complex]]],
			sigma, inQuotient Fact,
		) {
			f, representative := a.ObtainAs[Fun[A, Complex]](
				"Q is the coset of a measurable function",
				"∃f:(A → complex). "+
					"    f ∈ measurable_functions(Ω, S) ∧ "+
					"    Q = left_coset(measurable_function_module(Ω, S).add, f, null_functions(Ω, S, μ))",
				Derive(func(b *Argument) {
					coset := b.Have(
						"the quotient carrier consists of left cosets",
						"Q ∈ "+
							"left_cosets(measurable_function_module(Ω, S).add, "+
							"    measurable_function_module(Ω, S).carrier, "+
							"    null_functions(Ω, S, μ))",
						By(inQuotient, AEModuleDef, submodule.QuotientModuleDef, module_record.ModCarrierDef))
					ambient := b.Have(
						"the sigma algebra gives the measurable function module",
						"module_on(complex_ring, measurable_function_module(Ω, S))",
						By(sigma, MeasurableFunctionModule.At(Ω, S)))
					contained := b.Have(
						"null functions lie in the measurable function module",
						"null_functions(Ω, S, μ) ⊆ measurable_function_module(Ω, S).carrier",
						BySets(NullFunctionsDef.At(Ω, S, μ)))
					null := b.TermAs[Set[Fun[A, Complex]]]("null_functions(Ω, S, μ)")
					b.Show(
						"read the coset at a representative from the measurable carrier",
						By(
							coset,
							contained,
							At(quotient_group.InLeftCosets.Read(module.AddGroupOn.Read(ambient)), null, Q),
							MeasurableFunctionModuleDef.At(Ω, S),
							module_record.RestrictModuleDef,
							module_record.ModCarrierDef))
				}))
			parts := a.Conjuncts(
				representative,
				"measurable representative",
				"coset equality")
			measurable, cosetEq := parts[0], parts[1]
			a.Take(f)
			a.Show(
				"the coset is the almost-everywhere class of this representative",
				By(Normalized, measurable, cosetEq, AEClassCoset.At(Ω, S, μ, f)))
		}),
})}

// AEClassOwn — a measurable function belongs to its own class. The class is
// the coset of the function by the null functions, these form a subgroup of
// the additive group of the measurable functions, and a point of a group lies
// in its own coset.
var AEClassOwn = aEClassOwnThm{family.Add(registry.ProofEntry{
	Name: "AEClassOwn",
	Key:  "prop_77705aa0745059f6",
	Build: family.Theorem(Statement{
		Binders:    "∀Ω:set(A). ∀S:set(set(A)). ∀μ:(set(A) → extended_nonneg_real). ∀f:(A → complex).",
		Hypotheses: []string{"measure_on(Ω, S, μ)", "f ∈ measurable_functions(Ω, S)"},
		Conclusion: "f ∈ ae_class(Ω, S, μ, f)",
	}, func(
		a *Argument,
		Ω *Expr[Set[A]],
		S *Expr[Set[Set[A]]],
		μ *Arrow[Set[A], ExtendedNonnegReal],
		f *Arrow[A, Complex],
		measure, measurable Fact,
	) {
		nulls := a.TermAs[Set[Fun[A, Complex]]]("null_functions(Ω, S, μ)")
		structure := a.Conjuncts(
			GroupPremises(measure, NullFunctionsSubgroup.At(Ω, S, μ)),
			"the measurable functions form an additive group",
			"the null functions form a subgroup of it")
		a.Show(
			"f lies in its own coset of the null functions, which is its class",
			By(
				measurable,
				structure[1],
				group.InOwnLeftCosetOn.Read(structure[0]).AsFact().At(f, nulls),
				AEClassCoset.At(Ω, S, μ, f)))
	}),
})}

// AEClassMember — every member of the class of a measurable function is
// measurable and agrees with it almost everywhere. A member u of the coset of
// f lies in the additive group of the measurable functions, its own coset is
// the coset of f, and two measurable functions with one class agree almost
// everywhere.
var AEClassMember = aEClassMemberThm{family.Add(registry.ProofEntry{
	Name: "AEClassMember",
	Key:  "prop_bf8e41f5916b1a08",
	Build: family.Theorem(Statement{
		Binders: "∀Ω:set(A). ∀S:set(set(A)). ∀μ:(set(A) → extended_nonneg_real). ∀f u:(A → complex).",
		Hypotheses: []string{
			"measure_on(Ω, S, μ)",
			"f ∈ measurable_functions(Ω, S)",
			"u ∈ ae_class(Ω, S, μ, f)",
		},
		Conclusion: "complex_measurable(Ω, S, u) ∧ measure_ae_eq(Ω, S, μ, u, f)",
	}, func(
		a *Argument,
		Ω *Expr[Set[A]],
		S *Expr[Set[Set[A]]],
		μ *Arrow[Set[A], ExtendedNonnegReal],
		f, u *Arrow[A, Complex],
		measure, measurable, member Fact,
	) {
		nulls := a.TermAs[Set[Fun[A, Complex]]]("null_functions(Ω, S, μ)")
		structure := a.Conjuncts(
			GroupPremises(measure, NullFunctionsSubgroup.At(Ω, S, μ)),
			"the measurable functions form an additive group",
			"the null functions form a subgroup of it")
		additive, subgroup := structure[0], structure[1]
		nullMeasurable := a.Have(
			"null functions are measurable",
			"null_functions(Ω, S, μ) ⊆ measurable_functions(Ω, S)",
			BySets(NullFunctionsDef.At(Ω, S, μ)))
		coset := a.Have(
			"u lies in the coset of f by the null functions",
			"u ∈ left_coset(measurable_function_module(Ω, S).add, f, null_functions(Ω, S, μ))",
			By(measurable, member, AEClassCoset.At(Ω, S, μ, f)))
		uMeasurable := a.Have(
			"the coset of f stays among the measurable functions",
			"u ∈ measurable_functions(Ω, S)",
			By(measurable, nullMeasurable, coset, group.CosetClosedOn.Read(additive).AsFact().At(nulls, f, u)))
		sameClass := a.Have(
			"u lies in the coset of f, so its coset is the coset of f",
			"ae_class(Ω, S, μ, u) = ae_class(Ω, S, μ, f)",
			By(
				measurable,
				uMeasurable,
				nullMeasurable,
				subgroup,
				coset,
				group.InLeftCosetOn.Read(additive).AsFact().At(f, u, nulls),
				group.LeftCosetEqOn.Read(additive).AsFact().At(f, u, nulls),
				AEClassCoset.At(Ω, S, μ, f),
				AEClassCoset.At(Ω, S, μ, u)))
		measurableBoth := a.Have(
			"both functions are measurable",
			"complex_measurable(Ω, S, u) ∧ complex_measurable(Ω, S, f)",
			BySets(measurable, uMeasurable, MeasurableFunctionsDef.At(Ω, S)))
		a.Show(
			"measurable functions with one class agree almost everywhere",
			By(measure, measurableBoth, sameClass, ClassEqIffAE.At(Ω, S, μ, u, f)))
	}),
})}

// MeasurableFunctionsSub — the difference of two measurable functions
// vanishing off Ω is one too: it is measurable, a difference of measurable
// functions, and off Ω it is 0 − 0.
var MeasurableFunctionsSub = measurableFunctionsSubThm{family.Add(registry.ProofEntry{
	Name: "MeasurableFunctionsSub",
	Key:  "prop_7227510b977145",
	Build: family.Theorem(Statement{
		Binders: "∀Ω:set(A). ∀S:set(set(A)). ∀f g:(A → complex).",
		Hypotheses: []string{
			"sigma_algebra_on(Ω, S)",
			"f ∈ measurable_functions(Ω, S)",
			"g ∈ measurable_functions(Ω, S)",
		},
		Conclusion: "(λx:A. f(x) - g(x)) ∈ measurable_functions(Ω, S)",
	}, func(
		a *Argument,
		Ω *Expr[Set[A]],
		S *Expr[Set[Set[A]]],
		f, g *Arrow[A, Complex],
		sigma, fIn, gIn Fact,
	) {
		fParts := a.Conjuncts(
			a.Unfolded(fIn, MeasurableFunctionsDef),
			"f is measurable",
			"f vanishes off Ω")
		gParts := a.Conjuncts(
			a.Unfolded(gIn, MeasurableFunctionsDef),
			"g is measurable",
			"g vanishes off Ω")
		vanishes := a.Have(
			"off Ω the difference is 0 − 0",
			"∀x:A. x ∉ Ω ⇒ f(x) - g(x) = &0",
			Derive(func(b *Argument) {
				x := b.FixAs[A]("x")
				outside := b.Assume()
				b.Show(
					"both values vanish there",
					ByArith(outside, fParts[1].At(x), gParts[1].At(x)))
			}))
		a.Show(
			"the difference is measurable and vanishes off Ω",
			BySets(
				vanishes,
				sigma,
				fParts[0],
				gParts[0],
				complex_measure_integral.ComplexMeasurableSub.At(Ω, S, f, g),
				MeasurableFunctionsDef.At(Ω, S)))
	}),
})}
