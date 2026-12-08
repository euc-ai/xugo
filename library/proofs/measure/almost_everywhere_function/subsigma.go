// subsigma.go — the classes of a sub-sigma algebra G among those of S:
// G-measurable and G-null functions are S-measurable and S-null, the
// inclusion of classes sends the G-class of a G-measurable function to its
// S-class, S-almost-everywhere equality of G-measurable functions is
// G-almost-everywhere equality, and that inclusion is an injective module
// homomorphism.

package almost_everywhere_function

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/quotient_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/function_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/submodule"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_abs"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_field"
	"github.com/euc-ai/xugo/library/proofs/measure/complex_measure_integral"
	"github.com/euc-ai/xugo/library/proofs/measure/measurable_function"
	"github.com/euc-ai/xugo/library/proofs/measure/measure_space"
	"github.com/euc-ai/xugo/library/proofs/real/extended_nonneg_real"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// MeasurableFunctionsSubSigma — a function measurable for a smaller sigma
// algebra is measurable for the larger one. Its real and imaginary parts stay
// measurable when the sigma algebra grows, and vanishing off Ω does not
// depend on the sigma algebra.
var MeasurableFunctionsSubSigma = measurableFunctionsSubSigmaThm{family.Add(registry.ProofEntry{
	Name: "MeasurableFunctionsSubSigma",
	Key:  "prop_2555a0ba6e5d0f73",
	Build: family.Theorem(Statement{
		Binders:    "∀Ω:set(A). ∀S G:set(set(A)). ∀f:(A → complex).",
		Hypotheses: []string{"G ⊆ S", "f ∈ measurable_functions(Ω, G)"},
		Conclusion: "f ∈ measurable_functions(Ω, S)",
	}, func(
		a *Argument,
		Ω *Expr[Set[A]],
		S, G *Expr[Set[Set[A]]],
		f *Arrow[A, Complex],
		smaller, measurable Fact,
	) {
		parts := a.Conjuncts(
			a.Unfolded(measurable, MeasurableFunctionsDef),
			"f is G-measurable",
			"f vanishes off Ω")
		larger := a.Have(
			"its real and imaginary parts stay measurable for the larger sigma algebra",
			"complex_measurable(Ω, S, f)",
			By(
				smaller,
				parts[0],
				complex_measure_integral.ComplexMeasurableDef,
				measurable_function.RealMeasurableSourceMono))
		a.Show(
			"f is S-measurable and still vanishes off Ω",
			BySets(larger, parts[1], MeasurableFunctionsDef.At(Ω, S)))
	}),
})}

// NullFunctionsSubSigma — a null function for a smaller sigma algebra is a
// null function for the larger one. It is measurable for the larger sigma
// algebra, and the measurable null set covering where it is nonzero is
// measurable for the larger one as well.
var NullFunctionsSubSigma = nullFunctionsSubSigmaThm{family.Add(registry.ProofEntry{
	Name: "NullFunctionsSubSigma",
	Key:  "prop_4ad7f3e811043dec",
	Build: family.Theorem(Statement{
		Binders:    "∀Ω:set(A). ∀S G:set(set(A)). ∀μ:(set(A) → extended_nonneg_real).",
		Hypotheses: []string{"G ⊆ S"},
		Conclusion: "null_functions(Ω, G, μ) ⊆ null_functions(Ω, S, μ)",
	}, func(
		a *Argument,
		Ω *Expr[Set[A]],
		S, G *Expr[Set[Set[A]]],
		μ *Arrow[Set[A], ExtendedNonnegReal],
		smaller Fact,
	) {
		a.Show(
			"every G-null function is an S-null function",
			Simp(Fwd(set_basic.SubsetDef)),
			Derive(func(b *Argument) {
				u := b.FixAs[Fun[A, Complex]]("u")
				null := b.Assume()
				parts := b.Conjuncts(
					b.Unfolded(null, NullFunctionsDef),
					"u is G-measurable",
					"u vanishes G-almost everywhere")
				measurable := b.Have(
					"u is S-measurable",
					"u ∈ measurable_functions(Ω, S)",
					By(smaller, parts[0], MeasurableFunctionsSubSigma.At(Ω, S, G, u)))
				vanishes := b.TermAs[Set[A]]("λx:A. u(x) = &0")
				exceptional := b.TermAs[Set[A]]("{x:A | x ∈ Ω ∧ u(x) ≠ &0}")
				N, cover := b.ObtainAs[Set[A]](
					"the points where u is nonzero lie in a G-measurable null set N",
					"∃N:set(A). N ∈ G ∧ μ(N) = &0 ∧ {x:A | x ∈ Ω ∧ u(x) ≠ &0} ⊆ N",
					By(
						parts[1],
						measure_space.AlmostEverywhereDef.At(Ω, G, μ, vanishes),
						measure_space.NullSetDef.At(Ω, G, μ, exceptional)))
				offN := b.Have(
					"N lies in S, and u vanishes at every point of Ω off N",
					"N ∈ S ∧ (∀x:A. x ∈ Ω ∧ x ∉ N ⇒ u(x) = &0)",
					BySets(smaller, cover))
				outside := b.TermAs[Set[A]]("λx:A. x ∉ N")
				vanishesS := b.Have(
					"almost every point lies off the S-null set N, so u vanishes S-almost everywhere",
					"measure_ae(Ω, S, μ, λx:A. u(x) = &0)",
					By(
						offN,
						cover,
						measure_space.AEOffNullSet.At(Ω, S, μ, N),
						measure_space.AEMono.At(Ω, S, μ, outside, vanishes)))
				b.Show(
					"so u is an S-null function",
					BySets(measurable, vanishesS, NullFunctionsDef.At(Ω, S, μ)))
			}))
	}),
})}

// AEInclusionClass — the inclusion of classes sends the class of a function
// measurable for a sub-sigma algebra G to its class for S. Both modules add
// pointwise, so the G-class is a coset in the S-module, and adding the S-null
// functions to it absorbs the smaller set of G-null functions, which holds
// zero.
var AEInclusionClass = aEInclusionClassThm{family.Add(registry.ProofEntry{
	Name: "AEInclusionClass",
	Key:  "prop_eced60b96daf3759",
	Build: family.Theorem(Statement{
		Binders: "∀Ω:set(A). ∀S G:set(set(A)). ∀μ:(set(A) → extended_nonneg_real). ∀f:(A → complex).",
		Hypotheses: []string{
			"measure_on(Ω, S, μ)",
			"sigma_algebra_on(Ω, G)",
			"G ⊆ S",
			"f ∈ measurable_functions(Ω, G)",
		},
		Conclusion: "ae_inclusion(Ω, S, μ, ae_class(Ω, G, μ, f)) = ae_class(Ω, S, μ, f)",
	}, func(
		a *Argument,
		Ω *Expr[Set[A]],
		S, G *Expr[Set[Set[A]]],
		μ *Arrow[Set[A], ExtendedNonnegReal],
		f *Arrow[A, Complex],
		measure, sigmaG, smaller, measurable Fact,
	) {
		ring := a.TermAs[module_record.RingOps[Complex]]("complex_ring")
		MG := a.TermAs[module_record.ModuleOps[Complex, Fun[A, Complex]]](
			"measurable_function_module(Ω, G)")
		nullsS := a.TermAs[Set[Fun[A, Complex]]]("null_functions(Ω, S, μ)")
		nullsG := a.TermAs[Set[Fun[A, Complex]]]("null_functions(Ω, G, μ)")
		classG := a.TermAs[Set[Fun[A, Complex]]]("ae_class(Ω, G, μ, f)")
		structure := a.Conjuncts(
			GroupPremises(measure, NullFunctionsSubgroup.At(Ω, S, μ)),
			"the S-measurable functions form an additive group",
			"the S-null functions form a subgroup of it")
		additive, subgroup := structure[0], structure[1]
		zero := a.Have(
			"μ is a measure on G too, so the zero function is a G-null function",
			"measurable_function_module(Ω, G).zero ∈ null_functions(Ω, G, μ)",
			By(
				measure,
				sigmaG,
				smaller,
				measure_space.SubSigmaMeasure.At(Ω, S, μ, G),
				NullFunctionSubmodule.At(Ω, G, μ),
				submodule.SubmoduleZero.At(ring, MG, nullsG)))
		measurableS := a.Have(
			"f is S-measurable",
			"f ∈ measurable_functions(Ω, S)",
			By(smaller, measurable, MeasurableFunctionsSubSigma.At(Ω, S, G, f)))
		a.Show(
			"the inclusion adds the S-null functions to the G-coset of f, which they absorb",
			CalcEq(
				Leg(
					a.TermAs[Set[Fun[A, Complex]]]("set_mul(measurable_function_module(Ω, S).add, "+
						"    left_coset(measurable_function_module(Ω, S).add, f, null_functions(Ω, G, μ)), "+
						"    null_functions(Ω, S, μ))"),
					"the G-class of f is its coset of the G-null functions, under the same pointwise addition",
					By(measurable, AEInclusionDef.At(Ω, S, μ, classG), AEClassCoset.At(Ω, G, μ, f))),
				Leg(
					a.TermAs[Set[Fun[A, Complex]]](
						"left_coset(measurable_function_module(Ω, S).add, f, null_functions(Ω, S, μ))"),
					"the S-null subgroup absorbs the G-null functions, which lie in it and hold zero",
					By(
						measurableS,
						subgroup,
						zero,
						smaller,
						NullFunctionsSubSigma.At(Ω, S, G, μ),
						quotient_group.LeftCosetSetMulAbsorb.Read(additive).AsFact().At(f, nullsG, nullsS))),
				FinalLeg(
					"which is the S-class of f",
					By(measurableS, AEClassCoset.At(Ω, S, μ, f)))))
	}),
})}

// AEEqualSubSigma — two functions measurable for a sub-sigma algebra G that
// agree almost everywhere for S agree almost everywhere for G. Their
// disagreement set is the upper ray at zero of the G-measurable modulus
// |f − g|, so it belongs to G; it lies in an S-null set, so by monotonicity its
// own measure is zero, and it is its own G-null cover.
var AEEqualSubSigma = aEEqualSubSigmaThm{family.Add(registry.ProofEntry{
	Name: "AEEqualSubSigma",
	Key:  "prop_897a126be0de55e9",
	Build: family.Theorem(Statement{
		Binders: "∀Ω:set(A). ∀S G:set(set(A)). ∀μ:(set(A) → extended_nonneg_real). ∀f g:(A → complex).",
		Hypotheses: []string{
			"measure_on(Ω, S, μ)",
			"sigma_algebra_on(Ω, G)",
			"G ⊆ S",
			"complex_measurable(Ω, G, f)",
			"complex_measurable(Ω, G, g)",
			"measure_ae_eq(Ω, S, μ, f, g)",
		},
		Conclusion: "measure_ae_eq(Ω, G, μ, f, g)",
		Abbrev:     Abbrev{{Name: "Disagreement", Text: "{x:A | x ∈ Ω ∧ f(x) ≠ g(x)}"}},
	}, func(
		a *Argument,
		Ω *Expr[Set[A]],
		S, G *Expr[Set[Set[A]]],
		μ *Arrow[Set[A], ExtendedNonnegReal],
		f, g *Arrow[A, Complex],
		measure, sigma, inclusion, fMeasurable, gMeasurable, ambientEqual Fact,
	) {
		distance := a.TermAs[Fun[A, Real]]("λx:A. |f(x) - g(x)|")
		modulus := a.Have(
			"the modulus of the difference is G-measurable",
			"real_measurable(Ω, G, λx:A. |f(x) - g(x)|)",
			By(
				sigma,
				fMeasurable,
				gMeasurable,
				complex_measure_integral.ComplexMeasurableSub.At(Ω, G, f, g),
				complex_measure_integral.ComplexMeasurableAbs.At(
					Ω, G, a.TermAs[Fun[A, Complex]]("λx:A. f(x) - g(x)"))))
		rays := a.Have(
			"upper rays of the modulus belong to G",
			"∀c:real. {x:A | x ∈ Ω ∧ c < |f(x) - g(x)|} ∈ G",
			By(sigma, modulus, measurable_function.RealMeasurableIffRay.At(Ω, G, distance)))
		positive := a.Have(
			"the modulus is positive precisely at disagreement",
			"∀z:A. &0 < |f(z) - g(z)| ⇔ f(z) ≠ g(z)",
			Derive(func(b *Argument) {
				z := b.FixAs[A]("z")
				fz, gz := f.Apply(z), g.Apply(z)
				negated := b.TermAs[Complex]("-g(z)")
				b.Show(
					"the absolute value detects a nonzero difference",
					By(
						complex_abs.AbsPosIffNonzero.At(b.TermAs[Complex]("f(z) - g(z)")),
						complex_field.ComplexSubDef.At(fz, gz),
						abelian_group.Comm.Read(complex_field.AddGroup).At(fz, negated),
						group.InvMulEqOne.Read(abelian_group.Group.Read(complex_field.AddGroup)).At(gz, fz)))
			}))
		zeroRay := a.Have(
			"the disagreement set is the upper ray at zero",
			"«Disagreement» = {x:A | x ∈ Ω ∧ &0 < |f(x) - g(x)|}",
			BySets(positive))
		inG := a.Have(
			"the disagreement set belongs to G",
			"«Disagreement» ∈ G",
			By(rays.At(a.TermAs[Real]("&0")), zeroRay))
		exception := a.Simplified(
			ambientEqual,
			Fwd(measure_space.AEEqualDef),
			Fwd(measure_space.AlmostEverywhereDef),
			Fwd(measure_space.NullSetDef))
		N, cover := a.ObtainAs[Set[A]](
			"choose an S-measurable null cover of the disagreement set",
			"∃N:set(A). N ∈ S ∧ μ(N) = &0 ∧ «Disagreement» ⊆ N",
			By(exception))
		D := a.TermAs[Set[A]]("«Disagreement»")
		bound := a.Have(
			"measure monotonicity bounds disagreement by its cover",
			"μ(«Disagreement») ≤ μ(N)",
			By(
				inG,
				inclusion,
				cover,
				measure,
				measure_space.MeasureMono.At(Ω, S, μ, D, N),
				set_basic.SubsetDef.At(G, S)))
		disagreementMeasure := a.TermAs[ExtendedNonnegReal]("μ(«Disagreement»)")
		zero := a.Have(
			"the disagreement set itself has measure zero",
			"μ(«Disagreement») = &0",
			By(
				bound,
				cover,
				extended_nonneg_real.ZeroLe.At(disagreementMeasure),
				extended_nonneg_real.LeAntisym.At(disagreementMeasure, a.TermAs[ExtendedNonnegReal]("&0"))))
		a.Show(
			"the disagreement set serves as its own G-null cover",
			Simp(
				Fwd(measure_space.AlmostEverywhereDef),
				Fwd(measure_space.NullSetDef),
				Fwd(measure_space.AEEqualDef)),
			SplitConj(
				Case(
					"disagreement is a subset of Ω",
					BySets()),
				Case(
					"its own measure is zero",
					Witness(D),
					BySets(zero, inG))))
	}),
})}

// SubSigmaClassEmbedding — enlarging the sigma algebra embeds the almost
// everywhere quotient. The disagreement set of two measurable functions
// belongs to the smaller sigma algebra, so a null cover forces it to be null there.
var SubSigmaClassEmbedding = subSigmaClassEmbeddingThm{family.Add(registry.ProofEntry{
	Name: "SubSigmaClassEmbedding",
	Reading: "Injectivity reads only G-measurability of the disagreement " +
		"set and monotonicity of μ on S; no completeness is needed.",
	Key: "prop_81f453a9b93eaa4",
	Build: family.Theorem(Statement{
		Binders:    "∀Ω:set(A). ∀S:set(set(A)). ∀μ:(set(A) → extended_nonneg_real). ∀G:set(set(A)).",
		Hypotheses: []string{"measure_on(Ω, S, μ)", "sigma_algebra_on(Ω, G)", "G ⊆ S"},
		Conclusion: "module_homomorphism(complex_ring, " +
			"    ae_module(Ω, G, μ), " +
			"    ae_module(Ω, S, μ), " +
			"    ae_inclusion(Ω, S, μ)) ∧ " +
			"injective_on(ae_module(Ω, G, μ).carrier, ae_inclusion(Ω, S, μ))",
		Abbrev: Abbrev{
			{Name: "Ambient", Text: "function_module(regular_module(complex_ring), Ω)"},
		},
	}, func(
		a *Argument,
		Ω *Expr[Set[A]],
		S *Expr[Set[Set[A]]],
		μ *Arrow[Set[A], ExtendedNonnegReal],
		G *Expr[Set[Set[A]]],
		measure, sigma, inclusion Fact,
	) {
		R := a.TermAs[module_record.RingOps[Complex]]("complex_ring")
		V := a.TermAs[module_record.ModuleOps[Complex, Fun[A, Complex]]]("«Ambient»")
		X := a.TermAs[Set[Fun[A, Complex]]]("measurable_functions(Ω, G)")
		Y := a.TermAs[Set[Fun[A, Complex]]]("measurable_functions(Ω, S)")
		K := a.TermAs[Set[Fun[A, Complex]]]("null_functions(Ω, G, μ)")
		L := a.TermAs[Set[Fun[A, Complex]]]("null_functions(Ω, S, μ)")
		restricted := a.Have(
			"the measure restricts to G",
			"measure_on(Ω, G, μ)",
			By(sigma, inclusion, measure, measure_space.SubSigmaMeasure.At(Ω, S, μ, G)))
		measurableInclusion := a.Have(
			"G-measurable functions are S-measurable",
			"measurable_functions(Ω, G) ⊆ measurable_functions(Ω, S)",
			BySets(inclusion, MeasurableFunctionsSubSigma))
		measurableG := a.Have(
			"the G-measurable space is an ambient submodule",
			"submodule(complex_ring, «Ambient», measurable_functions(Ω, G))",
			By(sigma, MeasurableFunctionModule.At(Ω, G)))
		nullG := a.Have(
			"the G-null space is an ambient submodule",
			"submodule(complex_ring, «Ambient», null_functions(Ω, G, μ))",
			By(
				measurableG,
				restricted,
				NullFunctionSubmodule.At(Ω, G, μ),
				MeasurableFunctionModuleDef.At(Ω, G),
				submodule.SubmoduleTrans.At(R, V, X, K)))
		measurableS := a.Have(
			"the S-measurable space is an ambient submodule",
			"submodule(complex_ring, «Ambient», measurable_functions(Ω, S))",
			By(measure_space.MeasureSigmaAlgebra.Read(measure), MeasurableFunctionModule.At(Ω, S)))
		nullS := a.Have(
			"the S-null space is an ambient submodule",
			"submodule(complex_ring, «Ambient», null_functions(Ω, S, μ))",
			By(
				measurableS,
				measure,
				NullFunctionSubmodule.At(Ω, S, μ),
				MeasurableFunctionModuleDef.At(Ω, S),
				submodule.SubmoduleTrans.At(R, V, Y, L)))
		nullWithinG := a.Have(
			"the G-null space lies in the G-measurable space",
			"null_functions(Ω, G, μ) ⊆ measurable_functions(Ω, G)",
			BySets(NullFunctionsDef.At(Ω, G, μ)))
		nullWithinS := a.Have(
			"the S-null space lies in the S-measurable space",
			"null_functions(Ω, S, μ) ⊆ measurable_functions(Ω, S)",
			BySets(NullFunctionsDef.At(Ω, S, μ)))
		a.Show(
			"the inclusion is an injective module homomorphism",
			SplitConj(
				Case(
					"the quotient map comes from inclusion of the two pairs of submodules",
					Unfold(AEInclusionDef),
					Unfold(AEModuleDef),
					Simp(Fwd(MeasurableFunctionModuleDef)),
					By(
						function_module.FunModuleOn.Read(module.RegularModuleOn.Read(complex_field.CommRingOn)),
						inclusion,
						measurableInclusion,
						nullWithinG,
						nullWithinS,
						measurableG,
						measurableS,
						nullG,
						nullS,
						NullFunctionsSubSigma.At(Ω, S, G, μ),
						module_homomorphism.QuotientInclusionHom.At(R, V, X, Y, K, L))),
				Case(
					"two classes with equal images agree",
					Unfold(functions.InjectiveOnDef),
					Derive(func(b *Argument) {
						x := b.FixAs[Set[Fun[A, Complex]]]("x")
						y := b.FixAs[Set[Fun[A, Complex]]]("y")
						sameImage := b.Assume()
						f, representsX := b.ObtainAs[Fun[A, Complex]](
							"choose a G-measurable representative of x",
							"∃f:(A → complex). f ∈ measurable_functions(Ω, G) ∧ x = ae_class(Ω, G, μ, f)",
							By(sigma, sameImage, AEClassRepresentative.At(Ω, G, μ, x)))
						g, representsY := b.ObtainAs[Fun[A, Complex]](
							"choose a G-measurable representative of y",
							"∃g:(A → complex). g ∈ measurable_functions(Ω, G) ∧ y = ae_class(Ω, G, μ, g)",
							By(sigma, sameImage, AEClassRepresentative.At(Ω, G, μ, y)))
						measurable := b.Have(
							"the representatives are measurable for both sigma algebras",
							"complex_measurable(Ω, G, f) ∧ "+
								"complex_measurable(Ω, G, g) ∧ "+
								"complex_measurable(Ω, S, f) ∧ "+
								"complex_measurable(Ω, S, g)",
							BySets(
								measurableInclusion,
								representsX,
								representsY,
								MeasurableFunctionsDef.At(Ω, G),
								MeasurableFunctionsDef.At(Ω, S)))
						ambientEqual := b.Have(
							"their S-classes are the common image",
							"ae_class(Ω, S, μ, f) = ae_class(Ω, S, μ, g)",
							By(
								measure,
								sigma,
								inclusion,
								representsX,
								representsY,
								sameImage,
								AEInclusionClass.At(Ω, S, G, μ, f),
								AEInclusionClass.At(Ω, S, G, μ, g)))
						equalAE := b.Have(
							"the representatives agree almost everywhere for G",
							"measure_ae_eq(Ω, G, μ, f, g)",
							By(
								ambientEqual,
								sigma,
								inclusion,
								measurable,
								measure,
								ClassEqIffAE.At(Ω, S, μ, f, g),
								AEEqualSubSigma.At(Ω, S, G, μ, f, g)))
						b.Show(
							"the original classes coincide",
							By(
								Normalized,
								equalAE,
								restricted,
								representsX,
								representsY,
								measurable,
								ClassEqIffAE.At(Ω, G, μ, f, g)))
					}))))
	}),
})}
