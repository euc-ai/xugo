// measurable_subspace.go — the classes of Lᵖ with a representative
// measurable for a sub-sigma algebra G: the image of Lᵖ(G) under the
// inclusion of classes is exactly the classes of G-measurable p-integrable
// functions, and these classes form a closed submodule of Lᵖ.

package lp_quotient

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/submodule"
	"github.com/euc-ai/xugo/library/proofs/analysis/hilbert_space"
	"github.com/euc-ai/xugo/library/proofs/analysis/lp_space"
	"github.com/euc-ai/xugo/library/proofs/measure/almost_everywhere_function"
	"github.com/euc-ai/xugo/library/proofs/measure/complex_measure_integral"
	"github.com/euc-ai/xugo/library/proofs/measure/measurable_function"
	"github.com/euc-ai/xugo/library/proofs/measure/measure_space"
	"github.com/euc-ai/xugo/library/proofs/measure/nonneg_integral"
	"github.com/euc-ai/xugo/library/proofs/real/real_sequences"
	"github.com/euc-ai/xugo/library/proofs/real/real_sgn_abs"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/topology/complete_metric"
	"github.com/euc-ai/xugo/library/registry"
)

// LpMeasurableRepresentative — a class lies in the measurable subspace
// exactly when it is the class of a p-integrable function measurable for G.
// For a G-measurable f the integrals of |f|ᵖ over G and over S agree, so f
// is p-integrable for G exactly when it is for S, and the inclusion of
// classes carries the G-class of f to its S-class. A class of the subspace
// is the image of a class of Lᵖ(G), the G-class of some f in Lᵖ(G); the
// G-class of a G-measurable representative lies in Lᵖ(G) and is carried to
// the class it represents.
var LpMeasurableRepresentative = lpMeasurableRepresentativeThm{family.Add(registry.ProofEntry{
	Name: "LpMeasurableRepresentative",
	Key:  "prop_102ad029ecbd4fb7",
	Reading: "The representative is asked to lie in lp_functions(Ω, S, μ, p) and " +
		"to be G-measurable, not to lie in lp_functions(Ω, G, μ, p): that set, whose " +
		"classes the subspace is the image of, reads the integral of |f|ᵖ over G.",
	Build: family.Sections(Statement{
		Binders: "∀Ω:set(A). " +
			"∀S:set(set(A)). " +
			"∀μ:(set(A) → extended_nonneg_real). " +
			"∀p:real. " +
			"∀G:set(set(A)). " +
			"∀Q:set(A → complex).",
		Hypotheses: []string{
			"measure_on(Ω, S, μ)",
			"&1 ≤ p",
			"sigma_algebra_on(Ω, G)",
			"G ⊆ S",
		},
		Conclusion: "Q ∈ lp_measurable_subspace(Ω, S, μ, G, p) ⇔ " +
			"∃f:(A → complex). " +
			"    f ∈ lp_functions(Ω, S, μ, p) ∧ complex_measurable(Ω, G, f) ∧ Q = ae_class(Ω, S, μ, f)",
	},
		func(ctx *Script, headline string) *GoalStackNode {
			sameIntegrability := ctx.Lemma(Statement{
				Binders: "∀Ω:set(A). " +
					"∀S G:set(set(A)). " +
					"∀μ:(set(A) → extended_nonneg_real). " +
					"∀p:real. " +
					"∀f:(A → complex).",
				Hypotheses: []string{
					"measure_on(Ω, S, μ)",
					"&0 < p",
					"sigma_algebra_on(Ω, G)",
					"G ⊆ S",
					"f ∈ measurable_functions(Ω, G)",
				},
				Conclusion: "f ∈ lp_functions(Ω, G, μ, p) ⇔ f ∈ lp_functions(Ω, S, μ, p)",
			},
				func(
					a *Argument,
					Ω *Expr[Set[A]],
					S, G *Expr[Set[Set[A]]],
					μ *Arrow[Set[A], ExtendedNonnegReal],
					p *Expr[Real],
					f *Arrow[A, Complex],
					measure, positive, sigmaG, smaller, measurable Fact,
				) {
					absF := a.TermAs[Fun[A, Real]]("λx:A. |f(x)|")
					power := a.TermAs[Fun[A, Real]]("λx:A. «absPow»(p, f, x)")
					embedded := a.TermAs[Fun[A, ExtendedNonnegReal]]("λx:A. extended_of_real(«absPow»(p, f, x))")
					measurableG := a.Have(
						"f is G-measurable",
						"complex_measurable(Ω, G, f)",
						BySets(measurable, almost_everywhere_function.MeasurableFunctionsDef.At(Ω, G)))
					measurablePower := a.Have(
						"so is |f|ᵖ",
						"extended_measurable(Ω, G, λx:A. extended_of_real(«absPow»(p, f, x)))",
						By(
							sigmaG,
							measurableG,
							positive,
							complex_measure_integral.ComplexMeasurableAbs.At(Ω, G, f),
							lp_space.RealMeasurableRpow.At(Ω, G, absF, p),
							measurable_function.ExtendedMeasurableOfReal.At(Ω, G, power)))
					sameIntegral := a.Have(
						"so its integrals over G and over S agree",
						"«absPowIntegral»(Ω, G, μ, p, f) = «absPowIntegral»(Ω, S, μ, p, f)",
						By(
							measure,
							sigmaG,
							smaller,
							measurablePower,
							nonneg_integral.SubSigmaIntegral.At(Ω, S, μ, G, embedded)))
					a.Show(
						"f is S-measurable too, and both memberships ask for the finiteness of that one integral",
						BySets(
							measurable,
							smaller,
							almost_everywhere_function.MeasurableFunctionsSubSigma.At(Ω, S, G, f),
							sameIntegral,
							lp_space.LpFunctionsDef.At(Ω, G, μ, p),
							lp_space.LpFunctionsDef.At(Ω, S, μ, p)))
				})
			return ctx.Theorem(headline,
				func(
					a *Argument,
					Ω *Expr[Set[A]],
					S *Expr[Set[Set[A]]],
					μ *Arrow[Set[A], ExtendedNonnegReal],
					p *Expr[Real],
					G *Expr[Set[Set[A]]],
					Q *Expr[Set[Fun[A, Complex]]],
					measure, exponent, sigma, included Fact,
				) {
					restricted := a.Have(
						"μ is a measure on G too",
						"measure_on(Ω, G, μ)",
						By(measure, sigma, included, measure_space.SubSigmaMeasure.At(Ω, S, μ, G)))
					positive := a.Have(
						"the exponent is positive",
						"&0 < p",
						ByArith(exponent))
					a.Iff()
					a.Forward(
						"a class of the subspace is the S-class of a representative of the class it comes from",
						func(b *Argument, inSubspace Fact) {
							inclusion := b.TermAs[Fun[Set[Fun[A, Complex]], Set[Fun[A, Complex]]]]("ae_inclusion(Ω, S, μ)")
							classesG := b.TermAs[Set[Set[Fun[A, Complex]]]]("lp_module(Ω, G, μ, p).carrier")
							R, source := b.ObtainAs[Set[Fun[A, Complex]]](
								"Q is the image of a class R of Lᵖ(G)",
								"∃R:set(A → complex). Q = ae_inclusion(Ω, S, μ, R) ∧ R ∈ lp_module(Ω, G, μ, p).carrier",
								By(
									inSubspace,
									lp_space.LpMeasurableSubspaceDef.At(Ω, S, μ, p, G),
									set_basic.InImage.At(inclusion, classesG, Q)))
							image := b.Conjuncts(
								source,
								"Q is the image of R",
								"R is a class of Lᵖ(G)")
							f, represented := b.ObtainAs[Fun[A, Complex]](
								"R is the G-class of some f in Lᵖ(G)",
								"∃f:(A → complex). f ∈ lp_functions(Ω, G, μ, p) ∧ R = ae_class(Ω, G, μ, f)",
								By(restricted, exponent, image[1], LpClassRepresentative.At(Ω, G, μ, p, R)))
							representative := b.Conjuncts(
								represented,
								"f lies in Lᵖ(G)",
								"R is the G-class of f")
							measurable := b.Have(
								"f is G-measurable and vanishes off Ω",
								"f ∈ measurable_functions(Ω, G) ∧ complex_measurable(Ω, G, f)",
								BySets(
									representative[0],
									lp_space.LpFunctionsDef.At(Ω, G, μ, p),
									almost_everywhere_function.MeasurableFunctionsDef.At(Ω, G)))
							ambientLp := b.Have(
								"so f lies in Lᵖ(S) as well",
								"f ∈ lp_functions(Ω, S, μ, p)",
								By(
									measure,
									positive,
									sigma,
									included,
									measurable,
									representative[0],
									At(sameIntegrability, Ω, S, G, μ, p, f)))
							classImage := b.Have(
								"the inclusion carries the G-class of f to its S-class",
								"ae_inclusion(Ω, S, μ, ae_class(Ω, G, μ, f)) = ae_class(Ω, S, μ, f)",
								By(
									measure,
									sigma,
									included,
									measurable,
									almost_everywhere_function.AEInclusionClass.At(Ω, S, G, μ, f)))
							b.Take(f)
							b.Show(
								"so f is a G-measurable representative of Q in Lᵖ(S)",
								By(Normalized, ambientLp, measurable, image[0], representative[1], classImage))
						})
					a.Backward(
						"the G-class of a G-measurable representative lies in Lᵖ(G) and is carried to Q",
						func(b *Argument, hasRepresentative Fact) {
							f, given := b.UnpackAs[Fun[A, Complex]](hasRepresentative)
							representative := b.Conjuncts(
								given,
								"f lies in Lᵖ(S)",
								"f is G-measurable",
								"Q is the S-class of f")
							measurable := b.Have(
								"f vanishes off Ω, lying in Lᵖ(S), so it is a G-measurable function of the module",
								"f ∈ measurable_functions(Ω, G)",
								BySets(
									representative[0],
									representative[1],
									lp_space.LpFunctionsDef.At(Ω, S, μ, p),
									almost_everywhere_function.MeasurableFunctionsDef.At(Ω, S),
									almost_everywhere_function.MeasurableFunctionsDef.At(Ω, G)))
							smallLp := b.Have(
								"so f lies in Lᵖ(G)",
								"f ∈ lp_functions(Ω, G, μ, p)",
								By(
									measure,
									positive,
									sigma,
									included,
									measurable,
									representative[0],
									At(sameIntegrability, Ω, S, G, μ, p, f)))
							classImage := b.Have(
								"the inclusion carries the G-class of f to its S-class",
								"ae_inclusion(Ω, S, μ, ae_class(Ω, G, μ, f)) = ae_class(Ω, S, μ, f)",
								By(
									measure,
									sigma,
									included,
									measurable,
									almost_everywhere_function.AEInclusionClass.At(Ω, S, G, μ, f)))
							b.Show(
								"the G-class of f is a class of Lᵖ(G), and the inclusion carries it to Q",
								Simp(Fwd(lp_space.LpMeasurableSubspaceDef), Fwd(set_basic.InImage)),
								Witness(b.TermAs[Set[Fun[A, Complex]]]("ae_class(Ω, G, μ, f)")),
								By(representative[2], classImage, restricted, exponent, smallLp, LpNormClass.At(Ω, G, μ, p, f)))
						})
				})
		}),
})}

// LpMeasurableClosed — the classes with a G-measurable representative form
// a closed submodule of Lᵖ. The quotient projection π is a homomorphism and
// carries the submodule of G-measurable p-integrable functions onto them,
// so they form a submodule. For closedness, let classes q(n) of the
// subspace converge to L and choose G-measurable representatives k(n): π
// keeps distances, so the k(n) are Cauchy for the p-seminorm, and the fast
// Cauchy limit at G gives a G-measurable g in Lᵖ to which they converge in
// the seminorm. The q(n) then converge to the class of g, and limits in Lᵖ
// being unique, L is that class.
var LpMeasurableClosed = lpMeasurableClosedThm{family.Add(registry.ProofEntry{
	Name: "LpMeasurableClosed",
	Key:  "prop_e53243ca49441211",
	Build: family.Sections(Statement{
		Binders: "∀Ω:set(A). " +
			"∀S:set(set(A)). " +
			"∀μ:(set(A) → extended_nonneg_real). " +
			"∀p:real. " +
			"∀G:set(set(A)).",
		Hypotheses: []string{
			"measure_on(Ω, S, μ)",
			"&1 ≤ p",
			"sigma_algebra_on(Ω, G)",
			"G ⊆ S",
		},
		Conclusion: "submodule(complex_ring, «W»(Ω, S, μ, p), lp_measurable_subspace(Ω, S, μ, G, p)) ∧ " +
			"closed_in(norm_topology(«W»(Ω, S, μ, p), lp_norm(Ω, S, μ, p)), " +
			"    lp_measurable_subspace(Ω, S, μ, G, p))",
		Abbrev: Abbrev{
			{Name: "V", Text: "λΩ:set(A). λS:set(set(A)). λμ:(set(A) → extended_nonneg_real). λp:real. " +
				"    lp_function_module(Ω, S, μ, p)"},
			{Name: "W", Text: "λΩ:set(A). λS:set(set(A)). λμ:(set(A) → extended_nonneg_real). λp:real. " +
				"    lp_module(Ω, S, μ, p)"},
			{Name: "dV", Text: "λΩ:set(A). λS:set(set(A)). λμ:(set(A) → extended_nonneg_real). λp:real. " +
				"    norm_distance(«V»(Ω, S, μ, p), lp_seminorm(Ω, S, μ, p))"},
			{Name: "dW", Text: "λΩ:set(A). λS:set(set(A)). λμ:(set(A) → extended_nonneg_real). λp:real. " +
				"    norm_distance(«W»(Ω, S, μ, p), lp_norm(Ω, S, μ, p))"},
			{Name: "π", Text: "λΩ:set(A). λS:set(set(A)). λμ:(set(A) → extended_nonneg_real). λp:real. " +
				"    coset_map(«V»(Ω, S, μ, p).add, null_functions(Ω, S, μ))"},
		},
	},
		func(ctx *Script, headline string) *GoalStackNode {
			projectionIsClass := ctx.Lemma(Statement{
				Binders: "∀Ω:set(A). " +
					"∀S:set(set(A)). " +
					"∀μ:(set(A) → extended_nonneg_real). " +
					"∀p:real. " +
					"∀f:(A → complex).",
				Hypotheses: []string{
					"f ∈ lp_functions(Ω, S, μ, p)",
				},
				Conclusion: "«π»(Ω, S, μ, p, f) = ae_class(Ω, S, μ, f)",
			},
				func(
					a *Argument,
					Ω *Expr[Set[A]],
					S *Expr[Set[Set[A]]],
					μ *Arrow[Set[A], ExtendedNonnegReal],
					p *Expr[Real],
					f *Arrow[A, Complex],
					integrable Fact,
				) {
					MS := a.TermAs[module_record.ModuleOps[Complex, Fun[A, Complex]]](
						"measurable_function_module(Ω, S)")
					lp := a.TermAs[Set[Fun[A, Complex]]]("lp_functions(Ω, S, μ, p)")
					add := a.TermAs[Op[Fun[A, Complex]]]("«V»(Ω, S, μ, p).add")
					nulls := a.TermAs[Set[Fun[A, Complex]]]("null_functions(Ω, S, μ)")
					measurable := a.Have(
						"f is measurable and vanishes off Ω",
						"f ∈ measurable_functions(Ω, S)",
						BySets(integrable, lp_space.LpFunctionsDef.At(Ω, S, μ, p)))
					a.Show(
						"«V» adds as the measurable functions do, so π(f) is the coset of f there, its class",
						By(
							measurable,
							lp_space.LpFunctionModuleDef.At(Ω, S, μ, p),
							module_record.RestrictModuleFields.At(MS, lp),
							group.CosetMapDef.At(add, nulls),
							almost_everywhere_function.AEClassCoset.At(Ω, S, μ, f)))
				})
			projectionHom := ctx.Lemma(Statement{
				Binders: "∀Ω:set(A). ∀S:set(set(A)). ∀μ:(set(A) → extended_nonneg_real). ∀p:real.",
				Hypotheses: []string{
					"measure_on(Ω, S, μ)",
					"&1 ≤ p",
				},
				Conclusion: "module_homomorphism(complex_ring, «V»(Ω, S, μ, p), «W»(Ω, S, μ, p), «π»(Ω, S, μ, p))",
			},
				func(
					a *Argument,
					Ω *Expr[Set[A]],
					S *Expr[Set[Set[A]]],
					μ *Arrow[Set[A], ExtendedNonnegReal],
					p *Expr[Real],
					measure, exponent Fact,
				) {
					ring := a.TermAs[module_record.RingOps[Complex]]("complex_ring")
					V := a.TermAs[module_record.ModuleOps[Complex, Fun[A, Complex]]]("«V»(Ω, S, μ, p)")
					seminorm := a.TermAs[Fun[Fun[A, Complex], Real]]("lp_seminorm(Ω, S, μ, p)")
					nulls := a.TermAs[Set[Fun[A, Complex]]]("null_functions(Ω, S, μ)")
					kernel := a.Have(
						"the p-seminorm on «V» has the null functions as its kernel",
						"complex_seminorm(«V»(Ω, S, μ, p), lp_seminorm(Ω, S, μ, p)) ∧ "+
							"seminorm_kernel(«V»(Ω, S, μ, p), lp_seminorm(Ω, S, μ, p)) = null_functions(Ω, S, μ)",
						By(measure, exponent, lp_space.LpSeminorm.At(Ω, S, μ, p)))
					nullSubmodule := a.Have(
						"so the null functions form a submodule of «V»",
						"submodule(complex_ring, «V»(Ω, S, μ, p), null_functions(Ω, S, μ))",
						By(kernel, hilbert_space.SeminormQuotientNormed.At(V, seminorm)))
					a.Show(
						"the coset map onto the quotient by them is a homomorphism, and that quotient is «W»",
						By(
							kernel,
							nullSubmodule,
							hilbert_space.SeminormDef.At(V, seminorm),
							module_homomorphism.ProjectionHom.At(ring, V, nulls),
							lp_space.LpModuleDef.At(Ω, S, μ, p)))
				})
			representativeSubmodule := ctx.Lemma(Statement{
				Binders: "∀Ω:set(A). ∀S G:set(set(A)). ∀μ:(set(A) → extended_nonneg_real). ∀p:real.",
				Hypotheses: []string{
					"measure_on(Ω, S, μ)",
					"&1 ≤ p",
					"sigma_algebra_on(Ω, G)",
				},
				Conclusion: "submodule(complex_ring, " +
					"    «V»(Ω, S, μ, p), " +
					"    lp_functions(Ω, S, μ, p) ∩ measurable_functions(Ω, G))",
			},
				func(
					a *Argument,
					Ω *Expr[Set[A]],
					S, G *Expr[Set[Set[A]]],
					μ *Arrow[Set[A], ExtendedNonnegReal],
					p *Expr[Real],
					measure, exponent, sigmaG Fact,
				) {
					ring := a.TermAs[module_record.RingOps[Complex]]("complex_ring")
					F := a.TermAs[module_record.ModuleOps[Complex, Fun[A, Complex]]](
						"function_module(regular_module(complex_ring), Ω)")
					measurableS := a.TermAs[Set[Fun[A, Complex]]]("measurable_functions(Ω, S)")
					measurableG := a.TermAs[Set[Fun[A, Complex]]]("measurable_functions(Ω, G)")
					lp := a.TermAs[Set[Fun[A, Complex]]]("lp_functions(Ω, S, μ, p)")
					both := a.TermAs[Set[Fun[A, Complex]]]("lp_functions(Ω, S, μ, p) ∩ measurable_functions(Ω, G)")
					inMeasurable := a.Have(
						"the p-integrable functions form a submodule of the measurable functions",
						"submodule(complex_ring, measurable_function_module(Ω, S), lp_functions(Ω, S, μ, p))",
						By(measure, exponent, lp_space.LpSeminorm.At(Ω, S, μ, p)))
					inFunctions := a.Have(
						"the measurable functions form one of the functions vanishing off Ω, so the p-integrable ones do",
						"submodule(complex_ring, "+
							"    function_module(regular_module(complex_ring), Ω), "+
							"    lp_functions(Ω, S, μ, p))",
						By(
							measure_space.MeasureSigmaAlgebra.Read(measure),
							almost_everywhere_function.MeasurableFunctionModule.At(Ω, S),
							inMeasurable,
							almost_everywhere_function.MeasurableFunctionModuleDef.At(Ω, S),
							submodule.SubmoduleTrans.At(ring, F, measurableS, lp)))
					intersection := a.Have(
						"so do the G-measurable functions, and the intersection of the two",
						"submodule(complex_ring, "+
							"    function_module(regular_module(complex_ring), Ω), "+
							"    lp_functions(Ω, S, μ, p) ∩ measurable_functions(Ω, G))",
						By(
							sigmaG,
							almost_everywhere_function.MeasurableFunctionModule.At(Ω, G),
							inFunctions,
							submodule.SubmoduleInter.At(ring, F, lp, measurableG)))
					restriction := a.Have(
						"«V» is the module of functions vanishing off Ω restricted to Lᵖ",
						"«V»(Ω, S, μ, p) = "+
							"restrict_module(function_module(regular_module(complex_ring), Ω), lp_functions(Ω, S, μ, p))",
						By(
							lp_space.LpFunctionModuleDef.At(Ω, S, μ, p),
							almost_everywhere_function.MeasurableFunctionModuleDef.At(Ω, S),
							module_record.RestrictModuleTwice.At(F, measurableS, lp)))
					a.Show(
						"a submodule inside Lᵖ is a submodule of the restriction to Lᵖ",
						BySets(restriction, intersection, submodule.SubmoduleRestrict.At(ring, F, lp, both)))
				})
			measurableImage := ctx.Lemma(Statement{
				Binders: "∀Ω:set(A). ∀S G:set(set(A)). ∀μ:(set(A) → extended_nonneg_real). ∀p:real.",
				Hypotheses: []string{
					"measure_on(Ω, S, μ)",
					"&1 ≤ p",
					"sigma_algebra_on(Ω, G)",
					"G ⊆ S",
				},
				Conclusion: "lp_measurable_subspace(Ω, S, μ, G, p) = " +
					"image(«π»(Ω, S, μ, p), lp_functions(Ω, S, μ, p) ∩ measurable_functions(Ω, G))",
			},
				func(
					a *Argument,
					Ω *Expr[Set[A]],
					S, G *Expr[Set[Set[A]]],
					μ *Arrow[Set[A], ExtendedNonnegReal],
					p *Expr[Real],
					measure, exponent, sigma, included Fact,
				) {
					π := a.TermAs[Fun[Fun[A, Complex], Set[Fun[A, Complex]]]]("«π»(Ω, S, μ, p)")
					both := a.TermAs[Set[Fun[A, Complex]]]("lp_functions(Ω, S, μ, p) ∩ measurable_functions(Ω, G)")
					a.Show(
						"both sides hold exactly the classes of the G-measurable functions of Lᵖ",
						Simp(Fwd(set_basic.Extension)),
						Derive(func(b *Argument) {
							Q := b.FixAs[Set[Fun[A, Complex]]]("Q")
							b.Iff()
							b.Forward(
								"a class of the subspace is the projection of a G-measurable representative",
								func(c *Argument, inSubspace Fact) {
									f, represented := c.ObtainAs[Fun[A, Complex]](
										"Q is the class of a G-measurable f in Lᵖ",
										"∃f:(A → complex). "+
											"    f ∈ lp_functions(Ω, S, μ, p) ∧ complex_measurable(Ω, G, f) ∧ Q = ae_class(Ω, S, μ, f)",
										By(measure, exponent, sigma, included, inSubspace, LpMeasurableRepresentative.At(Ω, S, μ, p, G, Q)))
									representative := c.Conjuncts(
										represented,
										"f lies in Lᵖ",
										"f is G-measurable",
										"Q is the class of f")
									inBoth := c.Have(
										"f vanishes off Ω, lying in Lᵖ, so it is a G-measurable function of the module",
										"f ∈ lp_functions(Ω, S, μ, p) ∩ measurable_functions(Ω, G)",
										BySets(
											representative[0],
											representative[1],
											lp_space.LpFunctionsDef.At(Ω, S, μ, p),
											almost_everywhere_function.MeasurableFunctionsDef.At(Ω, S),
											almost_everywhere_function.MeasurableFunctionsDef.At(Ω, G)))
									c.Show(
										"Q is the projection of f, its class",
										Simp(Fwd(set_basic.InImage)),
										Witness(f),
										By(inBoth, representative[0], representative[2], At(projectionIsClass, Ω, S, μ, p, f)))
								})
							b.Backward(
								"the projection of a G-measurable function of Lᵖ is its class, in the subspace",
								func(c *Argument, inImage Fact) {
									f, source := c.ObtainAs[Fun[A, Complex]](
										"Q is the projection of some f in the intersection",
										"∃f:(A → complex). "+
											"    Q = «π»(Ω, S, μ, p, f) ∧ f ∈ lp_functions(Ω, S, μ, p) ∩ measurable_functions(Ω, G)",
										By(inImage, set_basic.InImage.At(π, both, Q)))
									image := c.Conjuncts(
										source,
										"Q is the projection of f",
										"f lies in the intersection")
									parts := c.Have(
										"f lies in Lᵖ and is G-measurable",
										"f ∈ lp_functions(Ω, S, μ, p) ∧ complex_measurable(Ω, G, f)",
										BySets(image[1], almost_everywhere_function.MeasurableFunctionsDef.At(Ω, G)))
									represented := c.Have(
										"f is a G-measurable representative of Q in Lᵖ, its projection being its class",
										"∃v:(A → complex). "+
											"    v ∈ lp_functions(Ω, S, μ, p) ∧ complex_measurable(Ω, G, v) ∧ Q = ae_class(Ω, S, μ, v)",
										Witness(f),
										By(Normalized, parts, image[0], At(projectionIsClass, Ω, S, μ, p, f)))
									c.Show(
										"so Q lies in the measurable subspace",
										By(
											measure,
											exponent,
											sigma,
											included,
											represented,
											LpMeasurableRepresentative.At(Ω, S, μ, p, G, Q)))
								})
						}))
				})
			measurableSubmodule := ctx.Lemma(Statement{
				Binders: "∀Ω:set(A). ∀S G:set(set(A)). ∀μ:(set(A) → extended_nonneg_real). ∀p:real.",
				Hypotheses: []string{
					"measure_on(Ω, S, μ)",
					"&1 ≤ p",
					"sigma_algebra_on(Ω, G)",
					"G ⊆ S",
				},
				Conclusion: "submodule(complex_ring, «W»(Ω, S, μ, p), lp_measurable_subspace(Ω, S, μ, G, p))",
			},
				func(
					a *Argument,
					Ω *Expr[Set[A]],
					S, G *Expr[Set[Set[A]]],
					μ *Arrow[Set[A], ExtendedNonnegReal],
					p *Expr[Real],
					measure, exponent, sigma, included Fact,
				) {
					ring := a.TermAs[module_record.RingOps[Complex]]("complex_ring")
					V := a.TermAs[module_record.ModuleOps[Complex, Fun[A, Complex]]]("«V»(Ω, S, μ, p)")
					W := a.TermAs[module_record.ModuleOps[Complex, Set[Fun[A, Complex]]]]("«W»(Ω, S, μ, p)")
					π := a.TermAs[Fun[Fun[A, Complex], Set[Fun[A, Complex]]]]("«π»(Ω, S, μ, p)")
					both := a.TermAs[Set[Fun[A, Complex]]]("lp_functions(Ω, S, μ, p) ∩ measurable_functions(Ω, G)")
					projection := a.Have(
						"π is a homomorphism onto «W»",
						"module_homomorphism(complex_ring, «V»(Ω, S, μ, p), «W»(Ω, S, μ, p), «π»(Ω, S, μ, p))",
						By(measure, exponent, At(projectionHom, Ω, S, μ, p)))
					representatives := a.Have(
						"the G-measurable functions of Lᵖ form a submodule of «V»",
						"submodule(complex_ring, «V»(Ω, S, μ, p), lp_functions(Ω, S, μ, p) ∩ measurable_functions(Ω, G))",
						By(measure, exponent, sigma, At(representativeSubmodule, Ω, S, G, μ, p)))
					a.Show(
						"so does their image under π, which is the measurable subspace",
						By(
							projection,
							representatives,
							module_homomorphism.HomImageSubmodule.At(ring, V, W, π, both),
							measure,
							exponent,
							sigma,
							included,
							At(measurableImage, Ω, S, G, μ, p)))
				})
			limitsStayMeasurable := ctx.Lemma(Statement{
				Binders: "∀Ω:set(A). " +
					"∀S G:set(set(A)). " +
					"∀μ:(set(A) → extended_nonneg_real). " +
					"∀p:real. " +
					"∀q:(num → set(A → complex)). " +
					"∀L:set(A → complex).",
				Hypotheses: []string{
					"measure_on(Ω, S, μ)",
					"&1 ≤ p",
					"sigma_algebra_on(Ω, G)",
					"G ⊆ S",
					"metric_space(«W»(Ω, S, μ, p).carrier, «dW»(Ω, S, μ, p))",
					"∀n:num. q(n) ∈ lp_measurable_subspace(Ω, S, μ, G, p)",
					"metric_converges_to(«W»(Ω, S, μ, p).carrier, «dW»(Ω, S, μ, p), q, L)",
				},
				Conclusion: "L ∈ lp_measurable_subspace(Ω, S, μ, G, p)",
			},
				func(
					a *Argument,
					Ω *Expr[Set[A]],
					S, G *Expr[Set[Set[A]]],
					μ *Arrow[Set[A], ExtendedNonnegReal],
					p *Expr[Real],
					q *Arrow[Nat, Set[Fun[A, Complex]]],
					L *Expr[Set[Fun[A, Complex]]],
					measure, exponent, sigma, included, metric, inSubspace, converges Fact,
				) {
					MS := a.TermAs[module_record.ModuleOps[Complex, Fun[A, Complex]]](
						"measurable_function_module(Ω, S)")
					lp := a.TermAs[Set[Fun[A, Complex]]]("lp_functions(Ω, S, μ, p)")
					classes := a.TermAs[Set[Set[Fun[A, Complex]]]]("«W»(Ω, S, μ, p).carrier")
					dW := a.TermAs[Fun2[Set[Fun[A, Complex]], Set[Fun[A, Complex]], Real]]("«dW»(Ω, S, μ, p)")
					carrierV := a.TermAs[Set[Fun[A, Complex]]]("«V»(Ω, S, μ, p).carrier")
					dV := a.TermAs[Fun2[Fun[A, Complex], Fun[A, Complex], Real]]("«dV»(Ω, S, μ, p)")
					lpModule := lp_space.LpFunctionModuleDef.At(Ω, S, μ, p)
					fields := module_record.RestrictModuleFields.At(MS, lp)
					eachRepresented := a.Have(
						"each q(n) is the class of a G-measurable function of Lᵖ",
						"∀n:num. ∃f:(A → complex). "+
							"    f ∈ lp_functions(Ω, S, μ, p) ∧ complex_measurable(Ω, G, f) ∧ q(n) = ae_class(Ω, S, μ, f)",
						a.ForEach(func(n *Expr[Nat]) Action {
							return By(
								measure,
								exponent,
								sigma,
								included,
								inSubspace.At(n),
								LpMeasurableRepresentative.At(Ω, S, μ, p, G, q.Apply(n)))
						}))
					k, chosen := a.ObtainAs[Fun2[Nat, A, Complex]](
						"choose such a representative k(n) of every q(n)",
						"∃k:(num → A → complex). "+
							"    (∀n:num. k(n) ∈ lp_functions(Ω, S, μ, p) ∧ complex_measurable(Ω, G, k(n))) ∧ "+
							"    (∀n:num. q(n) = ae_class(Ω, S, μ, k(n)))",
						By(
							eachRepresented,
							functions.ChooseOn.At(
								a.TermAs[Fun2[Nat, Fun[A, Complex], Bool]]("λn:num. λf:(A → complex). "+
									"    f ∈ lp_functions(Ω, S, μ, p) ∧ complex_measurable(Ω, G, f) ∧ q(n) = ae_class(Ω, S, μ, f)"),
								a.TermAs[Set[Nat]]("𝕌")),
							set_basic.InUniv.Inst[Nat]()))
					representatives := a.Conjuncts(
						chosen,
						"every k(n) lies in Lᵖ and is G-measurable",
						"q(n) is the class of k(n)")
					inV := a.Have(
						"every k(n) lies in «V»",
						"∀n:num. k(n) ∈ «V»(Ω, S, μ, p).carrier",
						a.ForEach(func(n *Expr[Nat]) Action {
							return By(representatives[0].At(n), lpModule, fields)
						}))
					classesCauchy := a.Have(
						"the q(n) converge, so they are Cauchy",
						"metric_cauchy(«W»(Ω, S, μ, p).carrier, «dW»(Ω, S, μ, p), q)",
						By(metric, converges, complete_metric.ConvergentImpCauchy.At(classes, dW, q, L)))
					pairDistances := a.Have(
						"π keeps distances, so the k(n) lie as far apart as the q(n)",
						"∀m n:num. «dW»(Ω, S, μ, p, q(m), q(n)) = «dV»(Ω, S, μ, p, k(m), k(n))",
						Derive(func(b *Argument) {
							m := b.FixAs[Nat]("m")
							n := b.FixAs[Nat]("n")
							km := b.TermAs[Fun[A, Complex]]("k(m)")
							kn := b.TermAs[Fun[A, Complex]]("k(n)")
							b.Show(
								"q(m) and q(n) are the classes of k(m) and k(n), and both distances are ‖k(m) − k(n)‖ₚ",
								By(
									measure,
									exponent,
									representatives[0].At(m),
									representatives[0].At(n),
									representatives[1].At(m),
									representatives[1].At(n),
									LpClassDistance.At(Ω, S, μ, p, km, kn),
									lp_space.LpDistance.At(Ω, S, μ, p)))
						}))
					cauchyTail := a.Conjuncts(
						a.Unfolded(classesCauchy, complete_metric.MetricCauchyDef),
						"every q(n) is a class of Lᵖ",
						"past some N the q(n) lie within any ε of each other")
					representativeTail := a.Simplified(cauchyTail[1], Fwd(pairDistances))
					representativesCauchy := a.Have(
						"so the k(n) are Cauchy for the p-seminorm",
						"metric_cauchy(«V»(Ω, S, μ, p).carrier, «dV»(Ω, S, μ, p), k)",
						By(inV, representativeTail, complete_metric.MetricCauchyDef.At(carrierV, dV, k)))
					g, limit := a.ObtainAs[Fun[A, Complex]](
						"by the fast Cauchy limit at G they converge in the seminorm to a G-measurable g in Lᵖ",
						"∃g:(A → complex). "+
							"    g ∈ lp_functions(Ω, S, μ, p) ∧ "+
							"    complex_measurable(Ω, G, g) ∧ "+
							"    (λn:num. lp_seminorm(Ω, S, μ, p, λx:A. k(n, x) - g(x))) ⟶ &0",
						By(
							measure,
							exponent,
							sigma,
							included,
							representatives[0],
							representativesCauchy,
							lp_space.FastCauchyLimit.At(Ω, S, μ, p, G, k)))
					limitParts := a.Conjuncts(
						limit,
						"g lies in Lᵖ",
						"g is G-measurable",
						"the seminorm errors tend to zero")
					classG := a.TermAs[Set[Fun[A, Complex]]]("ae_class(Ω, S, μ, g)")
					distancesToLimit := a.Have(
						"the distance from q(n) to the class of g is the seminorm error at n",
						"∀n:num. "+
							"    «dW»(Ω, S, μ, p, q(n), ae_class(Ω, S, μ, g)) = lp_seminorm(Ω, S, μ, p, λx:A. k(n, x) - g(x))",
						Derive(func(b *Argument) {
							n := b.FixAs[Nat]("n")
							kn := b.TermAs[Fun[A, Complex]]("k(n)")
							b.Show(
								"q(n) is the class of k(n), and the classes of k(n) and g lie ‖k(n) − g‖ₚ apart",
								By(
									measure,
									exponent,
									representatives[0].At(n),
									representatives[1].At(n),
									limitParts[0],
									LpClassDistance.At(Ω, S, μ, p, kn, g)))
						}))
					// The errors e(n) tend to zero in the form |e(n) - 0| < ε past some N, and the
					// distance from q(n) to the class of g is e(n) ≤ |e(n) - 0|: the same N serves.
					errors := a.Unfolded(limitParts[2], real_sequences.RealConvergesToDef)
					distancesSmall := a.Have(
						"so the distances to the class of g fall below any ε",
						"∀ε:real. &0 < ε ⇒ ∃N:num. ∀n:num. N ≤ n ⇒ «dW»(Ω, S, μ, p, q(n), ae_class(Ω, S, μ, g)) < ε",
						Derive(func(b *Argument) {
							ε := b.FixAs[Real]("ε")
							positive := b.Assume()
							N, tail := b.UnpackAs[Nat](GroupPremises(positive, errors.At(ε)), "N")
							b.Take(N)
							n := b.FixAs[Nat]("n")
							past := b.Assume()
							b.Show(
								"the distance at n is the error there, which its absolute value bounds",
								ByArith(
									past,
									tail.At(n),
									distancesToLimit.At(n),
									real_sgn_abs.AbsDominates.At(b.TermAs[Real]("lp_seminorm(Ω, S, μ, p, λx:A. k(n, x) - g(x)) - &0"))))
						}))
					convergesToClass := a.Have(
						"so the q(n) converge to the class of g",
						"metric_converges_to(«W»(Ω, S, μ, p).carrier, «dW»(Ω, S, μ, p), q, ae_class(Ω, S, μ, g))",
						By(
							measure,
							exponent,
							limitParts[0],
							LpNormClass.At(Ω, S, μ, p, g),
							converges,
							complete_metric.MetricConvergesToDef.At(classes, dW, q, L),
							distancesSmall,
							complete_metric.MetricConvergesToDef.At(classes, dW, q, classG)))
					sameLimit := a.Have(
						"limits being unique, L is the class of g",
						"L = ae_class(Ω, S, μ, g)",
						By(metric, converges, convergesToClass, complete_metric.LimitUnique.At(classes, dW, q, L, classG)))
					represented := a.Have(
						"g is a G-measurable representative of L in Lᵖ",
						"∃v:(A → complex). "+
							"    v ∈ lp_functions(Ω, S, μ, p) ∧ complex_measurable(Ω, G, v) ∧ L = ae_class(Ω, S, μ, v)",
						Witness(g),
						By(limitParts[0], limitParts[1], sameLimit))
					a.Show(
						"so L lies in the measurable subspace",
						By(
							measure,
							exponent,
							sigma,
							included,
							represented,
							LpMeasurableRepresentative.At(Ω, S, μ, p, G, L)))
				})
			return ctx.Theorem(headline,
				func(
					a *Argument,
					Ω *Expr[Set[A]],
					S *Expr[Set[Set[A]]],
					μ *Arrow[Set[A], ExtendedNonnegReal],
					p *Expr[Real],
					G *Expr[Set[Set[A]]],
					measure, exponent, sigma, included Fact,
				) {
					ring := a.TermAs[module_record.RingOps[Complex]]("complex_ring")
					W := a.TermAs[module_record.ModuleOps[Complex, Set[Fun[A, Complex]]]]("«W»(Ω, S, μ, p)")
					norm := a.TermAs[Fun[Set[Fun[A, Complex]], Real]]("lp_norm(Ω, S, μ, p)")
					classes := a.TermAs[Set[Set[Fun[A, Complex]]]]("«W»(Ω, S, μ, p).carrier")
					dW := a.TermAs[Fun2[Set[Fun[A, Complex]], Set[Fun[A, Complex]], Real]]("«dW»(Ω, S, μ, p)")
					subspace := a.TermAs[Set[Set[Fun[A, Complex]]]]("lp_measurable_subspace(Ω, S, μ, G, p)")
					isSubmodule := a.Have(
						"the measurable classes form a submodule of «W»",
						"submodule(complex_ring, «W»(Ω, S, μ, p), lp_measurable_subspace(Ω, S, μ, G, p))",
						By(measure, exponent, sigma, included, At(measurableSubmodule, Ω, S, G, μ, p)))
					metric := a.Have(
						"«W» is a Banach space, so its norm makes the classes a metric space",
						"metric_space(«W»(Ω, S, μ, p).carrier, «dW»(Ω, S, μ, p))",
						By(
							measure,
							exponent,
							LpBanach.At(Ω, S, μ, p),
							hilbert_space.BanachSpace.At(W, norm),
							hilbert_space.NormMetric.At(W, norm)))
					sequentiallyClosed := a.Have(
						"every limit of classes of the subspace lies in it",
						Statement{
							Binders: "∀q:(num → set(A → complex)). ∀L:set(A → complex).",
							Hypotheses: []string{
								"∀n:num. q(n) ∈ lp_measurable_subspace(Ω, S, μ, G, p)",
								"metric_converges_to(«W»(Ω, S, μ, p).carrier, «dW»(Ω, S, μ, p), q, L)",
							},
							Conclusion: "L ∈ lp_measurable_subspace(Ω, S, μ, G, p)",
						},
						Derive(func(b *Argument) {
							q := b.FixAs[Fun[Nat, Set[Fun[A, Complex]]]]("q")
							L := b.FixAs[Set[Fun[A, Complex]]]("L")
							sequence := b.Assume()
							b.Show(
								"limits of measurable classes are measurable",
								By(
									measure,
									exponent,
									sigma,
									included,
									metric,
									sequence,
									At(limitsStayMeasurable, Ω, S, G, μ, p, q, L)))
						}))
					closedInMetric := a.Have(
						"so the subspace, lying among the classes, is closed for the metric",
						"closed_in(metric_topology(«W»(Ω, S, μ, p).carrier, «dW»(Ω, S, μ, p)), "+
							"    lp_measurable_subspace(Ω, S, μ, G, p))",
						By(
							metric,
							isSubmodule,
							submodule.SubmoduleSubset.At(ring, W, subspace),
							sequentiallyClosed,
							complete_metric.ClosedIffSequential.At(classes, dW, subspace)))
					a.Show(
						"the norm topology is the topology of that metric",
						By(isSubmodule, closedInMetric, hilbert_space.NormTopologyDef.At(W, norm)))
				})
		}),
})}
