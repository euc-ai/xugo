// body_volumes.go — the volumes of bodies in ℝⁿ: a half-open box, a
// product of two Borel sets and the interval [−a, a].

package product_coordinates

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_field"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_product"
	"github.com/euc-ai/xugo/library/proofs/measure/complex_measure_integral"
	"github.com/euc-ai/xugo/library/proofs/measure/measurable_function"
	"github.com/euc-ai/xugo/library/proofs/measure/measure_integral"
	"github.com/euc-ai/xugo/library/proofs/measure/measure_space"
	"github.com/euc-ai/xugo/library/proofs/measure/nonneg_integral"
	"github.com/euc-ai/xugo/library/proofs/real/extended_nonneg_real"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/sigma_algebra"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean_topology"
	"github.com/euc-ai/xugo/library/registry"
)

// ProductSetMeasure — the points of ℝⁿ⁺ᵏ whose first n coordinates lie in a
// Borel set A of ℝⁿ and whose last k coordinates lie in a Borel set C of ℝᵏ,
// both of finite measure, form a Borel set of measure λ(A)·λ(C). The
// indicators of A and C are integrable with integrals λ(A) and λ(C), so
// Fubini's split integrates the product of their pulls to λ(A)·λ(C); on ℝⁿ⁺ᵏ
// that product is the indicator of the joined set, which is therefore
// integrable — the joined set is the Borel set where it reaches 1, of finite
// measure — and its integral is the measure of the joined set.
var ProductSetMeasure = productSetMeasureThm{family.Add(registry.ProofEntry{
	Name: "ProductSetMeasure",
	Key:  "prop_b8ee961e0bcfd717",
	Build: family.Sections(Statement{
		Binders: "∀n k:num. ∀A C:set(num → real).",
		Hypotheses: []string{
			"A ∈ borel_sets(euclidean_topology(n))",
			"C ∈ borel_sets(euclidean_topology(k))",
			"product_lebesgue(n, A) ≠ extended_infinity",
			"product_lebesgue(k, C) ≠ extended_infinity",
		},
		Conclusion: "«joined» ∈ borel_sets(euclidean_topology(n + k)) ∧ " +
			"product_lebesgue(n + k, «joined») = product_lebesgue(n, A) * product_lebesgue(k, C)",
		Abbrev: Abbrev{
			{Name: "space", Text: "λn:num. {x:num → real | vec⟨n⟩(real_of_num(0), x)}"},
			{Name: "joined", Text: "{x:num → real | " +
				"    vec⟨n + k⟩(real_of_num(0), x) ∧ " +
				"    (λi:num. COND(i < n, x(i), &0)) ∈ A ∧ " +
				"    (λi:num. x(n + i)) ∈ C}"},
			{Name: "indicator", Text: "λE:set(num → real). λx:num → real. COND(x ∈ E, &1, &0)"},
			{Name: "product", Text: "λx:num → real. " +
				"    complex_of_real(«indicator»(A, λi:num. COND(i < n, x(i), &0))) * " +
				"    complex_of_real(«indicator»(C, λi:num. x(n + i)))"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		indicatorIntegral := ctx.Lemma(Statement{
			Binders: "∀m:num. ∀E:set(num → real).",
			Hypotheses: []string{
				"E ∈ borel_sets(euclidean_topology(m))",
				"product_lebesgue(m, E) ≠ extended_infinity",
			},
			Conclusion: "complex_integrable(«space»(m), " +
				"    borel_sets(euclidean_topology(m)), " +
				"    product_lebesgue(m), " +
				"    λx:num → real. complex_of_real(«indicator»(E, x))) ∧ " +
				"complex_measure_integral(«space»(m), " +
				"    borel_sets(euclidean_topology(m)), " +
				"    product_lebesgue(m), " +
				"    λx:num → real. complex_of_real(«indicator»(E, x))) = " +
				"complex_of_real(extended_to_real(product_lebesgue(m, E)))",
		}, func(arg *Argument, m *Expr[Nat], E *Expr[Set[Fun[Nat, Real]]], borel, finite Fact) {
			space := arg.TermAs[Set[Fun[Nat, Real]]]("«space»(m)")
			sets := arg.TermAs[Set[Set[Fun[Nat, Real]]]]("borel_sets(euclidean_topology(m))")
			lebesgue := arg.Term("product_lebesgue(m)")
			one := arg.TermAs[Real]("&1")
			measure := ProductLebesgueMeasureOn.At(m)
			integrable := arg.Have(
				"the indicator of E is integrable, and its integral is the measure of E",
				"sigma_algebra_on(«space»(m), borel_sets(euclidean_topology(m))) ∧ "+
					"real_integrable(«space»(m), "+
					"    borel_sets(euclidean_topology(m)), "+
					"    product_lebesgue(m), "+
					"    «indicator»(E)) ∧ "+
					"measure_integral(«space»(m), "+
					"    borel_sets(euclidean_topology(m)), "+
					"    product_lebesgue(m), "+
					"    «indicator»(E)) = "+
					"extended_to_real(product_lebesgue(m, E))",
				ByArith(
					borel,
					finite,
					measure,
					At(measure_space.MeasureSigmaAlgebra.Inst[Fun[Nat, Real]](), space, sets, lebesgue),
					At(measure_integral.IntegrableIndicator.Inst[Fun[Nat, Real]](), space, sets, lebesgue, E, one),
					At(measure_integral.IntegralIndicator.Inst[Fun[Nat, Real]](), space, sets, lebesgue, E, one)))
			arg.Show(
				"read in ℂ, it keeps both",
				ByArith(
					integrable,
					At(
						complex_measure_integral.ComplexRealEmbedding.Inst[Fun[Nat, Real]](),
						space,
						sets,
						lebesgue,
						arg.TermAs[Fun[Fun[Nat, Real], Real]]("«indicator»(E)"))))
		})

		return ctx.Theorem(headline, func(
			arg *Argument,
			n, k *Expr[Nat],
			A, C *Expr[Set[Fun[Nat, Real]]],
			borelA, borelC, finiteA, finiteC Fact,
		) {
			space := arg.TermAs[Set[Fun[Nat, Real]]]("«space»(n + k)")
			sets := arg.TermAs[Set[Set[Fun[Nat, Real]]]]("borel_sets(euclidean_topology(n + k))")
			lebesgue := arg.Term("product_lebesgue(n + k)")
			joined := arg.TermAs[Set[Fun[Nat, Real]]]("«joined»")
			indicator := arg.TermAs[Fun[Fun[Nat, Real], Real]]("«indicator»(«joined»)")
			product := arg.TermAs[Fun[Fun[Nat, Real], Complex]]("«product»")
			realPart := arg.TermAs[Fun[Fun[Nat, Real], Real]]("λx:num → real. re(«product»(x))")
			one := arg.TermAs[Real]("&1")
			volumeA := arg.TermAs[extended_nonneg_real.ExtendedNonnegReal]("product_lebesgue(n, A)")
			volumeC := arg.TermAs[extended_nonneg_real.ExtendedNonnegReal]("product_lebesgue(k, C)")
			volume := arg.TermAs[extended_nonneg_real.ExtendedNonnegReal]("product_lebesgue(n + k, «joined»)")

			measure := ProductLebesgueMeasureOn.At(arg.TermAs[Nat]("n + k"))
			fubini := arg.Conjuncts(
				arg.Have(
					"Fubini's split integrates the product of the pulled indicators to λ(A)·λ(C)",
					"complex_integrable(«space»(n + k), "+
						"    borel_sets(euclidean_topology(n + k)), "+
						"    product_lebesgue(n + k), "+
						"    «product») ∧ "+
						"complex_measure_integral(«space»(n + k), "+
						"    borel_sets(euclidean_topology(n + k)), "+
						"    product_lebesgue(n + k), "+
						"    «product») = "+
						"complex_of_real(extended_to_real(product_lebesgue(n, A))) * "+
						"complex_of_real(extended_to_real(product_lebesgue(k, C)))",
					By(
						arg.Have(
							"the indicator of A, read in ℂ, is integrable with integral λ(A)",
							"complex_integrable(«space»(n), "+
								"    borel_sets(euclidean_topology(n)), "+
								"    product_lebesgue(n), "+
								"    λx:num → real. complex_of_real(«indicator»(A, x))) ∧ "+
								"complex_measure_integral(«space»(n), "+
								"    borel_sets(euclidean_topology(n)), "+
								"    product_lebesgue(n), "+
								"    λx:num → real. complex_of_real(«indicator»(A, x))) = "+
								"complex_of_real(extended_to_real(product_lebesgue(n, A)))",
							By(borelA, finiteA, At(indicatorIntegral, n, A))),
						arg.Have(
							"and so is the indicator of C, with integral λ(C)",
							"complex_integrable(«space»(k), "+
								"    borel_sets(euclidean_topology(k)), "+
								"    product_lebesgue(k), "+
								"    λx:num → real. complex_of_real(«indicator»(C, x))) ∧ "+
								"complex_measure_integral(«space»(k), "+
								"    borel_sets(euclidean_topology(k)), "+
								"    product_lebesgue(k), "+
								"    λx:num → real. complex_of_real(«indicator»(C, x))) = "+
								"complex_of_real(extended_to_real(product_lebesgue(k, C)))",
							By(borelC, finiteC, At(indicatorIntegral, k, C))),
						ProductLebesgueSplit.At(
							n,
							k,
							arg.TermAs[Fun[Fun[Nat, Real], Complex]]("λx:num → real. complex_of_real(«indicator»(A, x))"),
							arg.TermAs[Fun[Fun[Nat, Real], Complex]]("λx:num → real. complex_of_real(«indicator»(C, x))")))),
				"the product of the pulled indicators is integrable",
				"with integral λ(A)·λ(C)")
			pointwise := arg.Have(
				"on ℝⁿ⁺ᵏ the real part of that product is the indicator of the joined set",
				"∀x:(num → real). x ∈ «space»(n + k) ⇒ re(«product»(x)) = «indicator»(«joined», x)",
				Derive(func(b *Argument) {
					b.FixAs[Fun[Nat, Real]]("x")
					inSpace := b.Assume()
					b.Show(
						"a product of two indicators is the indicator of both conditions",
						Simp(Rev(complex_field.OfRealMul), Fwd(complex_field.PartsOfReal)),
						ByArith(inSpace))
				}))
			integrable := arg.Have(
				"so the indicator of the joined set is integrable",
				"real_integrable(«space»(n + k), "+
					"    borel_sets(euclidean_topology(n + k)), "+
					"    product_lebesgue(n + k), "+
					"    «indicator»(«joined»))",
				By(
					pointwise,
					fubini[0],
					At(
						complex_measure_integral.ComplexIntegrableParts.Inst[Fun[Nat, Real]](),
						space,
						sets,
						lebesgue,
						product),
					At(
						measure_integral.RealIntegrableEqOn.Inst[Fun[Nat, Real]](),
						space,
						sets,
						lebesgue,
						realPart,
						indicator)))
			reaches := arg.Have(
				"the indicator reaches 1 exactly on the joined set",
				"∀x:num → real. &1 ≤ «indicator»(«joined», x) ⇔ x ∈ «joined»",
				Derive(func(b *Argument) {
					b.FixAs[Fun[Nat, Real]]("x")
					b.Cases(b.Term("x ∈ «joined»"))
					b.When(
						"on the set it is 1",
						func(c *Argument, in Fact) {
							c.Show(
								"1 ≤ 1",
								ByArith(in))
						})
					b.Otherwise(
						"off the set it is 0",
						func(c *Argument, out Fact) {
							c.Show(
								"0 < 1",
								ByArith(out))
						})
				}))
			borelJoined := arg.Have(
				"the joined set is the Borel set where the measurable indicator reaches 1",
				"«joined» ∈ borel_sets(euclidean_topology(n + k))",
				By(
					arg.Have(
						"where the indicator reaches 1 is Borel",
						"{x:num → real | x ∈ «space»(n + k) ∧ &1 ≤ «indicator»(«joined», x)} ∈ "+
							"borel_sets(euclidean_topology(n + k))",
						By(
							integrable,
							measure,
							At(measure_space.MeasureSigmaAlgebra.Inst[Fun[Nat, Real]](), space, sets, lebesgue),
							At(measure_integral.RealIntegrableDef.Inst[Fun[Nat, Real]](), space, sets, lebesgue, indicator),
							At(measurable_function.RealMeasurableAtLeast.Inst[Fun[Nat, Real]](), space, sets, indicator, one))),
					arg.Have(
						"and that is the joined set",
						"«joined» = {x:num → real | x ∈ «space»(n + k) ∧ &1 ≤ «indicator»(«joined», x)}",
						Simp(Fwd(set_basic.Extension)),
						BySets(reaches))))
			finite := arg.Have(
				"the joined set has finite measure: the integral of "+
					"its integrable indicator in [0, ∞] is its measure",
				"product_lebesgue(n + k, «joined») ≠ extended_infinity",
				By(
					arg.Have(
						"the indicator read in [0, ∞]",
						"∀x:num → real. "+
							"    extended_of_real(«indicator»(«joined», x)) = COND(x ∈ «joined», extended_of_real(&1), &0)",
						Derive(func(b *Argument) {
							b.FixAs[Fun[Nat, Real]]("x")
							b.Cases(b.Term("x ∈ «joined»"))
							b.When(
								"on the set it is 1",
								func(c *Argument, in Fact) {
									c.Show(
										"the image of 1",
										ByArith(in))
								})
							b.Otherwise(
								"off the set it is 0",
								func(c *Argument, out Fact) {
									c.Show(
										"the image of 0",
										ByArith(out, extended_nonneg_real.OfRealNeg.At(arg.TermAs[Real]("&0"))))
								})
						})),
					borelJoined,
					measure,
					integrable,
					At(measure_integral.IntegrablePartsFinite.Inst[Fun[Nat, Real]](), space, sets, lebesgue, indicator),
					At(
						nonneg_integral.NonnegIntegralEqOn.Inst[Fun[Nat, Real]](),
						space,
						sets,
						lebesgue,
						arg.Term("λx:num → real. extended_of_real(«indicator»(«joined», x))"),
						arg.Term("λx:num → real. COND(x ∈ «joined», extended_of_real(&1), &0)")),
					At(
						nonneg_integral.NonnegIntegralIndicator.Inst[Fun[Nat, Real]](),
						space,
						sets,
						lebesgue,
						joined,
						arg.Term("extended_of_real(&1)")),
					extended_nonneg_real.MulComm.At(
						arg.TermAs[extended_nonneg_real.ExtendedNonnegReal]("extended_of_real(&1)"),
						volume),
					extended_nonneg_real.MulOne.At(volume)))
			integral := arg.Have(
				"the integral of the indicator is that of the real part of the product, λ(A)·λ(C)",
				"measure_integral(«space»(n + k), "+
					"    borel_sets(euclidean_topology(n + k)), "+
					"    product_lebesgue(n + k), "+
					"    «indicator»(«joined»)) = "+
					"extended_to_real(product_lebesgue(n, A)) * extended_to_real(product_lebesgue(k, C))",
				By(
					pointwise,
					fubini[1],
					measure,
					At(
						measure_space.AEOfEverywhere.Inst[Fun[Nat, Real]](),
						space,
						sets,
						lebesgue,
						arg.Term("λx:num → real. re(«product»(x)) = «indicator»(«joined», x)")),
					At(measure_space.AEEqualDef, space, sets, lebesgue, realPart, indicator),
					At(measure_integral.IntegralAE.Inst[Fun[Nat, Real]](), space, sets, lebesgue, realPart, indicator),
					At(
						complex_measure_integral.ComplexIntegralParts.Inst[Fun[Nat, Real]](),
						space,
						sets,
						lebesgue,
						product),
					complex_field.OfRealMul.At(
						arg.TermAs[Real]("extended_to_real(product_lebesgue(n, A))"),
						arg.TermAs[Real]("extended_to_real(product_lebesgue(k, C))")),
					complex_field.PartsOfReal.At(
						arg.TermAs[Real](
							"extended_to_real(product_lebesgue(n, A)) * extended_to_real(product_lebesgue(k, C))"))))
			arg.Show(
				"the measure of the joined set, its integral, is λ(A)·λ(C), all three finite",
				ByArith(
					finiteA,
					finiteC,
					finite,
					integral,
					borelJoined,
					measure,
					At(measure_integral.IntegralIndicator.Inst[Fun[Nat, Real]](), space, sets, lebesgue, joined, one),
					extended_nonneg_real.OfRealToReal.At(volume),
					extended_nonneg_real.OfRealToReal.At(volumeA),
					extended_nonneg_real.OfRealToReal.At(volumeC),
					extended_nonneg_real.ToRealNonneg.At(volumeA),
					extended_nonneg_real.OfRealMul.At(
						arg.TermAs[Real]("extended_to_real(product_lebesgue(n, A))"),
						arg.TermAs[Real]("extended_to_real(product_lebesgue(k, C))"))))
		})
	}),
})}

// BoxMeasure — a half-open box of ℝⁿ whose sides [aᵢ, bᵢ) are ordered is a
// Borel set, measured by the product of its sides: it is one of the boxes
// that generate the Borel sets, and the rectangle formula measures it.
var BoxMeasure = boxMeasureThm{family.Add(registry.ProofEntry{
	Name: "BoxMeasure",
	Key:  "prop_5bdf42bd7afd6eb9",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. ∀a b:(num → real).",
		Hypotheses: []string{
			"∀i:num. i < n ⇒ a(i) ≤ b(i)",
		},
		Conclusion: "euclidean_box⟨n⟩(a, b) ∈ borel_sets(euclidean_topology(n)) ∧ " +
			"product_lebesgue(n, euclidean_box⟨n⟩(a, b)) = " +
			"extended_of_real(real_product({i:num | i < n}, λi:num. b(i) - a(i)))",
		Abbrev: Abbrev{
			{Name: "space", Text: "{x:num → real | vec⟨n⟩(real_of_num(0), x)}"},
			{Name: "boxes", Text: "{s:set(num → real) | ∃c d:(num → real). s = euclidean_box⟨n⟩(c, d)}"},
		},
	}, func(arg *Argument, n *Expr[Nat], a, b *Arrow[Nat, Real], ordered Fact) {
		space := arg.TermAs[Set[Fun[Nat, Real]]]("«space»")
		boxes := arg.TermAs[Set[Set[Fun[Nat, Real]]]]("«boxes»")
		generated := arg.Conjuncts(
			GroupPremises(
				arg.Have(
					"every box lies in ℝⁿ",
					"«boxes» ⊆ {s:set(num → real) | s ⊆ «space»}",
					Simp(Fwd(euclidean_topology.BoxDef)),
					SetTac()),
				sigma_algebra.GeneratedSigmaAlgebra.At(space, boxes)),
			"the boxes generate a σ-algebra on ℝⁿ",
			"which contains them")
		arg.Have(
			"the box is one of the boxes, so it lies in the σ-algebra they generate",
			"euclidean_box⟨n⟩(a, b) ∈ generated_sigma(«space», «boxes»)",
			By(
				generated[1],
				arg.Have(
					"the box is one of the boxes",
					"euclidean_box⟨n⟩(a, b) ∈ «boxes»",
					By(set_basic.ComprehensionSpecDef)),
				set_basic.SubsetDef.At(
					boxes, arg.TermAs[Set[Set[Fun[Nat, Real]]]]("generated_sigma(«space», «boxes»)"))))
		arg.Show(
			"the box is Borel, and the rectangle formula measures it",
			SplitConj(
				Case(
					"the σ-algebra the boxes generate is the Borel one",
					Cite(BorelBoxes)),
				Case(
					"the rectangle formula",
					By(ordered, ProductLebesgueBoxVolume.At(n), BoxVolumeMeasureDef))))
	}),
})}

// IntervalMeasure — the closed interval [−a, a] of ℝ¹ is Borel and has
// measure 2a. It is where the measurable |y₀| is at most a. It contains the
// half-open interval [−a, a), of measure 2a, and lies in [−a, a + ε) for every
// ε > 0, of measure 2a + ε.
var IntervalMeasure = intervalMeasureThm{family.Add(registry.ProofEntry{
	Name: "IntervalMeasure",
	Key:  "prop_3d1be01a6fb17da7",
	Build: family.Theorem(Statement{
		Binders: "∀a:real.",
		Hypotheses: []string{
			"&0 ≤ a",
		},
		Conclusion: "«segment» ∈ borel_sets(euclidean_topology(1)) ∧ " +
			"product_lebesgue(1, «segment») = extended_of_real(&2 * a)",
		Abbrev: Abbrev{
			{Name: "line", Text: "{x:num → real | vec⟨1⟩(real_of_num(0), x)}"},
			{Name: "segment", Text: "{y:num → real | vec⟨1⟩(real_of_num(0), y) ∧ |y(0)| ≤ a}"},
			{Name: "box", Text: "λc d:real. euclidean_box⟨1⟩(λi:num. c, λi:num. d)"},
		},
	}, func(arg *Argument, a *Expr[Real], nonneg Fact) {
		line := arg.TermAs[Set[Fun[Nat, Real]]]("«line»")
		sets := arg.TermAs[Set[Set[Fun[Nat, Real]]]]("borel_sets(euclidean_topology(1))")
		lebesgue := arg.Term("product_lebesgue(1)")
		one := arg.TermAs[Nat]("1")
		segment := arg.TermAs[Set[Fun[Nat, Real]]]("«segment»")
		volume := arg.TermAs[extended_nonneg_real.ExtendedNonnegReal]("product_lebesgue(1, «segment»)")
		lengthOf := arg.TermAs[extended_nonneg_real.ExtendedNonnegReal]("extended_of_real(&2 * a)")

		measure := ProductLebesgueMeasureOn.At(one)
		sigma := At(measure_space.MeasureSigmaAlgebra.Inst[Fun[Nat, Real]](), line, sets, lebesgue)
		intervals := arg.Have(
			"a half-open interval [c, d) of ℝ¹ is Borel, of measure d − c",
			Statement{
				Binders:    "∀c d:real.",
				Hypotheses: []string{"c ≤ d"},
				Conclusion: "«box»(c, d) ∈ borel_sets(euclidean_topology(1)) ∧ " +
					"product_lebesgue(1, «box»(c, d)) = extended_of_real(d - c)",
			},
			Derive(func(b *Argument) {
				b.FixAs[Real]("c")
				b.FixAs[Real]("d")
				ordered := b.Assume()
				lower := b.TermAs[Fun[Nat, Real]]("λi:num. c")
				upper := b.TermAs[Fun[Nat, Real]]("λi:num. d")
				oneFactor := b.Have(
					"a product over the one index 0 is its factor at 0",
					"∀u v:num → real. real_product({i:num | i < 1}, λi:num. v(i) - u(i)) = v(0) - u(0)",
					Derive(func(c *Argument) {
						c.FixAs[Fun[Nat, Real]]("u")
						c.FixAs[Fun[Nat, Real]]("v")
						c.Show(
							"the product below 1 is the empty product times the factor at 0",
							ByArith(real_product.BelowClauses.At(c.TermAs[Fun[Nat, Real]]("λi:num. v(i) - u(i)"))))
					}))
				b.Show(
					"[c, d) is a box, measured by its one side",
					By(
						b.Have(
							"its side is ordered",
							"∀i:num. i < 1 ⇒ c ≤ d",
							ByArith(ordered)),
						At(BoxMeasure, one, lower, upper),
						oneFactor.At(lower, upper)))
			}))
		borel := arg.Have(
			"the interval is where the measurable |y₀| is at most a, a Borel set",
			"«segment» ∈ borel_sets(euclidean_topology(1))",
			By(
				arg.Have(
					"where |y₀| is at most a is Borel",
					"{y:num → real | y ∈ «line» ∧ |y(0)| ≤ a} ∈ borel_sets(euclidean_topology(1))",
					By(
						measure,
						sigma,
						At(CoordinateMeasurable, one, arg.TermAs[Nat]("0")),
						At(
							measurable_function.RealMeasurableAbs.Inst[Fun[Nat, Real]](),
							line,
							sets,
							arg.TermAs[Fun[Fun[Nat, Real], Real]]("λy:num → real. y(0)")),
						At(
							measurable_function.RealMeasurableAtMost.Inst[Fun[Nat, Real]](),
							line,
							sets,
							arg.TermAs[Fun[Fun[Nat, Real], Real]]("λy:num → real. |y(0)|"),
							a))),
				arg.Have(
					"and that is the interval",
					"«segment» = {y:num → real | y ∈ «line» ∧ |y(0)| ≤ a}",
					Simp(Fwd(set_basic.Extension)),
					BySets())))
		lowerBound := arg.Have(
			"[−a, a) lies in the interval, so 2a is at most its measure",
			"extended_of_real(&2 * a) ≤ product_lebesgue(1, «segment»)",
			ByArith(
				measure,
				borel,
				nonneg,
				intervals.At(arg.TermAs[Real]("-a"), a),
				arg.Have(
					"[−a, a) lies in [−a, a]",
					"«box»(-a, a) ⊆ «segment»",
					BySets(
						At(
							euclidean_topology.BoxDef,
							one,
							arg.TermAs[Fun[Nat, Real]]("λi:num. -a"),
							arg.TermAs[Fun[Nat, Real]]("λi:num. a")),
						arg.Have(
							"the coordinate of a point of [−a, a) lies in [−a, a]",
							"∀y:num → real. (∀i:num. i < 1 ⇒ -a ≤ y(i) ∧ y(i) < a) ⇒ |y(0)| ≤ a",
							Derive(func(b *Argument) {
								b.FixAs[Fun[Nat, Real]]("y")
								bounds := b.Assume()
								b.Show(
									"read at the coordinate 0",
									ByArith(bounds.At(b.TermAs[Nat]("0"))))
							})))),
				At(
					measure_space.MeasureMono.Inst[Fun[Nat, Real]](),
					line,
					sets,
					lebesgue,
					arg.TermAs[Set[Fun[Nat, Real]]]("«box»(-a, a)"),
					segment)))
		upperBound := arg.Have(
			"the interval lies in [−a, a + ε), so its measure is at most 2a + ε",
			"∀e:real. &0 < e ⇒ product_lebesgue(1, «segment») ≤ extended_of_real(&2 * a) + extended_of_real(e)",
			Derive(func(b *Argument) {
				e := b.FixAs[Real]("e")
				positive := b.Assume()
				b.Show(
					"[−a, a] lies in [−a, a + ε), of measure 2a + ε",
					ByArith(
						measure,
						borel,
						nonneg,
						positive,
						intervals.At(b.TermAs[Real]("-a"), b.TermAs[Real]("a + e")),
						b.Have(
							"[−a, a] lies in [−a, a + ε)",
							"«segment» ⊆ «box»(-a, a + e)",
							BySets(
								At(
									euclidean_topology.BoxDef,
									one,
									b.TermAs[Fun[Nat, Real]]("λi:num. -a"),
									b.TermAs[Fun[Nat, Real]]("λi:num. a + e")),
								b.Have(
									"the only coordinate of ℝ¹ is the coordinate 0",
									"∀y:num → real. ∀i:num. |y(0)| ≤ a ∧ i < 1 ⇒ -a ≤ y(i) ∧ y(i) < a + e",
									Derive(func(c *Argument) {
										c.FixAs[Fun[Nat, Real]]("y")
										c.FixAs[Nat]("i")
										inside := c.Assume()
										c.Show(
											"i is 0",
											ByArith(positive, inside))
									})))),
						At(
							measure_space.MeasureMono.Inst[Fun[Nat, Real]](),
							line,
							sets,
							lebesgue,
							segment,
							b.TermAs[Set[Fun[Nat, Real]]]("«box»(-a, a + e)")),
						extended_nonneg_real.OfRealAdd.At(b.TermAs[Real]("&2 * a"), e)))
			}))
		arg.Show(
			"the measure is 2a",
			By(
				borel,
				lowerBound,
				upperBound,
				extended_nonneg_real.LeOfLeAddPositive.At(volume, lengthOf),
				extended_nonneg_real.LeAntisym.At(volume, lengthOf)))
	}),
})}
