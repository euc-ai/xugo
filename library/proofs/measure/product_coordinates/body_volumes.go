// body_volumes.go — the volumes of bodies in ℝⁿ: a half-open box, a
// product of two Borel sets, the interval [−a, a], the disc of radius b,
// and the convex body that multiplies intervals and discs.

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
	"github.com/euc-ai/xugo/library/proofs/real/lebesgue_riemann"
	"github.com/euc-ai/xugo/library/proofs/real/real_derivative"
	"github.com/euc-ai/xugo/library/proofs/real/real_integral"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_pow"
	"github.com/euc-ai/xugo/library/proofs/real/real_sgn_abs"
	"github.com/euc-ai/xugo/library/proofs/real/real_trigonometry"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/sigma_algebra"
	"github.com/euc-ai/xugo/library/proofs/vector/convex"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean_topology"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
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

// DiscMeasure — the closed disc of radius b in ℝ² is Borel and has area πb².
// It is where the measurable y₀² + y₁² is at most b², and it lies in a square,
// so its indicator is integrable. In polar coordinates a point at radius r > 0
// lies in the disc exactly when r ≤ b, so the angular integral is 2π for
// r ≤ b and 0 beyond, and the radial integral of 2πr over [0, b] is πb².
var DiscMeasure = discMeasureThm{family.Add(registry.ProofEntry{
	Name: "DiscMeasure",
	Key:  "prop_9142f02cd9e84253",
	Build: family.Theorem(Statement{
		Binders: "∀b:real.",
		Hypotheses: []string{
			"&0 ≤ b",
		},
		Conclusion: "«disc» ∈ borel_sets(euclidean_topology(2)) ∧ " +
			"product_lebesgue(2, «disc») = extended_of_real(π * b ^ 2)",
		Abbrev: Abbrev{
			{Name: "disc", Text: "{y:num → real | vec⟨2⟩(real_of_num(0), y) ∧ y(0) ^ 2 + y(1) ^ 2 ≤ b ^ 2}"},
			{Name: "indicator", Text: "λx:num → real. COND(x ∈ «disc», &1, &0)"},
			{Name: "square", Text: "euclidean_box⟨2⟩(λi:num. -b, λi:num. b + &1)"},
			{Name: "angular", Text: "λr:real. " +
				"    lebesgue_integral( " +
				"        λa:real. COND(&0 ≤ a ∧ a ≤ &2 * π, «indicator»(λi:num. r * polar_direction(a, i)), &0))"},
		},
	}, func(arg *Argument, b *Expr[Real], nonneg Fact) {
		plane := arg.TermAs[Set[Fun[Nat, Real]]]("vec_plane")
		sets := arg.TermAs[Set[Set[Fun[Nat, Real]]]]("borel_sets(euclidean_topology(2))")
		lebesgue := arg.Term("product_lebesgue(2)")
		two := arg.TermAs[Nat]("2")
		disc := arg.TermAs[Set[Fun[Nat, Real]]]("«disc»")
		indicator := arg.TermAs[Fun[Fun[Nat, Real], Real]]("«indicator»")
		one := arg.TermAs[Real]("&1")
		volume := arg.TermAs[extended_nonneg_real.ExtendedNonnegReal]("product_lebesgue(2, «disc»)")
		pi := arg.Have(
			"π is positive",
			"&0 < π",
			By(real_trigonometry.PiBounds))

		measure := arg.Have(
			"product Lebesgue measure is a measure on the Borel sets of ℝ²",
			"measure_on(vec_plane, borel_sets(euclidean_topology(2)), product_lebesgue(2))",
			Simp(Fwd(euclidean.VecPlaneDef)),
			By(ProductLebesgueMeasureOn.At(two)))
		sigma := At(measure_space.MeasureSigmaAlgebra.Inst[Fun[Nat, Real]](), plane, sets, lebesgue)
		first := arg.TermAs[Fun[Fun[Nat, Real], Real]]("λy:num → real. y(0)")
		second := arg.TermAs[Fun[Fun[Nat, Real], Real]]("λy:num → real. y(1)")
		radius := arg.TermAs[Fun[Fun[Nat, Real], Real]]("λy:num → real. y(0) * y(0) + y(1) * y(1)")
		coordinates := arg.Have(
			"the two coordinates are measurable on the plane",
			"real_measurable(vec_plane, borel_sets(euclidean_topology(2)), λy:num → real. y(0)) ∧ "+
				"real_measurable(vec_plane, borel_sets(euclidean_topology(2)), λy:num → real. y(1))",
			Simp(Fwd(euclidean.VecPlaneDef)),
			By(
				At(CoordinateMeasurable, two, arg.TermAs[Nat]("0")),
				At(CoordinateMeasurable, two, arg.TermAs[Nat]("1"))))
		borel := arg.Have(
			"the disc is where the measurable y₀² + y₁² is at most b², a Borel set",
			"«disc» ∈ borel_sets(euclidean_topology(2))",
			By(
				arg.Have(
					"where y₀² + y₁² is at most b² is Borel",
					"{y:num → real | y ∈ vec_plane ∧ y(0) * y(0) + y(1) * y(1) ≤ b ^ 2} ∈ "+
						"borel_sets(euclidean_topology(2))",
					By(
						measure,
						sigma,
						coordinates,
						At(measurable_function.RealMeasurableSquare.Inst[Fun[Nat, Real]](), plane, sets, first),
						At(measurable_function.RealMeasurableSquare.Inst[Fun[Nat, Real]](), plane, sets, second),
						At(
							measurable_function.RealMeasurableAdd.Inst[Fun[Nat, Real]](),
							plane,
							sets,
							arg.TermAs[Fun[Fun[Nat, Real], Real]]("λy:num → real. y(0) * y(0)"),
							arg.TermAs[Fun[Fun[Nat, Real], Real]]("λy:num → real. y(1) * y(1)")),
						At(
							measurable_function.RealMeasurableAtMost.Inst[Fun[Nat, Real]](),
							plane,
							sets,
							radius,
							arg.TermAs[Real]("b ^ 2")))),
				arg.Have(
					"and that is the disc",
					"«disc» = {y:num → real | y ∈ vec_plane ∧ y(0) * y(0) + y(1) * y(1) ≤ b ^ 2}",
					Simp(Fwd(set_basic.Extension)),
					BySets(arg.Have(
						"a square is a product with itself",
						"∀y:num → real. y(0) ^ 2 + y(1) ^ 2 ≤ b ^ 2 ⇔ y(0) * y(0) + y(1) * y(1) ≤ b ^ 2",
						arg.ForEach(func(y *Expr[Fun[Nat, Real]]) Action { return ByArith() }))))))
		low := arg.TermAs[Fun[Nat, Real]]("λi:num. -b")
		high := arg.TermAs[Fun[Nat, Real]]("λi:num. b + &1")
		square := arg.Conjuncts(
			GroupPremises(
				arg.Have(
					"the sides of the square [−b, b + 1)² are ordered",
					"∀i:num. i < 2 ⇒ -b ≤ b + &1",
					ByArith(nonneg)),
				At(BoxMeasure, two, low, high)),
			"the square is Borel",
			"and measured by the product of its sides")
		finite := arg.Have(
			"the disc lies in the square, so it has finite measure",
			"product_lebesgue(2, «disc») ≠ extended_infinity",
			By(
				measure,
				borel,
				square[0],
				square[1],
				arg.Have(
					"the disc lies in the square",
					"«disc» ⊆ «square»",
					BySets(
						At(euclidean_topology.BoxDef, two, low, high),
						arg.Have(
							"a coordinate of a point of the disc is at most b in size",
							"∀y:num → real. ∀i:num. y(0) ^ 2 + y(1) ^ 2 ≤ b ^ 2 ∧ i < 2 ⇒ -b ≤ y(i) ∧ y(i) < b + &1",
							Derive(func(c *Argument) {
								c.FixAs[Fun[Nat, Real]]("y")
								c.FixAs[Nat]("i")
								inside := c.Assume()
								bound := c.Have(
									"each square is at most b²",
									"|y(0)| ≤ |b| ∧ |y(1)| ≤ |b|",
									By(
										c.Have(
											"each square is at most the sum of both",
											"y(0) ^ 2 ≤ b ^ 2 ∧ y(1) ^ 2 ≤ b ^ 2",
											ByArith(
												inside,
												real_pow.PowTwoNonneg.At(c.TermAs[Real]("y(0)")),
												real_pow.PowTwoNonneg.At(c.TermAs[Real]("y(1)")))),
										real_pow.AbsLessEqIffPowTwoLessEq.At(c.TermAs[Real]("y(0)"), b),
										real_pow.AbsLessEqIffPowTwoLessEq.At(c.TermAs[Real]("y(1)"), b)))
								c.Cases(c.Term("i = 0"))
								c.When(
									"at the coordinate 0",
									func(d *Argument, first Fact) {
										d.Show(
											"|y₀| ≤ b",
											ByArith(nonneg, first, bound))
									})
								c.Otherwise(
									"at the coordinate 1, the only other one below 2",
									func(d *Argument, other Fact) {
										d.Show(
											"|y₁| ≤ b",
											ByArith(nonneg, inside, other, bound))
									})
							})))),
				At(
					measure_space.MeasureMono.Inst[Fun[Nat, Real]](),
					plane,
					sets,
					lebesgue,
					disc,
					arg.TermAs[Set[Fun[Nat, Real]]]("«square»")),
				arg.Have(
					"the sides are positive",
					"∀i:num. i ∈ {i:num | i < 2} ⇒ &0 ≤ b + &1 - -b",
					ByArith(nonneg)),
				real_product.Nonneg.At(
					arg.TermAs[Set[Nat]]("{i:num | i < 2}"),
					arg.TermAs[Fun[Nat, Real]]("λi:num. b + &1 - -b")),
				extended_nonneg_real.LeOfRealFinite.At(
					volume,
					arg.TermAs[Real]("real_product({i:num | i < 2}, λi:num. b + &1 - -b)"))))
		onCircle := arg.Have(
			"a point at radius r > 0 lies in the disc exactly when r ≤ b",
			"∀r a:real. &0 < r ⇒ «indicator»(λi:num. r * polar_direction(a, i)) = COND(r ≤ b, &1, &0)",
			Derive(func(c *Argument) {
				r := c.FixAs[Real]("r")
				a := c.FixAs[Real]("a")
				positive := c.Assume()
				components := c.Conjuncts(
					c.Have(
						"the direction of angle a is (cos a, sin a)",
						"polar_direction(a, 0) = cos(a) ∧ "+
							"polar_direction(a, 1) = sin(a) ∧ "+
							"(∀i:num. 2 ≤ i ⇒ polar_direction(a, i) = &0)",
						ByArith(PolarDirectionDef)),
					"its first coordinate is cos a",
					"its second is sin a",
					"and the others vanish")
				membership := c.Have(
					"the point lies in ℝ², so it lies in the disc when its squared radius is at most b²",
					"(λi:num. r * polar_direction(a, i)) ∈ «disc» ⇔ "+
						"(r * polar_direction(a, 0)) ^ 2 + (r * polar_direction(a, 1)) ^ 2 ≤ b ^ 2",
					BySets(c.Have(
						"the point lies in ℝ²",
						"vec⟨2⟩(real_of_num(0), λi:num. r * polar_direction(a, i))",
						Unfold(vec_space.VecDef),
						ByArith(components[2]))))
				squared := c.Have(
					"its squared radius is r²",
					"(r * polar_direction(a, 0)) ^ 2 + (r * polar_direction(a, 1)) ^ 2 = r ^ 2",
					ByArith(
						components[0],
						components[1],
						Scaled(c.TermAs[Real]("r ^ 2"), real_trigonometry.SinSquareAddCosSquare.At(a))))
				c.Show(
					"r² ≤ b² exactly when r ≤ b",
					ByArith(nonneg, positive, membership, squared, real_pow.AbsLessEqIffPowTwoLessEq.At(r, b)))
			}))
		angular := arg.Have(
			"at radius r > 0 the angular integral is 2π inside the disc and 0 beyond",
			"∀r:real. &0 < r ⇒ «angular»(r) = COND(r ≤ b, &1, &0) * (&2 * π - &0)",
			Derive(func(c *Argument) {
				r := c.FixAs[Real]("r")
				positive := c.Assume()
				level := c.TermAs[Fun[Real, Real]]("λa:real. COND(r ≤ b, &1, &0)")
				full := c.TermAs[Real]("&2 * π")
				integrand := c.Have(
					"on [0, 2π] the integrand is the indicator of r ≤ b",
					"(λa:real. COND(&0 ≤ a ∧ a ≤ &2 * π, «indicator»(λi:num. r * polar_direction(a, i)), &0)) = "+
						"(λa:real. COND(&0 ≤ a ∧ a ≤ &2 * π, COND(r ≤ b, &1, &0), &0))",
					Funext(),
					c.ForEach(func(a *Expr[Real]) Action { return By(positive, onCircle.At(r, a)) }))
				c.Show(
					"the integrand is constant on [0, 2π], a constant's integral",
					integrand.Rw(),
					By(
						c.Have(
							"2π is not negative",
							"&0 ≤ &2 * π",
							ByArith(pi)),
						lebesgue_riemann.LebesgueIntegralCutOff.At(level, full),
						real_derivative.DerivativeContinuousOn.At(
							level,
							c.TermAs[Fun[Real, Real]]("λx:real. &0"),
							c.TermAs[Set[Real]]("⟦&0, &2 * π⟧")),
						c.Have(
							"a constant has derivative 0",
							"∀x:real. x ∈ ⟦&0, &2 * π⟧ ⇒ real_derivative_at(λa:real. COND(r ≤ b, &1, &0), x, &0)",
							By(real_derivative.DerivativeConst)),
						real_integral.HasIntegralConst.At(
							c.TermAs[Real]("&0"), full, c.TermAs[Real]("COND(r ≤ b, &1, &0)")),
						real_integral.HasIntegralValue.At(
							level,
							c.TermAs[Real]("&0"),
							full,
							c.TermAs[Real]("COND(r ≤ b, &1, &0) * (&2 * π - &0)"))))
			}))
		radial := arg.TermAs[Fun[Real, Real]]("λr:real. &2 * π * r")
		cumulative := arg.TermAs[Fun[Real, Real]]("λr:real. π * r ^ 2")
		polar := arg.Have(
			"in polar coordinates",
			"measure_integral(vec_plane, "+
				"    borel_sets(euclidean_topology(2)), "+
				"    product_lebesgue(2), "+
				"    λx:num → real. «indicator»(x)) = "+
				"lebesgue_integral(λr:real. COND(&0 < r, r * «angular»(r), &0))",
			By(
				arg.Have(
					"the indicator of the disc is integrable",
					"real_integrable(vec_plane, "+
						"    borel_sets(euclidean_topology(2)), "+
						"    product_lebesgue(2), "+
						"    λx:num → real. «indicator»(x))",
					By(
						measure,
						borel,
						finite,
						At(measure_integral.IntegrableIndicator.Inst[Fun[Nat, Real]](), plane, sets, lebesgue, disc, one))),
				PlanePolar.At(indicator)))
		radialIntegrand := arg.Have(
			"the radial integrand is 2πr on [0, b] and 0 elsewhere",
			"(λr:real. COND(&0 < r, r * «angular»(r), &0)) = (λr:real. COND(&0 ≤ r ∧ r ≤ b, &2 * π * r, &0))",
			Funext(),
			Derive(func(c *Argument) {
				r := c.FixAs[Real]("r")
				c.Cases(c.Term("&0 < r"))
				c.When(
					"at r > 0 the angular integral is 2π inside the disc",
					func(d *Argument, positive Fact) {
						d.Show(
							"r · 2π inside, 0 beyond",
							ByArith(positive, angular.At(r)))
					})
				c.Otherwise(
					"at r ≤ 0 both vanish",
					func(d *Argument, nonpositive Fact) {
						d.Show(
							"r is 0 or the condition fails",
							ByArith(nonpositive, nonneg))
					})
			}))
		slope := arg.Have(
			"2πr has derivative 2π",
			"∀x:real. real_derivative_at(λr:real. &2 * π * r, x, &2 * π)",
			arg.ForEach(func(x *Expr[Real]) Action {
				return ByArith(
					real_derivative.DerivativeScale.At(
						arg.TermAs[Fun[Real, Real]]("λr:real. r"),
						x,
						one,
						arg.TermAs[Real]("&2 * π")),
					real_derivative.DerivativeId.At(x))
			}))
		growth := arg.Have(
			"πr² has derivative 2πr",
			"∀x:real. real_derivative_at(λr:real. π * r ^ 2, x, &2 * π * x)",
			Derive(func(c *Argument) {
				x := c.FixAs[Real]("x")
				c.Show(
					"π times the derivative 2x of x²",
					ByArith(
						real_derivative.DerivativeScale.At(
							c.TermAs[Fun[Real, Real]]("λr:real. r ^ 2"),
							x,
							c.TermAs[Real]("&2 * x ^ (2 - 1)"),
							c.TermAs[Real]("π")),
						real_derivative.DerivativePow.At(two, x)))
			}))
		continuous := arg.Have(
			"2πr is continuous on [0, b]",
			"real_continuous_on(⟦&0, b⟧, λr:real. &2 * π * r)",
			By(
				slope,
				real_derivative.DerivativeContinuousOn.At(
					radial, arg.TermAs[Fun[Real, Real]]("λx:real. &2 * π"), arg.TermAs[Set[Real]]("⟦&0, b⟧"))))
		radialIntegral := arg.Have(
			"πr² is an antiderivative of 2πr, so the integral of 2πr over [0, b] is πb²",
			"real_integral(λr:real. &2 * π * r, &0, b) = π * b ^ 2",
			ByArith(
				nonneg,
				continuous,
				growth,
				real_derivative.DerivativeContinuousOn.At(cumulative, radial, arg.TermAs[Set[Real]]("⟦&0, b⟧")),
				real_integral.NewtonLeibnizContinuous.At(cumulative, radial, arg.TermAs[Real]("&0"), b),
				real_integral.HasIntegralValue.At(
					radial, arg.TermAs[Real]("&0"), b, arg.TermAs[Real]("π * b ^ 2 - π * &0 ^ 2"))))
		integral := arg.Have(
			"in polar coordinates the integral of the indicator "+
				"is the integral of 2πr over [0, b], which is πb²",
			"measure_integral(vec_plane, "+
				"    borel_sets(euclidean_topology(2)), "+
				"    product_lebesgue(2), "+
				"    λx:num → real. «indicator»(x)) = "+
				"π * b ^ 2",
			polar.Rw(),
			radialIntegrand.Rw(),
			By(radialIntegral, nonneg, continuous, lebesgue_riemann.LebesgueIntegralCutOff.At(radial, b)))
		arg.Show(
			"the measure of the disc is the integral of its indicator, πb², a finite value",
			ByArith(
				borel,
				finite,
				integral,
				measure,
				At(measure_integral.IntegralIndicator.Inst[Fun[Nat, Real]](), plane, sets, lebesgue, disc, one),
				extended_nonneg_real.OfRealToReal.At(volume)))
	}),
})}

// IntervalDiscBody — the points of ℝ^{s+2t} whose first s coordinates lie in
// the intervals [−α(i), α(i)] and whose t following coordinate pairs lie in
// the discs of radius β(l) form a convex Borel set, symmetric about the
// origin, whose volume is the product of the lengths 2α(i) and the areas
// πβ(l)². Appending one coordinate block at the end joins the body of the
// shorter product with an interval or a disc, so ProductSetMeasure multiplies
// in one factor at a time: first the intervals, by induction on s, then the
// discs, by induction on t. Convexity holds coordinate block by coordinate
// block, and negation keeps every bound.
var IntervalDiscBody = intervalDiscBodyThm{family.Add(registry.ProofEntry{
	Name: "IntervalDiscBody",
	Key:  "prop_87220be976360537",
	Build: family.Sections(Statement{
		Binders: "∀s t:num. ∀α β:(num → real).",
		Hypotheses: []string{
			"∀i:num. i < s ⇒ &0 < α(i)",
			"∀l:num. l < t ⇒ &0 < β(l)",
		},
		Conclusion: "«body»(s, t, α, β) ∈ borel_sets(euclidean_topology(s + 2 * t)) ∧ " +
			"convex(«body»(s, t, α, β)) ∧ " +
			"(∀y:num → real. y ∈ «body»(s, t, α, β) ⇒ (λj:num. -y(j)) ∈ «body»(s, t, α, β)) ∧ " +
			"product_lebesgue(s + 2 * t, «body»(s, t, α, β)) = " +
			"extended_of_real((Π_{i<s} &2 * α(i)) * Π_{l<t} π * β(l) ^ 2)",
		Abbrev: Abbrev{
			{Name: "body", Text: "λs t:num. λα β:(num → real). " +
				"    {y:num → real | " +
				"        vec⟨s + 2 * t⟩(real_of_num(0), y) ∧ " +
				"        (∀i:num. i < s ⇒ |y(i)| ≤ α(i)) ∧ " +
				"        (∀l:num. l < t ⇒ y(s + 2 * l) ^ 2 + y(s + 2 * l + 1) ^ 2 ≤ β(l) ^ 2)}"},
			{Name: "joined", Text: "λn k:num. λA C:set(num → real). " +
				"    {x:num → real | " +
				"        vec⟨n + k⟩(real_of_num(0), x) ∧ " +
				"        (λi:num. COND(i < n, x(i), &0)) ∈ A ∧ " +
				"        (λi:num. x(n + i)) ∈ C}"},
			{Name: "segment", Text: "λa:real. {y:num → real | vec⟨1⟩(real_of_num(0), y) ∧ |y(0)| ≤ a}"},
			{Name: "disc", Text: "λb:real. " +
				"    {y:num → real | vec⟨2⟩(real_of_num(0), y) ∧ y(0) ^ 2 + y(1) ^ 2 ≤ b ^ 2}"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		appendSegment := ctx.Lemma(
			"∀s:num. ∀α β:(num → real). "+
				"    «body»(s + 1, 0, α, β) = «joined»(s, 1, «body»(s, 0, α, β), «segment»(α(s)))",
			func(a *Argument, s *Expr[Nat], α, β *Arrow[Nat, Real]) {
				a.Do(Simp(Fwd(set_basic.Extension)))
				a.FixAs[Fun[Nat, Real]]("y")
				a.Iff()
				a.Forward(
					"a point of the longer box splits into its first s coordinates and its last one",
					func(b *Argument, in Fact) {
						parts := b.Conjuncts(
							in,
							"y lies in ℝ^{s+1}",
							"its first s + 1 coordinates are bounded by α",
							"there are no disc conditions")
						dimension := b.Have(
							"y lies in ℝ^{s+1}",
							"vec⟨s + 1⟩(real_of_num(0), y)",
							ByArith(parts[0]))
						last := b.Have(
							"its last coordinate is a vector of ℝ¹ in the interval of half-width α(s)",
							"(λi:num. y(s + i)) ∈ «segment»(α(s))",
							ByArith(
								parts[1].At(s),
								b.Have(
									"the coordinates of y past the last one vanish",
									"vec⟨1⟩(real_of_num(0), λi:num. y(s + i))",
									Simp(Fwd(vec_space.VecDef)),
									ByArith(dimension, vec_space.VecDef))))
						first := b.Have(
							"its first s coordinates lie in the shorter box",
							"(λi:num. COND(i < s, y(i), &0)) ∈ «body»(s, 0, α, β)",
							ByArith(
								b.Have(
									"the truncation vanishes from the coordinate s on",
									"vec⟨s⟩(real_of_num(0), λi:num. COND(i < s, y(i), &0))",
									Simp(Fwd(vec_space.VecDef)),
									ByArith()),
								b.Have(
									"and keeps the first s bounds",
									"∀i:num. i < s ⇒ |COND(i < s, y(i), &0)| ≤ α(i)",
									Derive(func(c *Argument) {
										i := c.FixAs[Nat]("i")
										below := c.Assume()
										c.Show(
											"below s the truncation is y",
											ByArith(parts[1].At(i), below))
									}))))
						b.Show(
							"so y lies in the joined set",
							BySets(dimension, first, last))
					})
				a.Backward(
					"a point of the joined set satisfies the s + 1 interval bounds",
					func(b *Argument, in Fact) {
						parts := b.Conjuncts(
							in,
							"y lies in ℝ^{s+1}",
							"its first s coordinates lie in the shorter box",
							"its last coordinate lies in the interval")
						first := b.Conjuncts(
							parts[1],
							"the truncation lies in ℝˢ",
							"its coordinates below s are bounded by α",
							"there are no disc conditions")
						last := b.Conjuncts(
							parts[2],
							"the last coordinate is a vector of ℝ¹",
							"bounded by α(s)")
						b.Show(
							"every coordinate below s + 1 is bounded by α",
							ByArith(
								parts[0],
								b.Have(
									"the coordinates below s + 1 are bounded by α",
									"∀i:num. i < s + 1 ⇒ |y(i)| ≤ α(i)",
									Derive(func(c *Argument) {
										i := c.FixAs[Nat]("i")
										below := c.Assume()
										c.Cases(c.Term("i < s"))
										c.When(
											"below s the truncation gives the bound",
											func(d *Argument, inFirst Fact) {
												d.Show(
													"the truncation is y there",
													ByArith(first[1].At(i), inFirst))
											})
										c.Otherwise(
											"the coordinate s is the last one",
											func(d *Argument, atLast Fact) {
												d.Show(
													"bounded by α(s)",
													ByArith(atLast, below, last[1]))
											})
									}))))
					})
			})

		appendDisc := ctx.Lemma(
			"∀s t:num. ∀α β:(num → real). "+
				"    «body»(s, t + 1, α, β) = «joined»(s + 2 * t, 2, «body»(s, t, α, β), «disc»(β(t)))",
			func(a *Argument, s, t *Expr[Nat], α, β *Arrow[Nat, Real]) {
				a.Do(Simp(Fwd(set_basic.Extension)))
				a.FixAs[Fun[Nat, Real]]("y")
				a.Iff()
				a.Forward(
					"a point of the longer body splits into a point of the shorter body and a point of the last disc",
					func(b *Argument, in Fact) {
						parts := b.Conjuncts(
							in,
							"y lies in ℝ^{s+2(t+1)}",
							"its first s coordinates are bounded by α",
							"its t + 1 coordinate pairs lie in the discs")
						dimension := b.Have(
							"s + 2(t + 1) is s + 2t + 2",
							"vec⟨s + 2 * t + 2⟩(real_of_num(0), y)",
							ByArith(parts[0]))
						vanish := b.Unfolded(dimension, vec_space.VecDef)
						last := b.Have(
							"its last coordinate pair is a vector of ℝ² in the disc of radius β(t)",
							"(λi:num. y(s + 2 * t + i)) ∈ «disc»(β(t))",
							ByArith(
								parts[2].At(t),
								b.Have(
									"the coordinates of y past the last pair vanish",
									"vec⟨2⟩(real_of_num(0), λi:num. y(s + 2 * t + i))",
									Simp(Fwd(vec_space.VecDef)),
									Derive(func(c *Argument) {
										c.FixAs[Nat]("i")
										far := c.Assume()
										c.Show(
											"s + 2t + i lies past s + 2t + 2",
											ByArith(far, vanish.At(c.TermAs[Nat]("s + 2 * t + i"))))
									}))))
						first := b.Have(
							"its first s + 2t coordinates lie in the shorter body",
							"(λi:num. COND(i < s + 2 * t, y(i), &0)) ∈ «body»(s, t, α, β)",
							BySets(
								b.Have(
									"the truncation vanishes from the coordinate s + 2t on",
									"vec⟨s + 2 * t⟩(real_of_num(0), λi:num. COND(i < s + 2 * t, y(i), &0))",
									Simp(Fwd(vec_space.VecDef)),
									ByArith()),
								b.Have(
									"it keeps the first s bounds",
									"∀i:num. i < s ⇒ |COND(i < s + 2 * t, y(i), &0)| ≤ α(i)",
									Derive(func(c *Argument) {
										i := c.FixAs[Nat]("i")
										below := c.Assume()
										c.Show(
											"below s the truncation is y",
											ByArith(parts[1].At(i), below))
									})),
								b.Have(
									"and the first t pairs",
									Statement{
										Binders:    "∀l:num.",
										Hypotheses: []string{"l < t"},
										Conclusion: "COND(s + 2 * l < s + 2 * t, y(s + 2 * l), &0) ^ 2 + " +
											"COND(s + 2 * l + 1 < s + 2 * t, y(s + 2 * l + 1), &0) ^ 2 ≤ " +
											"β(l) ^ 2",
									},
									Derive(func(c *Argument) {
										l := c.FixAs[Nat]("l")
										below := c.Assume()
										c.Show(
											"both coordinates of the pair l lie below s + 2t",
											ByArith(parts[2].At(l), below))
									}))))
						b.Show(
							"so y lies in the joined set",
							BySets(dimension, first, last))
					})
				a.Backward(
					"a point of the joined set satisfies the t + 1 disc bounds",
					func(b *Argument, in Fact) {
						parts := b.Conjuncts(
							in,
							"y lies in ℝ^{s+2t+2}",
							"its first s + 2t coordinates lie in the shorter body",
							"its last pair lies in the disc of radius β(t)")
						first := b.Conjuncts(
							parts[1],
							"the truncation lies in ℝ^{s+2t}",
							"its coordinates below s are bounded by α",
							"its first t pairs lie in the discs")
						last := b.Conjuncts(
							parts[2],
							"the last pair is a vector of ℝ²",
							"within β(t)")
						b.Show(
							"y satisfies every bound of the longer body",
							BySets(
								b.Have(
									"y lies in ℝ^{s+2(t+1)}",
									"vec⟨s + 2 * (t + 1)⟩(real_of_num(0), y)",
									ByArith(parts[0])),
								b.Have(
									"the coordinates below s are bounded by α",
									"∀i:num. i < s ⇒ |y(i)| ≤ α(i)",
									Derive(func(c *Argument) {
										i := c.FixAs[Nat]("i")
										below := c.Assume()
										c.Show(
											"the truncation is y there",
											ByArith(first[1].At(i), below))
									})),
								b.Have(
									"the t + 1 pairs lie in their discs",
									"∀l:num. l < t + 1 ⇒ y(s + 2 * l) ^ 2 + y(s + 2 * l + 1) ^ 2 ≤ β(l) ^ 2",
									Derive(func(c *Argument) {
										l := c.FixAs[Nat]("l")
										below := c.Assume()
										c.Cases(c.Term("l < t"))
										c.When(
											"one of the first t pairs, which the truncation keeps",
											func(d *Argument, inFirst Fact) {
												d.Show(
													"the truncation is y there",
													ByArith(first[2].At(l), inFirst))
											})
										c.Otherwise(
											"the last pair",
											func(d *Argument, atLast Fact) {
												d.Show(
													"within β(t)",
													ByArith(atLast, below, last[1]))
											})
									}))))
					})
			})

		intervals := ctx.Lemma(Statement{
			Binders:    "∀s:num. ∀α β:(num → real).",
			Hypotheses: []string{"∀i:num. i < s ⇒ &0 < α(i)"},
			Conclusion: "«body»(s, 0, α, β) ∈ borel_sets(euclidean_topology(s)) ∧ " +
				"product_lebesgue(s, «body»(s, 0, α, β)) = extended_of_real(Π_{i<s} &2 * α(i))",
		}, func(a *Argument, s *Expr[Nat], α, β *Arrow[Nat, Real]) {
			a.Induct(s)
			a.Base(
				"with no coordinates the body is the box with no sides, and both products are empty",
				func(b *Argument) {
					lower := b.TermAs[Fun[Nat, Real]]("λi:num. -α(i)")
					b.Show(
						"the empty box has measure 1",
						By(
							b.Have(
								"the body with no coordinates is the box [−α, α) with no sides",
								"«body»(0, 0, α, β) = euclidean_box⟨0⟩(λi:num. -α(i), α)",
								Simp(Fwd(set_basic.Extension), Fwd(euclidean_topology.BoxDef)),
								ByArith()),
							b.Have(
								"a box with no sides is ordered",
								"∀i:num. i < 0 ⇒ -α(i) ≤ α(i)",
								ByArith()),
							At(BoxMeasure, b.TermAs[Nat]("0"), lower, α),
							real_product.BelowClauses.At(b.TermAs[Fun[Nat, Real]]("λi:num. &2 * α(i)")),
							real_product.BelowClauses.At(b.TermAs[Fun[Nat, Real]]("λi:num. α(i) - -α(i)"))))
				})
			a.Step(
				"one more interval at the end multiplies the volume by its length 2α(s)",
				func(b *Argument, ih Fact) {
					positive := b.Assume()
					shorter := b.Have(
						"the box of the first s intervals is Borel, of volume Π_{i<s} 2α(i)",
						"«body»(s, 0, α, β) ∈ borel_sets(euclidean_topology(s)) ∧ "+
							"product_lebesgue(s, «body»(s, 0, α, β)) = extended_of_real(Π_{i<s} &2 * α(i))",
						By(
							ih,
							b.Have(
								"the first s half-widths are positive",
								"∀i:num. i < s ⇒ &0 < α(i)",
								Derive(func(c *Argument) {
									i := c.FixAs[Nat]("i")
									below := c.Assume()
									c.Show(
										"i lies below s + 1",
										ByArith(positive.At(i), below))
								}))))
					segment := b.Have(
						"the interval of half-width α(s) is Borel, of length 2α(s)",
						"«segment»(α(s)) ∈ borel_sets(euclidean_topology(1)) ∧ "+
							"product_lebesgue(1, «segment»(α(s))) = extended_of_real(&2 * α(s))",
						ByArith(positive.At(s), IntervalMeasure.At(α.Apply(s))))
					joined := b.Have(
						"the box joined with the interval is Borel, of volume the product",
						"«joined»(s, 1, «body»(s, 0, α, β), «segment»(α(s))) ∈ borel_sets(euclidean_topology(s + 1)) ∧ "+
							"product_lebesgue(s + 1, «joined»(s, 1, «body»(s, 0, α, β), «segment»(α(s)))) = "+
							"product_lebesgue(s, «body»(s, 0, α, β)) * product_lebesgue(1, «segment»(α(s)))",
						By(
							shorter,
							segment,
							b.Have(
								"both volumes are finite",
								"product_lebesgue(s, «body»(s, 0, α, β)) ≠ extended_infinity ∧ "+
									"product_lebesgue(1, «segment»(α(s))) ≠ extended_infinity",
								By(shorter, segment, extended_nonneg_real.OfRealNotInfinity)),
							ProductSetMeasure.At(
								s,
								b.TermAs[Nat]("1"),
								b.TermAs[Set[Fun[Nat, Real]]]("«body»(s, 0, α, β)"),
								b.TermAs[Set[Fun[Nat, Real]]]("«segment»(α(s))"))))
					prefix := b.TermAs[Real]("Π_{i<s} &2 * α(i)")
					length := b.TermAs[Real]("&2 * α(s)")
					b.Show(
						"the longer box is that joined set, and its volume multiplies in 2α(s)",
						ByArith(
							positive.At(s),
							shorter,
							segment,
							joined,
							At(appendSegment, s, α, β),
							real_product.BelowClauses.At(b.TermAs[Fun[Nat, Real]]("λi:num. &2 * α(i)")),
							extended_nonneg_real.MulComm.At(
								b.TermAs[extended_nonneg_real.ExtendedNonnegReal]("extended_of_real(Π_{i<s} &2 * α(i))"),
								b.TermAs[extended_nonneg_real.ExtendedNonnegReal]("extended_of_real(&2 * α(s))")),
							extended_nonneg_real.OfRealMul.At(length, prefix)))
				})
		})

		volume := ctx.Lemma(Statement{
			Binders: "∀s t:num. ∀α β:(num → real).",
			Hypotheses: []string{
				"∀i:num. i < s ⇒ &0 < α(i)",
				"∀l:num. l < t ⇒ &0 < β(l)",
			},
			Conclusion: "«body»(s, t, α, β) ∈ borel_sets(euclidean_topology(s + 2 * t)) ∧ " +
				"product_lebesgue(s + 2 * t, «body»(s, t, α, β)) = " +
				"extended_of_real((Π_{i<s} &2 * α(i)) * Π_{l<t} π * β(l) ^ 2)",
		}, func(a *Argument, s, t *Expr[Nat], α, β *Arrow[Nat, Real]) {
			areas := a.TermAs[Fun[Nat, Real]]("λl:num. π * β(l) ^ 2")
			a.Induct(t)
			a.Base(
				"with no discs the body is the box of intervals",
				func(b *Argument) {
					b.Show(
						"the empty product of areas is 1",
						ByArith(b.Assume(), At(intervals, s, α, β), real_product.BelowClauses.At(areas)))
				})
			a.Step(
				"one more disc at the end multiplies the volume by its area πβ(t)²",
				func(b *Argument, ih Fact) {
					positive := b.Conjuncts(
						b.Assume(),
						"the half-widths are positive",
						"the first t + 1 radii are positive")
					shorter := b.Have(
						"the body with t discs is Borel, of the volume of the hypothesis",
						"«body»(s, t, α, β) ∈ borel_sets(euclidean_topology(s + 2 * t)) ∧ "+
							"product_lebesgue(s + 2 * t, «body»(s, t, α, β)) = "+
							"extended_of_real((Π_{i<s} &2 * α(i)) * Π_{l<t} π * β(l) ^ 2)",
						By(
							ih,
							positive[0],
							b.Have(
								"the first t radii are positive",
								"∀l:num. l < t ⇒ &0 < β(l)",
								Derive(func(c *Argument) {
									l := c.FixAs[Nat]("l")
									below := c.Assume()
									c.Show(
										"l lies below t + 1",
										ByArith(positive[1].At(l), below))
								}))))
					disc := b.Have(
						"the disc of radius β(t) is Borel, of area πβ(t)²",
						"«disc»(β(t)) ∈ borel_sets(euclidean_topology(2)) ∧ "+
							"product_lebesgue(2, «disc»(β(t))) = extended_of_real(π * β(t) ^ 2)",
						ByArith(positive[1].At(t), DiscMeasure.At(β.Apply(t))))
					joined := b.Have(
						"the body joined with the disc is Borel, of volume the product",
						"«joined»(s + 2 * t, 2, «body»(s, t, α, β), «disc»(β(t))) ∈ "+
							"borel_sets(euclidean_topology(s + 2 * t + 2)) ∧ "+
							"product_lebesgue(s + 2 * t + 2, «joined»(s + 2 * t, 2, «body»(s, t, α, β), «disc»(β(t)))) = "+
							"product_lebesgue(s + 2 * t, «body»(s, t, α, β)) * product_lebesgue(2, «disc»(β(t)))",
						By(
							shorter,
							disc,
							b.Have(
								"both volumes are finite",
								"product_lebesgue(s + 2 * t, «body»(s, t, α, β)) ≠ extended_infinity ∧ "+
									"product_lebesgue(2, «disc»(β(t))) ≠ extended_infinity",
								By(shorter, disc, extended_nonneg_real.OfRealNotInfinity)),
							ProductSetMeasure.At(
								b.TermAs[Nat]("s + 2 * t"),
								b.TermAs[Nat]("2"),
								b.TermAs[Set[Fun[Nat, Real]]]("«body»(s, t, α, β)"),
								b.TermAs[Set[Fun[Nat, Real]]]("«disc»(β(t))"))))
					prefix := b.TermAs[Real]("(Π_{i<s} &2 * α(i)) * Π_{l<t} π * β(l) ^ 2")
					area := b.TermAs[Real]("π * β(t) ^ 2")
					b.Show(
						"the longer body is that joined set, of dimension s + 2t + 2, and its volume multiplies in πβ(t)²",
						ByArith(
							shorter,
							disc,
							joined,
							At(appendDisc, s, t, α, β),
							b.Have(
								"s + 2(t + 1) is s + 2t + 2",
								"s + 2 * suc(t) = s + 2 * t + 2",
								ByArith()),
							b.Have(
								"the areas up to t + 1 multiply to πβ(t)² times those up to t",
								"π * β(t) ^ 2 * ((Π_{i<s} &2 * α(i)) * Π_{l<t} π * β(l) ^ 2) = "+
									"(Π_{i<s} &2 * α(i)) * Π_{l<suc(t)} π * β(l) ^ 2",
								ByArith(Scaled(
									b.TermAs[Real]("Π_{i<s} &2 * α(i)"),
									b.Have(
										"one more factor at the top of the range",
										"Π_{l<suc(t)} π * β(l) ^ 2 = (Π_{l<t} π * β(l) ^ 2) * (π * β(t) ^ 2)",
										By(real_product.BelowClauses.At(areas)))))),
							b.Have(
								"the area is not negative",
								"&0 ≤ π * β(t) ^ 2",
								ByArith(real_trigonometry.PiBounds)),
							extended_nonneg_real.MulComm.At(
								b.TermAs[extended_nonneg_real.ExtendedNonnegReal](
									"extended_of_real((Π_{i<s} &2 * α(i)) * Π_{l<t} π * β(l) ^ 2)"),
								b.TermAs[extended_nonneg_real.ExtendedNonnegReal]("extended_of_real(π * β(t) ^ 2)")),
							extended_nonneg_real.OfRealMul.At(area, prefix)))
				})
		})

		intervalConvex := ctx.Lemma(Statement{
			Binders: "∀u v c d r:real.",
			Hypotheses: []string{
				"|u| ≤ r",
				"|v| ≤ r",
				"&0 ≤ c",
				"&0 ≤ d",
				"c + d = &1",
			},
			Conclusion: "|c * u + d * v| ≤ r",
		}, func(a *Argument, u, v, c, d, r *Expr[Real], uBound, vBound, cPos, dPos, sum Fact) {
			a.Show(
				"|cu + dv| ≤ c|u| + d|v| ≤ (c + d)r",
				ByArith(
					uBound,
					vBound,
					cPos,
					dPos,
					Scaled(r, sum),
					real_sgn_abs.AbsTriangle.At(a.TermAs[Real]("c * u"), a.TermAs[Real]("d * v")),
					real_sgn_abs.AbsMul.At(c, u),
					real_sgn_abs.AbsMul.At(d, v),
					real_order_ring.LessEqMulLeft.At(c, a.TermAs[Real]("|u|"), r),
					real_order_ring.LessEqMulLeft.At(d, a.TermAs[Real]("|v|"), r)))
		})

		discConvex := ctx.Lemma(Statement{
			Binders: "∀u₁ u₂ v₁ v₂ c d r:real.",
			Hypotheses: []string{
				"u₁ ^ 2 + u₂ ^ 2 ≤ r ^ 2",
				"v₁ ^ 2 + v₂ ^ 2 ≤ r ^ 2",
				"&0 ≤ c",
				"&0 ≤ d",
				"c + d = &1",
			},
			Conclusion: "(c * u₁ + d * v₁) ^ 2 + (c * u₂ + d * v₂) ^ 2 ≤ r ^ 2",
		}, func(
			a *Argument,
			u1, u2, v1, v2, c, d, r *Expr[Real],
			uBound, vBound, cPos, dPos, sum Fact,
		) {
			a.Show(
				"(cu + dv)² is cu² + dv² less cd(u − v)², at most cr² + dr² = r²",
				ByArith(
					uBound,
					vBound,
					cPos,
					dPos,
					a.Have(
						"d is 1 − c",
						"d = &1 - c",
						ByArith(sum)),
					a.Have(
						"cd(u − v)² is not negative in either coordinate",
						"&0 ≤ c * d * (u₁ - v₁) ^ 2 ∧ &0 ≤ c * d * (u₂ - v₂) ^ 2",
						ByArith(cPos, dPos)),
					real_order_ring.LessEqMulLeft.At(c, a.TermAs[Real]("u₁ ^ 2 + u₂ ^ 2"), a.TermAs[Real]("r ^ 2")),
					real_order_ring.LessEqMulLeft.At(d, a.TermAs[Real]("v₁ ^ 2 + v₂ ^ 2"), a.TermAs[Real]("r ^ 2"))))
		})

		convexBody := ctx.Lemma(
			"∀s t:num. ∀α β:(num → real). convex(«body»(s, t, α, β))",
			func(a *Argument, s, t *Expr[Nat], α, β *Arrow[Nat, Real]) {
				a.Do(Unfold(convex.ConvexDef))
				a.FixAs[Fun[Nat, Real]]("x")
				a.FixAs[Fun[Nat, Real]]("y")
				c := a.FixAs[Real]("c")
				d := a.FixAs[Real]("d")
				given := a.Conjuncts(
					a.Assume(),
					"x lies in the body",
					"so does y",
					"c is not negative",
					"nor is d",
					"c + d = 1")
				xParts := a.Conjuncts(
					given[0],
					"x lies in ℝ^{s+2t}",
					"its first s coordinates are bounded by α",
					"its coordinate pairs lie in the discs")
				yParts := a.Conjuncts(
					given[1],
					"y lies in ℝ^{s+2t}",
					"its first s coordinates are bounded by α",
					"its coordinate pairs lie in the discs")
				xVanish := a.Unfolded(xParts[0], vec_space.VecDef)
				yVanish := a.Unfolded(yParts[0], vec_space.VecDef)
				a.Do(Simp(Fwd(vec_space.VecAddDef), Fwd(vec_space.VecScalarMulDef)))
				a.Show(
					"cx + dy satisfies each bound coordinate block by coordinate block",
					BySets(
						a.Have(
							"cx + dy vanishes from the coordinate s + 2t on",
							"vec⟨s + 2 * t⟩(real_of_num(0), λi:num. c * x(i) + d * y(i))",
							Simp(Fwd(vec_space.VecDef)),
							Derive(func(b *Argument) {
								i := b.FixAs[Nat]("i")
								far := b.Assume()
								b.Show(
									"x and y vanish there",
									ByArith(far, xVanish.At(i), yVanish.At(i)))
							})),
						a.Have(
							"each of its first s coordinates is a convex combination in an interval",
							"∀i:num. i < s ⇒ |c * x(i) + d * y(i)| ≤ α(i)",
							Derive(func(b *Argument) {
								i := b.FixAs[Nat]("i")
								below := b.Assume()
								b.Show(
									"the interval of half-width α(i) is convex",
									By(
										below,
										xParts[1].At(i),
										yParts[1].At(i),
										given[2],
										given[3],
										given[4],
										At(intervalConvex, b.TermAs[Real]("x(i)"), b.TermAs[Real]("y(i)"), c, d, α.Apply(i))))
							})),
						a.Have(
							"each of its coordinate pairs is a convex combination in a disc",
							Statement{
								Binders:    "∀l:num.",
								Hypotheses: []string{"l < t"},
								Conclusion: "(c * x(s + 2 * l) + d * y(s + 2 * l)) ^ 2 + " +
									"(c * x(s + 2 * l + 1) + d * y(s + 2 * l + 1)) ^ 2 ≤ " +
									"β(l) ^ 2",
							},
							Derive(func(b *Argument) {
								l := b.FixAs[Nat]("l")
								below := b.Assume()
								b.Show(
									"the disc of radius β(l) is convex",
									By(
										below,
										xParts[2].At(l),
										yParts[2].At(l),
										given[2],
										given[3],
										given[4],
										At(
											discConvex,
											b.TermAs[Real]("x(s + 2 * l)"),
											b.TermAs[Real]("x(s + 2 * l + 1)"),
											b.TermAs[Real]("y(s + 2 * l)"),
											b.TermAs[Real]("y(s + 2 * l + 1)"),
											c,
											d,
											β.Apply(l))))
							}))))
			})

		return ctx.Theorem(headline, func(
			a *Argument,
			s, t *Expr[Nat],
			α, β *Arrow[Nat, Real],
			halfWidths, radii Fact,
		) {
			symmetric := a.Have(
				"the body is symmetric about the origin",
				"∀y:num → real. y ∈ «body»(s, t, α, β) ⇒ (λj:num. -y(j)) ∈ «body»(s, t, α, β)",
				Derive(func(b *Argument) {
					b.FixAs[Fun[Nat, Real]]("y")
					parts := b.Conjuncts(
						b.Assume(),
						"y lies in ℝ^{s+2t}",
						"its first s coordinates are bounded by α",
						"its coordinate pairs lie in the discs")
					b.Show(
						"negation keeps every bound",
						BySets(
							b.Have(
								"−y vanishes where y does",
								"vec⟨s + 2 * t⟩(real_of_num(0), λj:num. -y(j))",
								Simp(Fwd(vec_space.VecDef)),
								ByArith(b.Unfolded(parts[0], vec_space.VecDef))),
							b.Have(
								"negation keeps absolute values",
								"∀i:num. i < s ⇒ |-y(i)| ≤ α(i)",
								ByArith(parts[1])),
							b.Have(
								"and squares",
								"∀l:num. l < t ⇒ (-y(s + 2 * l)) ^ 2 + (-y(s + 2 * l + 1)) ^ 2 ≤ β(l) ^ 2",
								ByArith(parts[2]))))
				}))
			a.Show(
				"the volume by the two inductions, convexity block by block, and symmetry",
				By(halfWidths, radii, symmetric, At(volume, s, t, α, β), At(convexBody, s, t, α, β)))
		})
	}),
})}
