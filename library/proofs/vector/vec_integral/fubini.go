// fubini.go — the integral over ℝⁿ⁺ᵐ as an integral over ℝᵐ of integrals
// over ℝⁿ: in the definition's own order for every integrand
// (IntegralSplit), and in the other order for a continuous function of rapid
// decay (Fubini), the plane's case read from the measure-theoretic Fubini
// (FubiniPlane); and the changes of variables built on it: the integral of
// a function of rapid decay is unchanged by a permutation of the coordinates
// and by a translation, and a linear change of variables multiplies it by
// the absolute value of the determinant.

package vec_integral

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/measure/integral_convergence"
	"github.com/euc-ai/xugo/library/proofs/measure/measurable_function"
	"github.com/euc-ai/xugo/library/proofs/measure/measure_integral"
	"github.com/euc-ai/xugo/library/proofs/measure/nonneg_integral"
	"github.com/euc-ai/xugo/library/proofs/measure/product_measure"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/real/extended_nonneg_real"
	"github.com/euc-ai/xugo/library/proofs/real/lebesgue_integral"
	"github.com/euc-ai/xugo/library/proofs/real/lebesgue_measure"
	"github.com/euc-ai/xugo/library/proofs/real/lebesgue_riemann"
	"github.com/euc-ai/xugo/library/proofs/real/real_continuous"
	"github.com/euc-ai/xugo/library/proofs/real/real_integral"
	"github.com/euc-ai/xugo/library/proofs/real/real_topology"
	"github.com/euc-ai/xugo/library/proofs/real/real_trigonometry"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/measurable_space"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/sigma_algebra"
	"github.com/euc-ai/xugo/library/proofs/topology/continuous"
	"github.com/euc-ai/xugo/library/proofs/vector/determinant"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean_topology"
	"github.com/euc-ai/xugo/library/proofs/vector/matrix"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
)

// JoinAppend — appending t at coordinate n + m to x joined to y is joining
// x to y with t appended at coordinate m. Below n both read x; from n on, i
// is n + m exactly when i − n is m.
var JoinAppend = joinAppendThm{family.Add(registry.ProofEntry{
	Name: "JoinAppend",
	Key:  "prop_6b11b9273c7c85a2",
	Build: family.Theorem(
		"∀n m:num. ∀x y:(num → real). ∀t:real. ∀i:num. "+
			"    COND(i = n + m, t, «join»(x, y, i)) = «join»(x, λj:num. COND(j = m, t, y(j)), i)",
		func(a *Argument, n, m *Expr[Nat], x, y *Expr[Fun[Nat, Real]], t *Expr[Real], i *Expr[Nat]) {
			a.Cases(a.Term("i < n"))
			a.When(
				"below n both read x, i lying below n + m",
				func(b *Argument, below Fact) {
					b.Show(
						"both are x(i)",
						ByArith(below))
				})
			a.Otherwise(
				"from n on, i is n + m exactly when i − n is m",
				func(b *Argument, past Fact) {
					b.Show(
						"both are t there and y(i − n) elsewhere",
						ByArith(past))
				})
		}),
})}

// IntegralSplit — the integral over ℝⁿ⁺ᵐ is the integral over the last m
// coordinates of the integral over the first n. By induction on m, for
// every integrand at once. Over ℝⁿ⁺⁰ the outer integral is the value at
// the zero vector, and «join»(x, 0) is x at every n-vector, x vanishing
// from n on (IntegralCongruence). Over ℝⁿ⁺ᵐ⁺¹ both sides integrate over the
// last coordinate t outermost: appending t at coordinate n + m to
// «join»(x, y) is joining x to y with t appended at coordinate m
// (JoinAppend), so the hypothesis at the slice equates the two integrands at
// every t.
var IntegralSplit = integralSplitThm{family.Add(registry.ProofEntry{
	Name: "IntegralSplit",
	Key:  "prop_e60d7c1e936b9ca7",
	Reading: "Unconditional: it is the definition's own order " +
		"of integration, the last coordinates outermost, grouped.",
	Build: family.Theorem(Statement{
		Binders: "∀n m:num. ∀g:((num → real) → real).",
		Conclusion: "vec_integral⟨n + m⟩(g) = " +
			"vec_integral⟨m⟩(λy:(num → real). vec_integral⟨n⟩(λx:(num → real). g(«join»(x, y))))",
	}, func(a *Argument, n, m *Expr[Nat]) {
		// g stays inside the property: the step reads the hypothesis at a
		// slice of g.
		a.Induct(m)
		a.Base(
			"over ℝⁿ⁺⁰ the right side integrates over ℝⁿ the values of g at «join»(x, 0)",
			func(b *Argument) {
				b.FixAs[Fun[Fun[Nat, Real], Real]]("g")
				agree := b.Have(
					"g agrees with x ↦ g(«join»(x, 0)) at every n-vector",
					"∀x:(num → real). vec⟨n⟩(x) ⇒ g(x) = g(«join»(x, vec_zero))",
					Derive(func(c *Argument) {
						c.VecFixAs[Real, DimN]("x")
						vanishes := c.Unfolded(c.Assume(), vec_space.VecDef)
						itself := c.Have(
							"joined to the zero vector, x is itself",
							"«join»(x, vec_zero) = x",
							Funext(),
							Derive(func(d *Argument) {
								i := d.FixAs[Nat]("i")
								d.Cases(d.Term("i < n"))
								d.When(
									"below n the join reads x",
									func(e *Argument, below Fact) {
										e.Show(
											"its coordinate i is x(i)",
											By(below))
									})
								d.Otherwise(
									"from n on both vanish",
									func(e *Argument, past Fact) {
										e.Show(
											"the zero vector's coordinate and x(i) are both 0",
											ByArith(past, vanishes.At(i), vec_space.VecZeroDef))
									})
							}))
						c.Show(
							"so g takes one value at both",
							By(itself))
					}))
				b.Show(
					"the integral over ℝ⁰ is the value at the zero vector, and the two integrals over ℝⁿ agree",
					Simp(Fwd(nat_arith.AddZero), Fwd(VecIntegralDef)),
					By(agree, IntegralCongruence))
			})
		a.Step(
			"over ℝⁿ⁺ᵐ⁺¹ both sides integrate over the last coordinate t outermost",
			func(b *Argument, ih Fact) {
				b.Show(
					"the hypothesis at the slice of g at t, read through JoinAppend, is the right side's integrand",
					Simp(Fwd(nat_arith.AddSuc), Fwd(VecIntegralDef), Fwd(ih), Fwd(JoinAppend)),
					TrivialNormalized())
			})
	}),
})}

// FubiniPlane — Fubini on the plane for the line's Lebesgue integral: a
// function of two real variables, Lebesgue measurable in the first and
// continuous in the second, bounded by C/((1 + s²)(1 + t²)), has the same
// iterated Lebesgue integral in either order. Such a function is measurable
// on the plane (product_measure.CaratheodoryFunctionMeasurable), which asks
// the half-open intervals ⟦a, b) of the line to be measurable: they are the
// cells of the partitions on which it approximates F in its continuous
// variable. By Tonelli the integral of |F| over the plane is the iterated
// one, at most C·π², 1/(1 + t²) having integral π; so F is integrable
// there, and both iterated integrals are its integral over the plane.
var FubiniPlane = fubiniPlaneThm{family.Add(registry.ProofEntry{
	Name: "FubiniPlane",
	Key:  "prop_d1744f55da9ad447",
	Build: family.Theorem(Statement{
		Binders: "∀F:(real → real → real). ∀C:real.",
		Hypotheses: []string{
			"∀t:real. real_measurable(𝕌, «lebesgueSets», λs:real. F(s, t))",
			"∀s:real. real_continuous_on(𝕌, λt:real. F(s, t))",
			"∀s t:real. (&1 + s ^ 2) * (&1 + t ^ 2) * |F(s, t)| ≤ C",
		},
		Conclusion: "lebesgue_integral(λs:real. lebesgue_integral(λt:real. F(s, t))) = " +
			"lebesgue_integral(λt:real. lebesgue_integral(λs:real. F(s, t)))",
		Abbrev: Abbrev{
			{Name: "inverseWeight", Text: "λt:real. &1 / (&1 + t ^ 2)"},
			{Name: "plane", Text: "product_sigma(𝕌, «lebesgueSets», 𝕌, «lebesgueSets»)"},
			{Name: "area", Text: "product_measure(𝕌, " +
				"    «lebesgueSets», " +
				"    lebesgue_outer_measure, " +
				"    lebesgue_outer_measure)"},
			{Name: "inner", Text: "λs:real. " +
				"    nonneg_integral(𝕌, " +
				"        «lebesgueSets», " +
				"        lebesgue_outer_measure, " +
				"        λt:real. extended_of_real(|F(s, t)|))"},
			{Name: "iterated", Text: "nonneg_integral(𝕌, «lebesgueSets», lebesgue_outer_measure, «inner»)"},
		},
	}, func(
		a *Argument,
		F *Arrow2[Real, Real, Real],
		C *Expr[Real],
		sections, continuousInT, decay Fact,
	) {
		line := a.TermAs[Set[Real]]("𝕌")
		sets := a.TermAs[Set[Set[Real]]]("«lebesgueSets»")
		lebesgue := a.TermAs[Fun[Set[Real], extended_nonneg_real.ExtendedNonnegReal]](
			"lebesgue_outer_measure")
		plane := a.TermAs[Set[Prod[Real, Real]]]("set_cross(𝕌, 𝕌)")
		planeSets := a.TermAs[Set[Set[Prod[Real, Real]]]]("«plane»")
		onPlane := a.TermAs[Fun[Prod[Real, Real], Real]]("λp:prod(real, real). F(fst(p), snd(p))")

		intervals := a.Have(
			"every half-open interval is Lebesgue measurable, as the meet of two half-lines",
			"∀a b:real. {t:real | a ≤ t ∧ t < b} ∈ «lebesgueSets»",
			Derive(func(b *Argument) {
				lower := b.FixAs[Real]("a")
				upper := b.FixAs[Real]("b")
				meet := b.Have(
					"⟦a, b) is the half-line from a cut by the half-line below b",
					"{t:real | a ≤ t ∧ t < b} = {x:real | a ≤ x} ∩ {x:real | x < b}",
					BySets())
				b.Do(meet.Rw())
				b.Show(
					"the Lebesgue sets are closed under intersection",
					By(
						lebesgue_measure.LebesgueSigmaAlgebra,
						sigma_algebra.SigmaFiniteOperations.At(line, sets),
						lebesgue_measure.MeasurableAtLeast.At(lower),
						lebesgue_measure.MeasurableBelow.At(upper)))
			}))
		measurable := a.Have(
			"so F, measurable in s and continuous in t, is measurable on the plane",
			"real_measurable(set_cross(𝕌, 𝕌), «plane», λp:prod(real, real). F(fst(p), snd(p)))",
			By(
				intervals,
				continuousInT,
				sections,
				lebesgue_measure.LebesgueSigmaAlgebra,
				product_measure.CaratheodoryFunctionMeasurable.At(line, sets, sets, F)))
		nonnegative := a.Have(
			"C is not negative, bounding |F(0, 0)|",
			"&0 ≤ C",
			ByArith(decay.At(a.TermAs[Real]("&0"), a.TermAs[Real]("&0"))))
		scaled := a.Have(
			"a nonnegative multiple c·w of the weight has nonnegative integral c·π",
			Statement{
				Binders:    "∀c:real.",
				Hypotheses: []string{"&0 ≤ c"},
				Conclusion: "nonneg_integral(𝕌, " +
					"    «lebesgueSets», " +
					"    lebesgue_outer_measure, " +
					"    λy:real. extended_of_real(c * «inverseWeight»(y))) = " +
					"extended_of_real(c * π)",
			},
			Derive(func(b *Argument) {
				c := b.FixAs[Real]("c")
				cNonnegative := b.Assume()
				positive := b.Have(
					"c·w is not negative",
					"∀y:real. &0 ≤ c * «inverseWeight»(y)",
					b.ForEach(func(y *Expr[Real]) Action { return ByArith(cNonnegative) }))
				b.Show(
					"c·w is integrable with integral c·π (ArctanIntegralScale), its nonnegative integral",
					By(
						positive,
						lebesgue_riemann.ArctanIntegralScale.At(c),
						measure_integral.IntegralNonnegEmbedding.At(
							line, sets, lebesgue, b.TermAs[Fun[Real, Real]]("λy:real. c * «inverseWeight»(y)"))))
			}))
		bound := a.Have(
			"|F| is at most C·w(s)·w(t)",
			"∀s t:real. |F(s, t)| ≤ C * «inverseWeight»(s) * «inverseWeight»(t)",
			Derive(func(b *Argument) {
				s := b.FixAs[Real]("s")
				t := b.FixAs[Real]("t")
				quotient := b.Have(
					"dividing the decay bound by (1 + s²)(1 + t²)",
					"|F(s, t)| ≤ C / ((&1 + s ^ 2) * (&1 + t ^ 2))",
					ByArith(decay.At(s, t)))
				b.Show(
					"the quotient is C·w(s)·w(t)",
					ByArith(quotient))
			}))
		inner := a.Have(
			"for each s, the integral of |F(s, ·)| is at most C·π·w(s)",
			"∀s:real. «inner»(s) ≤ extended_of_real(C * π * «inverseWeight»(s))",
			Derive(func(b *Argument) {
				s := b.FixAs[Real]("s")
				pointwise := b.Have(
					"|F(s, t)| ≤ C·w(s)·w(t), read in ⟦0, ∞⟧",
					"∀t:real. "+
						"    extended_of_real(|F(s, t)|) ≤ extended_of_real(C * «inverseWeight»(s) * «inverseWeight»(t))",
					Derive(func(c *Argument) {
						t := c.FixAs[Real]("t")
						c.Show(
							"embedding ℝ in ⟦0, ∞⟧ keeps the order",
							By(bound.At(s, t), extended_nonneg_real.OfRealMono))
					}))
				b.Show(
					"integrate the bound in t: C·w(s) times the weight's π",
					ByArith(
						pointwise,
						nonnegative,
						scaled.At(b.TermAs[Real]("C * «inverseWeight»(s)")),
						nonneg_integral.NonnegIntegralMono.At(
							line,
							sets,
							lebesgue,
							b.TermAs[Fun[Real, extended_nonneg_real.ExtendedNonnegReal]](
								"λt:real. extended_of_real(|F(s, t)|)"),
							b.TermAs[Fun[Real, extended_nonneg_real.ExtendedNonnegReal]](
								"λt:real. extended_of_real(C * «inverseWeight»(s) * «inverseWeight»(t))"))))
			}))
		outer := a.Have(
			"so the iterated integral of |F| is at most C·π²",
			"«iterated» ≤ extended_of_real(C * π * π)",
			ByArith(
				inner,
				nonnegative,
				real_trigonometry.PiBounds,
				scaled.At(a.TermAs[Real]("C * π")),
				nonneg_integral.NonnegIntegralMono.At(
					line,
					sets,
					lebesgue,
					a.TermAs[Fun[Real, extended_nonneg_real.ExtendedNonnegReal]]("«inner»"),
					a.TermAs[Fun[Real, extended_nonneg_real.ExtendedNonnegReal]](
						"λs:real. extended_of_real(C * π * «inverseWeight»(s))"))))
		absolute := a.Have(
			"|F| is measurable on the plane, and so is its embedding in ⟦0, ∞⟧",
			"extended_measurable(set_cross(𝕌, 𝕌), "+
				"    «plane», "+
				"    λp:prod(real, real). extended_of_real(|F(fst(p), snd(p))|))",
			By(
				measurable,
				lebesgue_measure.LebesgueSigmaAlgebra,
				measurable_space.ProductSigmaProjections.At(line, sets, line, sets),
				measurable_function.RealMeasurableAbs.At(plane, planeSets, onPlane),
				measurable_function.ExtendedMeasurableOfReal.At(
					plane,
					planeSets,
					a.TermAs[Fun[Prod[Real, Real], Real]]("λp:prod(real, real). |F(fst(p), snd(p))|"))))
		tonelli := a.Have(
			"by Tonelli the integral of |F| over the plane is the iterated one",
			"nonneg_integral(set_cross(𝕌, 𝕌), "+
				"    «plane», "+
				"    «area», "+
				"    λp:prod(real, real). extended_of_real(|F(fst(p), snd(p))|)) = "+
				"«iterated»",
			By(
				absolute,
				lebesgue_measure.LebesgueSigmaFinite,
				product_measure.ProductNonnegIntegral.At(
					line,
					sets,
					lebesgue,
					line,
					sets,
					lebesgue,
					a.TermAs[Fun2[Real, Real, extended_nonneg_real.ExtendedNonnegReal]](
						"λs:real. λt:real. extended_of_real(|F(s, t)|)"))))
		integrable := a.Have(
			"so F is integrable on the plane, the integral of |F| being finite",
			"real_integrable(set_cross(𝕌, 𝕌), «plane», «area», λp:prod(real, real). F(fst(p), snd(p)))",
			By(
				tonelli,
				outer,
				measurable,
				extended_nonneg_real.OfRealNotInfinity.At(a.TermAs[Real]("C * π * π")),
				extended_nonneg_real.ExtendedLeDef.At(
					a.TermAs[extended_nonneg_real.ExtendedNonnegReal]("«iterated»"),
					a.TermAs[extended_nonneg_real.ExtendedNonnegReal]("extended_of_real(C * π * π)")),
				measure_integral.RealIntegrableDef.At(
					plane,
					planeSets,
					a.TermAs[Fun[Set[Prod[Real, Real]], extended_nonneg_real.ExtendedNonnegReal]]("«area»"),
					onPlane)))
		a.Show(
			"read as integrals of the measure space, both iterated integrals are the integral over the plane",
			Simp(Fwd(lebesgue_integral.LebesgueIntegralEq)),
			By(
				integrable,
				lebesgue_measure.LebesgueSigmaFinite,
				product_measure.ProductIntegral.At(line, sets, lebesgue, line, sets, lebesgue, F)))
	}),
})}

// Fubini — Fubini's theorem: for a continuous function of rapid decay on
// ℝⁿ⁺ᵐ the two iterated integrals agree. By induction on m, for every g:
// the last coordinate t is integrated innermost on both sides, over ℝⁿ⁺ᵐ⁺¹
// by the case of one coordinate at n + m, which leaves a function of rapid
// decay on ℝⁿ⁺ᵐ (RapidLastIntegral) for the hypothesis at m, and over ℝᵐ⁺¹
// at each n-vector x by the same case at m, the slice of g at x being of
// rapid decay (RapidJoinSlice). The case of one coordinate, the integral over ℝⁿ⁺¹ as the
// integral over ℝⁿ of the line integrals in the last coordinate, is an
// induction on n: the two last coordinates swap on the plane, where the
// integral over the first n is of rapid decay (RapidInnerIntegral,
// FubiniPlane), and the hypothesis at n then carries t past the first n on
// each line of coordinate n.
var Fubini = fubiniThm{family.Add(registry.ProofEntry{
	Name: "Fubini",
	Key:  "prop_9a6ae9aa5f750bbf",
	Reading: "The right side puts the first n coordinates outermost, the reverse of " +
		"IntegralSplit. At n = 0 or m = 0 it is IntegralCongruence, with no decay used.",
	Build: family.Sections(Statement{
		Binders: "∀n m:num. ∀g:((num → real) → real).",
		Hypotheses: []string{
			"«rapid»(n + m, g)",
		},
		Conclusion: "vec_integral⟨n + m⟩(g) = " +
			"vec_integral⟨n⟩(λx:(num → real). vec_integral⟨m⟩(λy:(num → real). g(«join»(x, y))))",
		Abbrev: Abbrev{
			{Name: "point", Text: "λs:real. λt:real. λi:num. COND(i = 0, s, COND(i = 1, t, &0))"},
			{Name: "appendTwo", Text: "λx:(num → real). λs:real. λt:real. λi:num. " +
				"    COND(i = suc(n), t, «append»(x, s, i))"},
			{Name: "insert", Text: "λs:real. λz:(num → real). λi:num. " +
				"    COND(i = suc(n), z(n), «append»(z, s, i))"},
			{Name: "appendLast", Text: "λz:(num → real). λt:real. λi:num. COND(i = n + m, t, z(i))"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		plane := ctx.Lemma(Statement{
			Binders:    "∀h:((num → real) → real).",
			Hypotheses: []string{"«rapid»(2, h)"},
			Conclusion: "lebesgue_integral(λs:real. lebesgue_integral(λt:real. h(«point»(s, t)))) = " +
				"lebesgue_integral(λt:real. lebesgue_integral(λs:real. h(«point»(s, t))))",
		}, func(a *Argument, h *Arrow[Fun[Nat, Real], Real], rapid Fact) {
			line := a.TermAs[Set[Set[Real]]]("real_topology")
			plane := a.TermAs[Set[Set[Fun[Nat, Real]]]]("euclidean_topology(2)")
			two := a.TermAs[Nat]("2")
			parts := a.Conjuncts(
				rapid,
				"h is continuous on the plane",
				"every power of 1 + ⟪w, w⟫ times |h| is bounded on the plane")
			planar := a.Have(
				"«point»(s, t) is a vector of the plane",
				"∀s t:real. vec⟨2⟩(«point»(s, t))",
				Derive(func(b *Argument) {
					b.FixAs[Real]("s")
					b.FixAs[Real]("t")
					b.Show(
						"its coordinates past 1 vanish",
						Unfold(vec_space.VecDef),
						ByArith())
				}))
			norm := a.Have(
				"its squared norm is s² + t²",
				"∀s t:real. ⟪«point»(s, t), «point»(s, t)⟫_2 = s * s + t * t",
				Simp(
					Fwd(euclidean.DotIsSum),
					Fwd(nat_arith.Two),
					Fwd(nat_arith.OneIsSucZero),
					Fwd(real_sum.BelowClauses)),
				ByArith())
			identity := a.Have(
				"the identity of the line is continuous",
				"continuous_map(real_topology, real_topology, λu:real. u)",
				By(continuous.Identity.At(line), functions.IdentityApply))
			constant := a.Have(
				"and so is every constant",
				"∀c:real. continuous_map(real_topology, real_topology, λu:real. c)",
				Derive(func(b *Argument) {
					c := b.FixAs[Real]("c")
					b.Show(
						"a constant map into the line is continuous",
						By(
							Normalized,
							real_topology.RealTopology,
							real_topology.RealSpace,
							set_basic.InUniv,
							continuous.Constant.At(line, line, c)))
				}))
			sLines := a.Have(
				"each line s ↦ «point»(s, t) is continuous into the plane",
				"∀t:real. continuous_map(real_topology, euclidean_topology(2), λs:real. «point»(s, t))",
				Derive(func(b *Argument) {
					t := b.FixAs[Real]("t")
					coordinates := b.Have(
						"its coordinates are s ↦ s and the constant t",
						"∀i:num. i < 2 ⇒ continuous_map(real_topology, real_topology, λs:real. «point»(s, t, i))",
						Derive(func(c *Argument) {
							c.FixAs[Nat]("i")
							below := c.Assume()
							notFirst := c.Unless(
								c.Term("i = 0"),
								"coordinate 0 is s ↦ s, a polynomial",
								Given(func(d *Argument, first Fact) {
									d.Show(
										"which is continuous",
										By(first, identity))
								}))
							second := c.Have(
								"a coordinate below 2 other than 0 is coordinate 1",
								"i = 1",
								ByArith(below, notFirst))
							c.Show(
								"coordinate 1 is the constant t, a polynomial",
								By(second, constant.At(t), nat_arith.OneNotZero))
						}))
					b.Show(
						"so the line is continuous into the plane, coordinate by coordinate",
						By(
							coordinates,
							planar,
							real_topology.RealTopology,
							euclidean_topology.ContinuousIffCoordinates.At(
								two,
								line,
								b.TermAs[Fun2[Real, Nat, Real]]("λs:real. «point»(s, t)"))))
				}))
			tLines := a.Have(
				"each line t ↦ «point»(s, t) is continuous into the plane",
				"∀s:real. continuous_map(real_topology, euclidean_topology(2), λt:real. «point»(s, t))",
				Derive(func(b *Argument) {
					s := b.FixAs[Real]("s")
					coordinates := b.Have(
						"its coordinates are the constant s and t ↦ t",
						"∀i:num. i < 2 ⇒ continuous_map(real_topology, real_topology, λt:real. «point»(s, t, i))",
						Derive(func(c *Argument) {
							c.FixAs[Nat]("i")
							below := c.Assume()
							notFirst := c.Unless(
								c.Term("i = 0"),
								"coordinate 0 is the constant s, a polynomial",
								Given(func(d *Argument, first Fact) {
									d.Show(
										"which is continuous",
										By(first, constant.At(s)))
								}))
							second := c.Have(
								"a coordinate below 2 other than 0 is coordinate 1",
								"i = 1",
								ByArith(below, notFirst))
							c.Show(
								"coordinate 1 is t ↦ t, a polynomial",
								By(second, nat_arith.OneNotZero, identity))
						}))
					b.Show(
						"so the line is continuous into the plane, coordinate by coordinate",
						By(
							coordinates,
							planar,
							real_topology.RealTopology,
							euclidean_topology.ContinuousIffCoordinates.At(
								two,
								line,
								b.TermAs[Fun2[Real, Nat, Real]]("λt:real. «point»(s, t)"))))
				}))
			alongS := a.Have(
				"h is continuous along each line in s",
				"∀t:real. real_continuous_on(𝕌, λs:real. h(«point»(s, t)))",
				Derive(func(b *Argument) {
					t := b.FixAs[Real]("t")
					b.Show(
						"h after the line, a composite of continuous maps",
						By(
							sLines.At(t),
							parts[0],
							continuous.Compose.At(
								line,
								plane,
								b.TermAs[Fun[Real, Fun[Nat, Real]]]("λs:real. «point»(s, t)"),
								line,
								h),
							functions.ComposeApply,
							real_continuous.ContinuousOnUnivIffMap))
				}))
			alongT := a.Have(
				"and along each line in t",
				"∀s:real. real_continuous_on(𝕌, λt:real. h(«point»(s, t)))",
				Derive(func(b *Argument) {
					s := b.FixAs[Real]("s")
					b.Show(
						"h after the line, a composite of continuous maps",
						By(
							tLines.At(s),
							parts[0],
							continuous.Compose.At(
								line,
								plane,
								b.TermAs[Fun[Real, Fun[Nat, Real]]]("λt:real. «point»(s, t)"),
								line,
								h),
							functions.ComposeApply,
							real_continuous.ContinuousOnUnivIffMap))
				}))
			C, decay := a.UnpackAs[Real](parts[1].At(two), "C")
			bound := a.Have(
				"(1 + s²)(1 + t²)|h| is at most C, the bound for the square of 1 + s² + t²",
				"∀s t:real. (&1 + s ^ 2) * (&1 + t ^ 2) * |h(«point»(s, t))| ≤ C",
				Derive(func(b *Argument) {
					s := b.FixAs[Real]("s")
					t := b.FixAs[Real]("t")
					weights := b.Have(
						"(1 + s²)(1 + t²) is at most (1 + s² + t²)²",
						"(&1 + s ^ 2) * (&1 + t ^ 2) ≤ (&1 + (s ^ 2 + t ^ 2)) ^ 2",
						ByArith())
					b.Show(
						"and (1 + s² + t²)²|h| is at most C at «point»(s, t)",
						ByArith(
							weights,
							planar.At(s, t),
							norm.At(s, t),
							decay.At(b.TermAs[Fun[Nat, Real]]("«point»(s, t)"))))
				}))
			a.Show(
				"so Fubini on the plane swaps the two integrals, h being measurable along the lines in s",
				By(
					bound,
					alongT,
					alongS,
					lebesgue_integral.ContinuousLebesgueMeasurable,
					FubiniPlane.At(a.TermAs[Op[Real]]("λs:real. λt:real. h(«point»(s, t))"), C)))
		})
		pointSeam := ctx.Lemma(Statement{
			Binders:    "∀n:num. ∀s t:real. ∀x:(num → real).",
			Hypotheses: []string{"vec⟨n⟩(x)"},
			Conclusion: "«appendTwo»(x, s, t) = «join»(x, «point»(s, t))",
		}, func(a *Argument, n *Expr[Nat], s, t *Expr[Real], x *Vec[Real, DimN], short Fact) {
			vanishes := a.Unfolded(short, vec_space.VecDef)
			a.Show(
				"the two vectors agree at every coordinate",
				Funext(),
				Derive(func(b *Argument) {
					i := b.FixAs[Nat]("i")
					b.Cases(b.Term("i < n"))
					b.When(
						"below n both read x",
						func(c *Argument, below Fact) {
							c.Show(
								"both are x(i)",
								ByArith(below))
						})
					b.Otherwise(
						"from n on, s and t stand at n and n + 1, and x vanishes past them",
						func(c *Argument, past Fact) {
							from := c.Have(
								"i is at least n",
								"n ≤ i",
								ByArith(past))
							c.Cases(c.Term("i = n"))
							c.When(
								"at n both are s",
								func(d *Argument, at Fact) {
									d.Show(
										"coordinate 0 of «point»(s, t) is s",
										ByArith(at))
								})
							c.Otherwise(
								"past n both are t at n + 1, and 0 beyond",
								func(d *Argument, beyond Fact) {
									d.Show(
										"x vanishes from n on",
										ByArith(beyond, from, vanishes.At(i)))
								})
						})
				}))
		})
		insertRapid := ctx.Lemma(Statement{
			Binders:    "∀n:num. ∀g:((num → real) → real). ∀s:real.",
			Hypotheses: []string{"«rapid»(n + 2, g)"},
			Conclusion: "«rapid»(n + 1, λz:(num → real). g(«insert»(s, z)))",
		}, func(a *Argument, n *Expr[Nat], g *Arrow[Fun[Nat, Real], Real], s *Expr[Real], rapid Fact) {
			source := a.TermAs[Nat]("n + 1")
			dims := a.Have(
				"«insert» counts the coordinates of ℝⁿ⁺² up to suc(n)",
				"suc(n) + 1 = n + 2",
				ByArith())
			coordinates := a.Have(
				"each coordinate of «insert»(s, z) is a coordinate of z or the constant s",
				Statement{
					Binders:    "∀i:num.",
					Hypotheses: []string{"i < n + 2"},
					Conclusion: "continuous_map(euclidean_topology(n + 1), " +
						"    real_topology, " +
						"    λz:(num → real). «insert»(s, z, i))",
				},
				Derive(func(b *Argument) {
					b.FixAs[Nat]("i")
					b.Assume()
					b.Cases(b.Term("i = suc(n)"))
					b.When(
						"coordinate n + 1 is z(n)",
						func(c *Argument, last Fact) {
							c.Show(
								"which is continuous",
								By(last, euclidean_topology.CoordinateContinuous.At(source, n)))
						})
					b.Otherwise(
						"elsewhere it is s at n and z(i) at every other i",
						func(c *Argument, earlier Fact) {
							c.Cases(c.Term("i = n"))
							c.When(
								"coordinate n is the constant s",
								func(d *Argument, at Fact) {
									d.Show(
										"which is continuous",
										By(earlier, at, euclidean_topology.ConstantContinuous.At(source, s)))
								})
							c.Otherwise(
								"any other coordinate i is z(i)",
								func(d *Argument, other Fact) {
									d.Show(
										"which is continuous",
										By(other, earlier, euclidean_topology.CoordinateContinuous.At(source, d.TermAs[Nat]("i"))))
								})
						})
				}))
			vectors := a.Have(
				"«insert»(s, ·) carries ℝⁿ⁺¹ into ℝⁿ⁺²: past n + 1 both vectors vanish",
				"∀z:(num → real). z ∈ ⋃euclidean_topology(n + 1) ⇒ vec⟨n + 2⟩(«insert»(s, z))",
				Derive(func(b *Argument) {
					b.FixAs[Fun[Nat, Real]]("z")
					inSpace := b.Assume()
					short := b.Unfolded(
						b.Have(
							"z is an (n + 1)-vector",
							"vec⟨n + 1⟩(z)",
							BySets(inSpace, euclidean_topology.EuclideanSpace.At(source))),
						vec_space.VecDef)
					b.Show(
						"coordinate i past n + 1 is z(i), which vanishes",
						Unfold(vec_space.VecDef),
						Derive(func(c *Argument) {
							i := c.FixAs[Nat]("i")
							c.Show(
								"i lies past n",
								ByArith(short.At(i)))
						}))
				}))
			continuity := a.Have(
				"so «insert»(s, ·) is continuous from ℝⁿ⁺¹ to ℝⁿ⁺², coordinate by coordinate",
				"continuous_map(euclidean_topology(n + 1), "+
					"    euclidean_topology(n + 2), "+
					"    λz:(num → real). «insert»(s, z))",
				By(
					vectors,
					coordinates,
					euclidean_topology.EuclideanTopology.At(source),
					euclidean_topology.ContinuousIffCoordinates.At(
						a.TermAs[Nat]("n + 2"),
						a.TermAs[Set[Set[Fun[Nat, Real]]]]("euclidean_topology(n + 1)"),
						a.TermAs[Fun2[Fun[Nat, Real], Nat, Real]]("λz:(num → real). «insert»(s, z)"))))
			norm := a.Have(
				"and it adds s² to the squared norm",
				"∀z:(num → real). vec⟨n + 1⟩(z) ⇒ ⟪z, z⟫_(n + 1) ≤ ⟪«insert»(s, z), «insert»(s, z)⟫_(n + 2)",
				Derive(func(b *Argument) {
					b.FixAs[Fun[Nat, Real]]("z")
					zv := b.VecAt[Real](source, "z")
					b.Show(
						"both forms take z(n)² beside the form over ℝⁿ, and the wider one s² as well",
						ByArith(
							dims,
							AppendDot.At(b.VecAt[Real](b.TermAs[Nat]("suc(n)"), "«append»(z, s)"), b.TermAs[Real]("z(n)")),
							AppendDot.At(b.VecAs[Real, DimN]("z"), s),
							nat_arith.Add1.At(n),
							euclidean.DotIsSum.At(zv, zv),
							euclidean.DotIsSum.At(b.VecAs[Real, DimN]("z"), b.VecAs[Real, DimN]("z")),
							real_sum.BelowClauses.At(b.TermAs[Fun[Nat, Real]]("λi:num. z(i) * z(i)"))))
				}))
			a.Show(
				"so g read after «insert»(s, ·) is of rapid decay on ℝⁿ⁺¹",
				By(
					norm,
					rapid,
					continuity,
					RapidCompose.At(
						source,
						a.TermAs[Nat]("n + 2"),
						g,
						a.TermAs[Fun2[Fun[Nat, Real], Nat, Real]]("λz:(num → real). «insert»(s, z)"))))
		})
		innermost := ctx.Lemma(Statement{
			Binders:    "∀n:num. ∀g:((num → real) → real).",
			Hypotheses: []string{"«rapid»(n + 1, g)"},
			Conclusion: "vec_integral⟨n + 1⟩(g) = " +
				"vec_integral⟨n⟩(λx:(num → real). lebesgue_integral(λt:real. g(«append»(x, t))))",
		}, func(a *Argument, n *Expr[Nat]) {
			// g stays inside the property: the step reads the hypothesis at
			// a slice of g.
			a.Induct(n)
			a.Base(
				"over ℝ¹ both sides are the line integral of g along coordinate 0",
				Simp(Rev(nat_arith.Add1), Fwd(VecIntegralDef)),
				Basic())
			a.Step(
				"over ℝⁿ⁺² swap the last two coordinates on the plane, then move t past the first n on each line",
				func(b *Argument, ih Fact) {
					g := b.FixAs[Fun[Fun[Nat, Real], Real]]("g")
					dims := b.Have(
						"ℝⁿ⁺² is the space of the step",
						"suc(n) + 1 = n + 2",
						ByArith())
					rapid := b.Simplified(b.Assume(), Fwd(dims))
					inner := b.TermAs[Fun[Fun[Nat, Real], Real]](
						"λw:(num → real). vec_integral⟨n⟩(λx:(num → real). g(«join»(x, w)))")
					onPlane := b.Have(
						"the integral over ℝⁿ with s and t at n and n + 1 is that function at «point»(s, t)",
						"∀s t:real. "+
							"    vec_integral⟨n⟩(λx:(num → real). g(«appendTwo»(x, s, t))) = "+
							"    vec_integral⟨n⟩(λx:(num → real). g(«join»(x, «point»(s, t))))",
						Derive(func(c *Argument) {
							s := c.FixAs[Real]("s")
							t := c.FixAs[Real]("t")
							integrands := c.Have(
								"at every n-vector the two integrands agree",
								"∀x:(num → real). vec⟨n⟩(x) ⇒ g(«appendTwo»(x, s, t)) = g(«join»(x, «point»(s, t)))",
								By(At(pointSeam, n, s, t)))
							c.Show(
								"so do their integrals over ℝⁿ",
								By(integrands, IntegralCongruence))
						}))
					planeSwap := b.Have(
						"so the two last coordinates swap: Fubini on the plane, where the "+
							"integral over the first n is of rapid decay (RapidInnerIntegral)",
						"lebesgue_integral(λs:real. "+
							"        lebesgue_integral( "+
							"            λt:real. vec_integral⟨n⟩(λx:(num → real). g(«appendTwo»(x, s, t))))) = "+
							"lebesgue_integral(λt:real. "+
							"        lebesgue_integral(λs:real. vec_integral⟨n⟩(λx:(num → real). g(«appendTwo»(x, s, t)))))",
						Simp(Fwd(onPlane)),
						By(rapid, RapidInnerIntegral.At(n, b.TermAs[Nat]("2"), g), At(plane, inner)))
					overwrite := b.Have(
						"t put at n, then overwritten by s, leaves s at n and t at n + 1",
						"∀s:real. ∀x:(num → real). ∀t:real. ∀i:num. "+
							"    COND(i = suc(n), «append»(x, t, n), COND(i = n, s, «append»(x, t, i))) = "+
							"    «appendTwo»(x, s, t, i)",
						ByArith())
					perLine := b.Have(
						"on each line of coordinate n the hypothesis at n moves t past the first n coordinates",
						"∀s:real. "+
							"    lebesgue_integral(λt:real. vec_integral⟨n⟩(λx:(num → real). g(«appendTwo»(x, s, t)))) = "+
							"    vec_integral⟨n⟩(λx:(num → real). lebesgue_integral(λt:real. g(«appendTwo»(x, s, t))))",
						Derive(func(c *Argument) {
							s := c.FixAs[Real]("s")
							c.Show(
								"the hypothesis at n, at g read after «insert»(s, ·), "+
									"of rapid decay on ℝⁿ⁺¹, read through the overwrite",
								By(
									rapid,
									At(insertRapid, n, g, s),
									nat_arith.Add1.At(n),
									c.Simplified(
										ih.At(c.TermAs[Fun[Fun[Nat, Real], Real]]("λz:(num → real). g(«insert»(s, z))")),
										Rev(nat_arith.Add1),
										Fwd(VecIntegralDef),
										Fwd(overwrite))))
						}))
					b.Show(
						"both sides are iterated integrals over the last two coordinates and ℝⁿ",
						CalcEq(
							Leg(
								b.Term("lebesgue_integral(λs:real. "+
									"        lebesgue_integral(λt:real. vec_integral⟨n⟩(λx:(num → real). g(«appendTwo»(x, s, t)))))"),
								"the integral over ℝⁿ⁺² integrates t outermost and s next; swap them",
								Simp(Rev(nat_arith.Add1), Fwd(VecIntegralDef)),
								By(planeSwap)),
							Leg(
								b.Term("lebesgue_integral(λs:real. "+
									"        vec_integral⟨n⟩(λx:(num → real). lebesgue_integral(λt:real. g(«appendTwo»(x, s, t)))))"),
								"on each line of coordinate n move t past the first n",
								Simp(Fwd(perLine))),
							FinalLeg(
								"which is the integral over ℝⁿ⁺¹ of the line integrals in t",
								Simp(Fwd(VecIntegralDef)))))
				})
		})
		return ctx.Theorem(headline, func(a *Argument, n, m *Expr[Nat]) {
			// g stays inside the property: the step reads the hypothesis at
			// the integral of g over its last coordinate.
			a.Induct(m)
			a.Base(
				"over ℝⁿ⁺⁰ both sides integrate over ℝⁿ the values of g at x joined to the zero vector",
				func(b *Argument) {
					g := b.FixAs[Fun[Fun[Nat, Real], Real]]("g")
					split := b.Simplified(IntegralSplit.At(n, b.TermAs[Nat]("0"), g), Fwd(VecIntegralDef))
					b.Show(
						"the integral over ℝ⁰ is the value at the zero vector, on both sides",
						Simp(Fwd(VecIntegralDef)),
						By(split))
				})
			a.Step(
				"over ℝⁿ⁺ᵐ⁺¹ integrate the last coordinate innermost "+
					"on both sides, and swap the rest by the hypothesis at m",
				func(b *Argument, ih Fact) {
					g := b.FixAs[Fun[Fun[Nat, Real], Real]]("g")
					rapid := b.Assume()
					lines := b.Have(
						"at an n-vector x the integral over ℝᵐ⁺¹ integrates the last coordinate innermost",
						Statement{
							Binders:    "∀x:(num → real).",
							Hypotheses: []string{"vec⟨n⟩(x)"},
							Conclusion: "vec_integral⟨suc(m)⟩(λy:(num → real). g(«join»(x, y))) = " +
								"vec_integral⟨m⟩(λy:(num → real). lebesgue_integral(λt:real. g(«appendLast»(«join»(x, y), t))))",
						},
						Derive(func(c *Argument) {
							x := c.FixAs[Fun[Nat, Real]]("x")
							c.Show(
								"the case of one coordinate at the slice at x, of rapid "+
									"decay on ℝᵐ⁺¹ (RapidJoinSlice), read through JoinAppend",
								By(
									rapid,
									RapidJoinSlice.At(n, c.TermAs[Nat]("suc(m)"), g, x),
									nat_arith.Add1.At(m),
									c.Simplified(
										At(innermost, m, c.TermAs[Fun[Fun[Nat, Real], Real]]("λy:(num → real). g(«join»(x, y))")),
										Rev(JoinAppend))))
						}))
					dims := b.Have(
						"n + suc(m) is n + m + 1",
						"n + suc(m) = n + m + 1",
						ByArith())
					last := b.Simplified(rapid, Fwd(dims))
					outer := b.TermAs[Fun[Fun[Nat, Real], Real]](
						"λz:(num → real). lebesgue_integral(λt:real. g(«appendLast»(z, t)))")
					outerRapid := b.Have(
						"integrating out the last coordinate leaves a function of rapid decay on ℝⁿ⁺ᵐ",
						"«rapid»(n + m, λz:(num → real). lebesgue_integral(λt:real. g(«appendLast»(z, t))))",
						By(last, RapidLastIntegral.At(b.TermAs[Nat]("n + m"), g)))
					b.Show(
						"both sides integrate the last coordinate innermost",
						CalcEq(
							Leg(
								b.Term("vec_integral⟨n + m⟩(λz:(num → real). lebesgue_integral(λt:real. g(«appendLast»(z, t))))"),
								"the case of one coordinate at n + m",
								By(dims, last, At(innermost, b.TermAs[Nat]("n + m"), g))),
							Leg(
								b.Term(
									"vec_integral⟨n⟩(λx:(num → real). "+
										"        vec_integral⟨m⟩( "+
										"            λy:(num → real). lebesgue_integral(λt:real. g(«appendLast»(«join»(x, y), t)))))"),
								"the hypothesis at m, at the integral over the last coordinate",
								By(outerRapid, ih.At(outer))),
							FinalLeg(
								"which at each n-vector x is the integral over ℝᵐ⁺¹ of the slice at x",
								By(lines, IntegralCongruence))))
				})
		})
	}),
})}

// IntegralPermuteCoordinates — permuting the coordinates does not change
// the integral.
var IntegralPermuteCoordinates = integralPermuteCoordinatesThm{family.Add(registry.ProofEntry{
	Name: "IntegralPermuteCoordinates",
	Key:  "prop_e7890046e594b6d2",
	Reading: "p moves only indices below n (symmetric_group's meaning), " +
		"so x ∘ p is an n-vector with x; that is load-bearing: at n = 1 the " +
		"transposition (0 1) sends s·e₀ to s·e₁, where g is unconstrained.",
	Deps: []registry.EntryLike{Fubini, IntegralSplit, IntegralCongruence, RapidInnerIntegral},
	Build: family.Card(Statement{
		Binders: "∀n:num. ∀g:((num → real) → real). ∀p:permutation(num).",
		Hypotheses: []string{
			"«rapid»(n, g)",
			"p ∈ symmetric_group({i:num | i < n})",
		},
		Conclusion: "vec_integral⟨n⟩(λx:(num → real). g(λi:num. x(permutation_map(p, i)))) = " +
			"vec_integral⟨n⟩(g)",
	},
		"the adjacent transpositions (k, k + 1), k + 1 < n, generate the permutations "+
			"of {0, …, n − 1}; for one of them split ℝⁿ as ℝᵏ × ℝ² × ℝⁿ⁻ᵏ⁻² (IntegralSplit) "+
			"and swap the two middle integrals (Fubini at n = m = 1), the integral over the "+
			"first k coordinates being «rapid» in the others (RapidInnerIntegral)"),
})}

// IntegralTranslate — translation does not change the integral.
var IntegralTranslate = integralTranslateThm{family.Add(registry.ProofEntry{
	Name: "IntegralTranslate",
	Key:  "prop_4c5f56cb022abf1d",
	Reading: "vec⟨n⟩(a) is load-bearing: at n = 0 with a = e₀ the " +
		"left side is g(e₀), which «rapid»(0, g) does not constrain.",
	Deps: []registry.EntryLike{
		VecIntegralDef,
		lebesgue_riemann.LebesgueIntegralInterval,
		real_integral.IntegralSubstitution,
		RapidSliceIntegral,
		IntegralCongruence,
		integral_convergence.DominatedConvergence,
	},
	Build: family.Card(Statement{
		Binders: "∀n:num. ∀g:((num → real) → real). ∀a:(num → real).",
		Hypotheses: []string{
			"«rapid»(n, g)",
			"vec⟨n⟩(a)",
		},
		Conclusion: "vec_integral⟨n⟩(λx:(num → real). g(x + a)) = vec_integral⟨n⟩(g)",
	},
		"induction on n: the slice of x ↦ g(x + a) at t is the translate by a's first n "+
			"coordinates of g's slice at t + a(n), so the induction hypothesis turns the slice "+
			"integrals into those of g at t + a(n); on the line a translate of a continuous "+
			"integrable function of rapid decay (RapidSliceIntegral) has the same integral: "+
			"over ⟦−R, R⟧ the Riemann integrals agree (real_integral.IntegralSubstitution with "+
			"t ↦ t + a(n), LebesgueIntegralInterval), and R → ∞ by dominated convergence"),
})}

// IntegralLinearChange — under an invertible linear change of variables
// the integral is multiplied by the absolute value of the determinant.
var IntegralLinearChange = integralLinearChangeThm{family.Add(registry.ProofEntry{
	Name: "IntegralLinearChange",
	Key:  "prop_b5a301927e03e8e",
	Reading: "The nonzero determinant is load-bearing: for a singular L the left side " +
		"is the integral of 0. Linearity is asked on all sequences, vec_linear's meaning.",
	Deps: []registry.EntryLike{
		IntegralPermuteCoordinates,
		Fubini,
		IntegralTranslate,
		IntegralScale,
		lebesgue_riemann.LebesgueIntegralInterval,
		real_integral.IntegralSubstitution,
		determinant.DeterminantMultiplicative,
		matrix.MatrixCompose,
		integral_convergence.DominatedConvergence,
	},
	Build: family.Card(Statement{
		Binders: "∀n:num. ∀g:((num → real) → real). ∀L:((num → real) → num → real).",
		Hypotheses: []string{
			"«rapid»(n, g)",
			"vec_linear(L)",
			"∀u:(num → real). vec⟨n⟩(u) ⇒ vec⟨n⟩(L(u))",
			"determinant(real_ring, n, matrix_of(n, L)) ≠ &0",
		},
		Conclusion: "vec_integral⟨n⟩( " +
			"    λx:(num → real). g(L(x)) * |determinant(real_ring, n, matrix_of(n, L))|) = " +
			"vec_integral⟨n⟩(g)",
	},
		"Gaussian elimination writes the matrix of L as a product of elementary matrices, and g ∘ E is "+
			"«rapid» for each invertible E, |Ex| being at least a constant times |x|; and both sides are "+
			"multiplicative along a product (matrix.MatrixCompose, determinant.DeterminantMultiplicative). A "+
			"permutation of the coordinates has |det| = 1 (IntegralPermuteCoordinates); scaling one "+
			"coordinate by c ≠ 0 has |det| = |c|, a one-variable substitution in that coordinate's integral, "+
			"brought innermost by Fubini (real_integral.IntegralSubstitution and LebesgueIntegralInterval "+
			"over ⟦−R, R⟧, then R → ∞ by integral_convergence.DominatedConvergence); adding c times "+
			"coordinate j to coordinate i ≠ j has det 1, a translation of the innermost integral over "+
			"coordinate i at fixed others (Fubini, IntegralTranslate at n = 1)"),
})}
