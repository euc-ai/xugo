// integral.go — the laws of the integral over ℝⁿ. It reads its integrand
// only at n-vectors (IntegralCongruence), takes a constant factor out of
// every integrand (IntegralScale), and so vanishes on a function vanishing
// there (IntegralZero). Under the weight «weight»(x) = Πᵢ (1 + x(i)²), whose
// inverse integrates to πⁿ, the integral of a continuous function is at
// most C·πⁿ and passes to the limit (IntegralWeighted): by induction on n,
// the slices x ↦ h(«append»(x, t)) being continuous in each variable
// (SlicesContinuous), the slice integral is continuous in t and at most
// C·πⁿ/(1 + t²) (the slice-integral estimate below). For functions of rapid
// decay the integral adds (IntegralAdd), sums and is monotone, and the
// integral of a product of functions of separate coordinates is the product
// of their integrals.

package vec_integral

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_product"
	"github.com/euc-ai/xugo/library/proofs/measure/integral_convergence"
	"github.com/euc-ai/xugo/library/proofs/measure/measure_integral"
	"github.com/euc-ai/xugo/library/proofs/measure/measure_space"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/real/extended_nonneg_real"
	"github.com/euc-ai/xugo/library/proofs/real/lebesgue_integral"
	"github.com/euc-ai/xugo/library/proofs/real/lebesgue_measure"
	"github.com/euc-ai/xugo/library/proofs/real/lebesgue_riemann"
	"github.com/euc-ai/xugo/library/proofs/real/real_continuous"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_pow"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/topology/continuous"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean_topology"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
	"github.com/euc-ai/xugo/prover/proof"
)

// IntegralCongruence — the integral over ℝⁿ reads its integrand only at
// n-vectors: two functions that agree at every n-vector have the same
// integral. By induction on n, for every pair of functions at once: over
// ℝ⁰ the integral is the value at the zero vector, itself a 0-vector;
// over ℝⁿ⁺¹ a coordinate t appended to an n-vector gives an
// (n + 1)-vector, so at every t the two slices agree at the n-vectors,
// their integrals over ℝⁿ agree by the hypothesis at n, and so do the
// integrals over t of those.
var IntegralCongruence = integralCongruenceThm{family.Add(registry.ProofEntry{
	Name: "IntegralCongruence",
	Key:  "prop_d044b21bcfed668b",
	Reading: "Unconditional: no continuity is asked, the " +
		"definition evaluating g only at the n-vectors it builds.",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. ∀g h:((num → real) → real).",
		Hypotheses: []string{
			"∀x:(num → real). vec⟨n⟩(x) ⇒ g(x) = h(x)",
		},
		Conclusion: "vec_integral⟨n⟩(g) = vec_integral⟨n⟩(h)",
	}, func(a *Argument, n *Expr[Nat]) {
		// g and h stay inside the property: the step reads the hypothesis
		// at the slices of the two functions, not at the functions.
		a.Induct(n)
		a.Base(
			"over ℝ⁰ both integrals are values at the zero vector, a 0-vector",
			func(b *Argument) {
				b.FixAs[Fun[Fun[Nat, Real], Real]]("g")
				b.FixAs[Fun[Fun[Nat, Real], Real]]("h")
				agree := b.Assume()
				b.Show(
					"g and h agree at the zero vector",
					Simp(Fwd(VecIntegralDef)),
					By(agree, vec_space.VecZero))
			})
		a.Step(
			"over ℝⁿ⁺¹ both integrate over t the slice integrals over ℝⁿ, which agree by the hypothesis at n",
			func(b *Argument, ih Fact) {
				b.FixAs[Fun[Fun[Nat, Real], Real]]("g")
				b.FixAs[Fun[Fun[Nat, Real], Real]]("h")
				agree := b.Assume()
				onSlices := b.Have(
					"g and h agree on every slice at the n-vectors",
					"∀t:real. ∀x:(num → real). vec⟨n⟩(x) ⇒ g(«append»(x, t)) = h(«append»(x, t))",
					Derive(func(c *Argument) {
						t := c.FixAs[Real]("t")
						x := c.VecFixAs[Real, DimN]("x")
						isVec := c.Assume()
						c.Show(
							"«append»(x, t) is an (n + 1)-vector, and n + 1 is suc(n)",
							By(
								agree.At(c.TermAs[Fun[Nat, Real]]("«append»(x, t)")),
								euclidean_topology.AppendCoordinateVec.At(proof.Inhabit(x, isVec), t),
								nat_arith.Add1.At(n)))
					}))
				slices := b.Have(
					"so at every t the slice integrals agree, by the hypothesis at n",
					"∀t:real. "+
						"    vec_integral⟨n⟩(λx:(num → real). g(«append»(x, t))) = "+
						"    vec_integral⟨n⟩(λx:(num → real). h(«append»(x, t)))",
					By(ih, onSlices))
				b.Show(
					"and so do their integrals over t",
					Simp(Fwd(VecIntegralDef), Fwd(slices)),
					Refl())
			})
	}),
})}

// IntegralScale — the integral of a multiple is the multiple of the
// integral, at every integrand. By induction on n, for every function and
// factor at once: over ℝ⁰ both sides are a times the value at the zero
// vector; over ℝⁿ⁺¹ the slice integrals of a·g are a times those of g by
// the hypothesis at n, and on the line the integral of a multiple is the
// multiple of the integral, the general integral at the Lebesgue measure
// taking a factor out of every function.
var IntegralScale = integralScaleThm{family.Add(registry.ProofEntry{
	Name: "IntegralScale",
	Key:  "prop_e8a86c85e3ecf24d",
	Reading: "No hypothesis: the scaling holds at every function, the defined value of a " +
		"non-integrable one included, since extended_to_real reads an infinite part as 0 on both sides.",
	Build: family.Theorem(
		"∀n:num. ∀g:((num → real) → real). ∀a:real. "+
			"    vec_integral⟨n⟩(λx:(num → real). a * g(x)) = a * vec_integral⟨n⟩(g)",
		func(a *Argument, n *Expr[Nat]) {
			// g and a stay inside the property: the step reads the
			// hypothesis at the slices of g.
			a.Induct(n)
			a.Base(
				"over ℝ⁰ both sides are a times the value of g at the zero vector",
				Simp(Fwd(VecIntegralDef)),
				Basic())
			a.Step(
				"over ℝⁿ⁺¹ both sides integrate over t the slice integrals over ℝⁿ",
				func(b *Argument, ih Fact) {
					b.Show(
						"by the hypothesis at n those of a·g are a times those of g, and "+
							"the general integral at the Lebesgue measure takes the factor out",
						Simp(Fwd(VecIntegralDef), Fwd(ih), Fwd(lebesgue_integral.LebesgueIntegralEq)),
						By(measure_integral.IntegralScale, lebesgue_measure.LebesgueMeasureOn))
				})
		}),
})}

// CutOffIntegralScale — an integrand that is r times another, both cut off to
// zero outside one set S, integrates to r times the other's integral: cut off
// outside S, h is r times g cut off there, and the integral of a multiple is
// the multiple of the integral.
var CutOffIntegralScale = cutOffIntegralScaleThm{family.Add(registry.ProofEntry{
	Name: "CutOffIntegralScale",
	Key:  "prop_dd499601e1e62d16",
	Build: family.Theorem(Statement{
		Binders:    "∀n:num. ∀r:real. ∀S:((num → real) → bool). ∀h g:((num → real) → real).",
		Hypotheses: []string{"∀x:(num → real). h(x) = r * g(x)"},
		Conclusion: "vec_integral⟨n⟩(λx:(num → real). COND(S(x), h(x), &0)) = " +
			"r * vec_integral⟨n⟩(λx:(num → real). COND(S(x), g(x), &0))",
	},
		func(
			a *Argument,
			n *Expr[Nat],
			r *Expr[Real],
			S *Arrow[Fun[Nat, Real], Bool],
			h, g *Arrow[Fun[Nat, Real], Real],
			multiple Fact,
		) {
			integrands := a.Have(
				"cut off outside S, h is r times g cut off there",
				"(λx:(num → real). COND(S(x), h(x), &0)) = (λx:(num → real). r * COND(S(x), g(x), &0))",
				Funext(),
				ByArith(multiple))
			a.Show(
				"and the integral of a multiple is the multiple of the integral",
				By(integrands, IntegralScale))
		}),
})}

// IntegralZero — a function that vanishes at every n-vector has integral 0.
// It has the integral of the zero function (IntegralCongruence), and the
// zero function is 0 times itself, so its integral is 0 times its integral
// (IntegralScale).
var IntegralZero = integralZeroThm{family.Add(registry.ProofEntry{
	Name: "IntegralZero",
	Key:  "prop_537d82ce6aa3f06c",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. ∀g:((num → real) → real).",
		Hypotheses: []string{
			"∀x:(num → real). vec⟨n⟩(x) ⇒ g(x) = &0",
		},
		Conclusion: "vec_integral⟨n⟩(g) = &0",
	}, func(a *Argument, n *Expr[Nat], g *Arrow[Fun[Nat, Real], Real], vanishes Fact) {
		zero := a.TermAs[Fun[Fun[Nat, Real], Real]]("λx:(num → real). &0")
		a.Show(
			"g has the integral of the zero function, which is 0 times itself",
			ByArith(
				vanishes,
				IntegralCongruence.At(n, g, zero),
				IntegralScale.At(n, zero, a.TermAs[Real]("&0"))))
	}),
})}

// SlicesContinuous — the slices of a continuous function on ℝⁿ⁺¹ are
// continuous: x ↦ h(«append»(x, t)) on ℝⁿ at each t, and t ↦ h(«append»(x, t))
// on the line at each n-vector x. Each is h after one of the two maps
// «append» makes, both continuous into ℝⁿ⁺¹ (euclidean_topology.AppendContinuous).
var SlicesContinuous = slicesContinuousThm{family.Add(registry.ProofEntry{
	Name: "SlicesContinuous",
	Key:  "prop_9ba0a3711bee8b11",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. ∀h:((num → real) → real).",
		Hypotheses: []string{
			"continuous_map(euclidean_topology(n + 1), real_topology, h)",
		},
		Conclusion: "(∀t:real. " +
			"    continuous_map(euclidean_topology(n), real_topology, λx:(num → real). h(«append»(x, t)))) ∧ " +
			"(∀x:(num → real). " +
			"    vec⟨n⟩(x) ⇒ continuous_map(real_topology, real_topology, λt:real. h(«append»(x, t))))",
	}, func(a *Argument, n *Expr[Nat], h *Arrow[Fun[Nat, Real], Real], continuity Fact) {
		space := a.TermAs[Set[Set[Fun[Nat, Real]]]]("euclidean_topology(n)")
		next := a.TermAs[Set[Set[Fun[Nat, Real]]]]("euclidean_topology(n + 1)")
		line := a.TermAs[Set[Set[Real]]]("real_topology")
		appends := a.Conjuncts(
			euclidean_topology.AppendContinuous.At(n),
			"x ↦ «append»(x, t) is continuous into ℝⁿ⁺¹ at each t",
			"and t ↦ «append»(x, t) at each n-vector x")
		a.Do(SplitConj(
			Case(
				"x ↦ h(«append»(x, t)) is h after x ↦ «append»(x, t)",
				Derive(func(b *Argument) {
					t := b.FixAs[Real]("t")
					b.Show(
						"a composite of continuous maps",
						By(
							appends[0].At(t),
							continuity,
							continuous.Compose.At(
								space,
								next,
								b.TermAs[Fun[Fun[Nat, Real], Fun[Nat, Real]]]("λx:(num → real). «append»(x, t)"),
								line,
								h),
							functions.ComposeApply))
				})),
			Case(
				"t ↦ h(«append»(x, t)) is h after t ↦ «append»(x, t)",
				Derive(func(b *Argument) {
					x := b.VecFixAs[Real, DimN]("x")
					isVec := b.Assume()
					b.Show(
						"a composite of continuous maps",
						By(
							isVec,
							appends[1].At(x),
							continuity,
							continuous.Compose.At(
								line,
								next,
								b.TermAs[Fun[Real, Fun[Nat, Real]]]("λt:real. «append»(x, t)"),
								line,
								h),
							functions.ComposeApply))
				}))))
	}),
})}

// sliceIntegralEstimate — the slice integral of a function g continuous on
// ℝⁿ⁺¹ whose slices obey the weight over ℝⁿ times 1 + t² with one bound B
// is continuous in the last coordinate and at most Bπⁿ/(1 + t²), wherever
// the weighted bound and the weighted limit over ℝⁿ hold (IntegralWeighted
// at n, which its own step reads here at the hypothesis at n). The slice at
// t obeys the weight with B/(1 + t²), which the bound integrates; along
// t_k → c the slices obey the weight with B, 1 + t_k² being at least 1, and
// converge at every n-vector, g being continuous, which the limit carries to
// their integrals.
func sliceIntegralEstimate(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀n:num. ∀g:((num → real) → real). ∀B:real.",
		Hypotheses: []string{
			"∀h:((num → real) → real). ∀C:real. " +
				"    continuous_map(euclidean_topology(n), real_topology, h) ∧ " +
				"    (∀x:(num → real). vec⟨n⟩(x) ⇒ |h(x)| * «weight»(x) ≤ C) ⇒ " +
				"    |vec_integral⟨n⟩(h)| ≤ C * π ^ n",
			"∀h:(num → (num → real) → real). ∀f:((num → real) → real). ∀C:real. " +
				"    (∀k:num. continuous_map(euclidean_topology(n), real_topology, h(k))) ∧ " +
				"    (∀k:num. ∀x:(num → real). vec⟨n⟩(x) ⇒ |h(k, x)| * «weight»(x) ≤ C) ∧ " +
				"    (∀x:(num → real). vec⟨n⟩(x) ⇒ (λk:num. h(k, x)) ⟶ f(x)) ⇒ " +
				"    (λk:num. vec_integral⟨n⟩(h(k))) ⟶ vec_integral⟨n⟩(f)",
			"continuous_map(euclidean_topology(n + 1), real_topology, g)",
			"∀t:real. ∀x:(num → real). vec⟨n⟩(x) ⇒ (&1 + t ^ 2) * |g(«append»(x, t))| * «weight»(x) ≤ B",
		},
		Conclusion: "real_continuous_on(𝕌, «sliceIntegral»(g)) ∧ " +
			"(∀t:real. |«sliceIntegral»(g, t)| ≤ B * π ^ n * (&1 / (&1 + t ^ 2)))",
	}, func(
		a *Argument,
		n *Expr[Nat],
		g *Arrow[Fun[Nat, Real], Real],
		B *Expr[Real],
		bounded, limits, continuity, weighted Fact,
	) {
		reals := a.TermAs[Set[Real]]("𝕌")
		J := a.TermAs[Fun[Real, Real]]("«sliceIntegral»(g)")
		slices := a.Conjuncts(
			GroupPremises(continuity, SlicesContinuous.At(n, g)),
			"the slices of g are continuous on ℝⁿ at each t",
			"and on the line at each n-vector")
		xSlices, tSlices := slices[0], slices[1]
		bound := a.Have(
			"the slice at t obeys the weight over ℝⁿ with B/(1 + t²), "+
				"so by the bound over ℝⁿ its integral is at most Bπⁿ/(1 + t²)",
			"∀t:real. |«sliceIntegral»(g, t)| ≤ B * π ^ n * (&1 / (&1 + t ^ 2))",
			Derive(func(b *Argument) {
				t := b.FixAs[Real]("t")
				dominated := b.Have(
					"the slice at t obeys the weight B/(1 + t²)",
					"∀x:(num → real). vec⟨n⟩(x) ⇒ |g(«append»(x, t))| * «weight»(x) ≤ B / (&1 + t ^ 2)",
					Derive(func(c *Argument) {
						x := c.VecFixAs[Real, DimN]("x")
						isVec := c.Assume()
						c.Show(
							"the slice weight divided by 1 + t²",
							ByArith(isVec, weighted.At(t, x)))
					}))
				b.Show(
					"the bound over ℝⁿ on the slice",
					ByArith(
						dominated,
						xSlices.At(t),
						bounded.At(
							b.TermAs[Fun[Fun[Nat, Real], Real]]("λx:(num → real). g(«append»(x, t))"),
							b.TermAs[Real]("B / (&1 + t ^ 2)"))))
			}))
		weightNonneg := a.Have(
			"the weight over ℝⁿ is nonnegative, a product of nonnegative factors",
			"∀x:(num → real). &0 ≤ «weight»(x)",
			Derive(func(b *Argument) {
				b.FixAs[Fun[Nat, Real]]("x")
				factors := b.Have(
					"each factor 1 + x(i)² is nonnegative",
					"∀i:num. &0 ≤ &1 + x(i) ^ 2",
					ByArith())
				b.Show(
					"so is their product",
					By(
						factors,
						real_product.Nonneg.At(
							b.TermAs[Set[Nat]]("{i:num | i < n}"),
							b.TermAs[Fun[Nat, Real]]("λi:num. &1 + x(i) ^ 2"))))
			}))
		sequential := a.Have(
			"along a sequence a → c the slice integrals converge to the one at c",
			"∀c:real. ∀a:(num → real). a ⟶ c ⇒ (λk:num. «sliceIntegral»(g, a(k))) ⟶ «sliceIntegral»(g, c)",
			Derive(func(b *Argument) {
				centre := b.FixAs[Real]("c")
				seq := b.FixAs[Fun[Nat, Real]]("a")
				approach := b.Assume()
				uniform := b.Have(
					"the slices along a obey the weight B, 1 + a(k)² being at least 1",
					"∀k:num. ∀x:(num → real). vec⟨n⟩(x) ⇒ |g(«append»(x, a(k)))| * «weight»(x) ≤ B",
					Derive(func(c *Argument) {
						c.FixAs[Nat]("k")
						x := c.VecFixAs[Real, DimN]("x")
						isVec := c.Assume()
						c.Show(
							"the slice weight at a(k), the factor 1 + a(k)² dropped",
							ByArith(
								isVec,
								weighted.At(c.TermAs[Real]("a(k)"), x),
								weightNonneg.At(x),
								real_order_ring.LessEqMulLeft.At(
									c.TermAs[Real]("|g(«append»(x, a(k)))| * «weight»(x)"),
									c.TermAs[Real]("&1"),
									c.TermAs[Real]("&1 + a(k) ^ 2"))))
					}))
				pointwise := b.Have(
					"at each n-vector x the slices along a converge, t ↦ g(«append»(x, t)) being continuous",
					"∀x:(num → real). vec⟨n⟩(x) ⇒ (λk:num. g(«append»(x, a(k)))) ⟶ g(«append»(x, c))",
					Derive(func(c *Argument) {
						x := c.VecFixAs[Real, DimN]("x")
						isVec := c.Assume()
						onLine := c.TermAs[Fun[Real, Real]]("λt:real. g(«append»(x, t))")
						c.Show(
							"continuity at c carries a → c across",
							By(
								isVec,
								tSlices.At(x),
								approach,
								real_continuous.ContinuousMapIffPointwise.At(onLine),
								real_continuous.ContinuousAtSequential.At(onLine, seq, centre),
								functions.ComposeApply))
					}))
				b.Show(
					"so the limit over ℝⁿ carries the slices' convergence to their integrals",
					By(
						xSlices,
						uniform,
						pointwise,
						limits.At(
							b.TermAs[Fun[Nat, Fun[Fun[Nat, Real], Real]]](
								"λk:num. λx:(num → real). g(«append»(x, a(k)))"),
							b.TermAs[Fun[Fun[Nat, Real], Real]]("λx:(num → real). g(«append»(x, c))"),
							B)))
			}))
		a.Show(
			"keeping the limits of sequences, the slice integral "+
				"is continuous on the line, and it is so bounded",
			By(sequential, bound, real_continuous.ContinuousOnIffSequential.At(J, reals), set_basic.InUniv))
	})
}

// IntegralWeighted — a continuous function whose absolute value times the
// weight Πᵢ (1 + x(i)²) is at most C on ℝⁿ has integral at most C·πⁿ in
// absolute value, and continuous functions under one such C converging at
// every n-vector have integrals converging to the integral of the limit. By
// induction on n, both at once, for all functions: each half over ℝⁿ⁺¹ reads
// both over ℝⁿ. Over ℝ⁰ the weight is 1 and both are the hypotheses at
// the zero vector. Over ℝⁿ⁺¹, appending t multiplies the weight by 1 + t², so
// a slice obeys the weight over ℝⁿ times 1 + t² with C, and the two halves at
// n make the slice integral continuous in t, so measurable, and at most
// C·πⁿ/(1 + t²) (sliceIntegralEstimate). Its integral is then at most
// C·πⁿ·∫(1 + t²)⁻¹ = C·πⁿ⁺¹, and for a converging sequence the slice
// integrals converge at every t by the limit at n under that one dominating
// function, which dominated convergence on the line integrates.
var IntegralWeighted = integralWeightedThm{family.Add(registry.ProofEntry{
	Name: "IntegralWeighted",
	Key:  "prop_b8935ddca169a330",
	Reading: "The limit f is asked for nothing beyond being the pointwise limit, " +
		"continuity included: dominated convergence on the line needs no measurability " +
		"of the limit of the inner integrals. At n = 0 the weight is the empty product " +
		"1 and the bound is |h(0)| ≤ C. Values off the n-vectors are not read.",
	Build: family.Sections(Statement{
		Binders: "∀n:num.",
		Conclusion: "(∀h:((num → real) → real). ∀C:real. " +
			"    continuous_map(euclidean_topology(n), real_topology, h) ∧ " +
			"    (∀x:(num → real). vec⟨n⟩(x) ⇒ |h(x)| * «weight»(x) ≤ C) ⇒ " +
			"    |vec_integral⟨n⟩(h)| ≤ C * π ^ n) ∧ " +
			"(∀h:(num → (num → real) → real). ∀f:((num → real) → real). ∀C:real. " +
			"    (∀k:num. continuous_map(euclidean_topology(n), real_topology, h(k))) ∧ " +
			"    (∀k:num. ∀x:(num → real). vec⟨n⟩(x) ⇒ |h(k, x)| * «weight»(x) ≤ C) ∧ " +
			"    (∀x:(num → real). vec⟨n⟩(x) ⇒ (λk:num. h(k, x)) ⟶ f(x)) ⇒ " +
			"    (λk:num. vec_integral⟨n⟩(h(k))) ⟶ vec_integral⟨n⟩(f))",
	}, func(ctx *Script, headline string) *GoalStackNode {
		slice := sliceIntegralEstimate(ctx)
		return ctx.Theorem(headline, func(a *Argument, n *Expr[Nat]) {
			// h, f and C stay inside the property: the step reads both halves at
			// the slices of the functions, not at the functions.
			a.Induct(n)
			a.Base(
				"over ℝ⁰ the weight is the empty product 1, π⁰ is "+
					"1, and the integral is the value at the zero vector",
				SplitConj(
					Case(
						"the bound is the weighted bound at the zero vector, a 0-vector",
						Derive(func(b *Argument) {
							b.FixAs[Fun[Fun[Nat, Real], Real]]("h")
							b.FixAs[Real]("C")
							given := b.Conjuncts(
								b.Assume(),
								"h is continuous on ℝ⁰",
								"h obeys the weight C")
							empty := b.Have(
								"the empty product is 1",
								"Π_{i<0} (&1 + vec_zero(i) ^ 2) = &1",
								By(real_product.BelowClauses.At(b.TermAs[Fun[Nat, Real]]("λi:num. &1 + vec_zero(i) ^ 2"))))
							b.Show(
								"so |h(0)| ≤ C",
								Simp(Fwd(VecIntegralDef)),
								ByArith(
									given[1].At(b.TermAs[Fun[Nat, Real]]("vec_zero")),
									empty,
									vec_space.VecZero.At(b.TermAs[Real]("&0"), b.TermAs[Nat]("0"))))
						})),
					Case(
						"the limit is the convergence at the zero vector, a 0-vector",
						Derive(func(b *Argument) {
							b.FixAs[Fun[Nat, Fun[Fun[Nat, Real], Real]]]("h")
							b.FixAs[Fun[Fun[Nat, Real], Real]]("f")
							b.FixAs[Real]("C")
							given := b.Assume()
							b.Show(
								"the values at the zero vector converge",
								Simp(Fwd(VecIntegralDef)),
								By(given, vec_space.VecZero.At(b.TermAs[Real]("&0"), b.TermAs[Nat]("0"))))
						}))))
			a.Step(
				"over ℝⁿ⁺¹ the integral integrates over t the slice integrals "+
					"over ℝⁿ, which the two halves at n bound and make continuous",
				func(b *Argument, ih Fact) {
					halves := b.Conjuncts(
						ih,
						"the weighted bound over ℝⁿ",
						"the limit over ℝⁿ")
					bounded, limits := halves[0], halves[1]
					reals := b.TermAs[Set[Real]]("𝕌")
					lebesgue := b.TermAs[Set[Set[Real]]]("«lebesgueSets»")
					μ := b.TermAs[Fun[Set[Real], extended_nonneg_real.ExtendedNonnegReal]]("lebesgue_outer_measure")
					lastFactor := b.Have(
						"appending t multiplies the weight by 1 + t²: the product below "+
							"n + 1 splits off its factor at n, and below n «append»(x, t) is x",
						"∀x:(num → real). ∀t:real. Π_{i<suc(n)} (&1 + «append»(x, t, i) ^ 2) = «weight»(x) * (&1 + t ^ 2)",
						Derive(func(c *Argument) {
							c.FixAs[Fun[Nat, Real]]("x")
							c.FixAs[Real]("t")
							split := c.Have(
								"the product below suc(n) is the product below n times the factor at n, which is 1 + t²",
								"Π_{i<suc(n)} (&1 + «append»(x, t, i) ^ 2) = (Π_{i<n} (&1 + «append»(x, t, i) ^ 2)) * (&1 + t ^ 2)",
								Simp(Fwd(real_product.BelowClauses)),
								Basic())
							below := c.Have(
								"below n, «append»(x, t) is x",
								"∀i:num. i ∈ {j:num | j < n} ⇒ &1 + «append»(x, t, i) ^ 2 = &1 + x(i) ^ 2",
								Derive(func(d *Argument) {
									d.FixAs[Nat]("i")
									d.Show(
										"an index below n is not n",
										ByArith(d.Assume()))
								}))
							c.Show(
								"so the product below n is the weight of x",
								ByArith(
									split,
									below,
									real_product.Congruence.At(
										c.TermAs[Set[Nat]]("{j:num | j < n}"),
										c.TermAs[Fun[Nat, Real]]("λi:num. &1 + «append»(x, t, i) ^ 2"),
										c.TermAs[Fun[Nat, Real]]("λi:num. &1 + x(i) ^ 2"))))
						}))
					sliceWeight := b.Have(
						"so a slice of h obeys the weight over ℝⁿ times 1 + t²",
						Statement{
							Binders: "∀h:((num → real) → real). ∀C:real.",
							Hypotheses: []string{
								"∀x:(num → real). vec⟨suc(n)⟩(x) ⇒ |h(x)| * Π_{i<suc(n)} (&1 + x(i) ^ 2) ≤ C",
							},
							Conclusion: "∀t:real. ∀x:(num → real). " +
								"    vec⟨n⟩(x) ⇒ (&1 + t ^ 2) * |h(«append»(x, t))| * «weight»(x) ≤ C",
						},
						Derive(func(c *Argument) {
							c.FixAs[Fun[Fun[Nat, Real], Real]]("h")
							c.FixAs[Real]("C")
							weighted := c.Assume()
							t := c.FixAs[Real]("t")
							x := c.VecFixAs[Real, DimN]("x")
							isVec := c.Assume()
							c.Show(
								"the weight at «append»(x, t), an (n + 1)-vector",
								ByArith(
									isVec,
									weighted.At(c.TermAs[Fun[Nat, Real]]("«append»(x, t)")),
									lastFactor.At(x, t),
									euclidean_topology.AppendCoordinateVec.At(proof.Inhabit(x, isVec), t),
									nat_arith.Add1.At(n)))
						}))
					inner := b.Have(
						"so the slice integral of a function continuous on ℝⁿ⁺¹ under the "+
							"weight C is continuous in t and at most Cπⁿ/(1 + t²), by the halves at n",
						Statement{
							Binders: "∀h:((num → real) → real). ∀C:real.",
							Hypotheses: []string{
								"continuous_map(euclidean_topology(suc(n)), real_topology, h)",
								"∀x:(num → real). vec⟨suc(n)⟩(x) ⇒ |h(x)| * Π_{i<suc(n)} (&1 + x(i) ^ 2) ≤ C",
							},
							Conclusion: "real_continuous_on(𝕌, «sliceIntegral»(h)) ∧ " +
								"(∀t:real. |«sliceIntegral»(h, t)| ≤ C * π ^ n * (&1 / (&1 + t ^ 2)))",
						},
						Derive(func(c *Argument) {
							h := c.FixAs[Fun[Fun[Nat, Real], Real]]("h")
							C := c.FixAs[Real]("C")
							given := c.Conjuncts(
								c.Assume(),
								"h is continuous on ℝⁿ⁺¹",
								"h obeys the weight C")
							c.Show(
								"the slice-integral estimate, its slices obeying the weight over ℝⁿ times 1 + t² with C",
								By(
									bounded,
									limits,
									c.Simplified(given[0], Fwd(nat_arith.Add1)),
									given[1],
									sliceWeight.At(h, C),
									At(slice, n, h, C)))
						}))
					b.Do(SplitConj(
						Case(
							"the bound over ℝⁿ⁺¹: the slice integral, measurable "+
								"and at most Cπⁿ/(1 + t²), integrates to at most Cπⁿ·π",
							Derive(func(c *Argument) {
								h := c.FixAs[Fun[Fun[Nat, Real], Real]]("h")
								C := c.FixAs[Real]("C")
								given := c.Assume()
								J := c.TermAs[Fun[Real, Real]]("«sliceIntegral»(h)")
								coefficient := c.TermAs[Real]("C * π ^ n")
								dominating := c.TermAs[Fun[Real, Real]]("λt:real. C * π ^ n * (&1 / (&1 + t ^ 2))")
								integral := c.Have(
									"its integral is at most that of Cπⁿ/(1 + t²)",
									"|measure_integral(𝕌, «lebesgueSets», lebesgue_outer_measure, «sliceIntegral»(h))| ≤ "+
										"measure_integral(𝕌, "+
										"    «lebesgueSets», "+
										"    lebesgue_outer_measure, "+
										"    λt:real. C * π ^ n * (&1 / (&1 + t ^ 2)))",
									By(
										given,
										inner.At(h, C),
										lebesgue_riemann.ArctanIntegralScale.At(coefficient),
										lebesgue_measure.LebesgueMeasureOn,
										lebesgue_integral.ContinuousLebesgueMeasurable.At(J),
										measure_space.AEOfEverywhere.At(
											reals,
											lebesgue,
											μ,
											c.TermAs[Set[Real]]("λt:real. |«sliceIntegral»(h, t)| ≤ C * π ^ n * (&1 / (&1 + t ^ 2))")),
										measure_integral.AEBoundedIntegral.At(reals, lebesgue, μ, J, dominating)))
								c.Show(
									"which is Cπⁿ·π = Cπⁿ⁺¹",
									Simp(Fwd(VecIntegralDef), Fwd(lebesgue_integral.LebesgueIntegralEq), Fwd(real_pow.Pow)),
									ByArith(integral, lebesgue_riemann.ArctanIntegralScale.At(coefficient)))
							})),
						Case(
							"the limit over ℝⁿ⁺¹: the slice integrals converge at each t, "+
								"under Cπⁿ/(1 + t²), so dominated convergence integrates the limit",
							Derive(func(c *Argument) {
								c.FixAs[Fun[Nat, Fun[Fun[Nat, Real], Real]]]("h")
								c.FixAs[Fun[Fun[Nat, Real], Real]]("f")
								C := c.FixAs[Real]("C")
								given := c.Conjuncts(
									c.Assume(),
									"each h(k) is continuous on ℝⁿ⁺¹",
									"each h(k) obeys the weight C",
									"h(k) converges to f at every (n + 1)-vector")
								continuity, weighted, converges := given[0], given[1], given[2]
								each := c.Have(
									"each slice integral is measurable, being continuous, and at most Cπⁿ/(1 + t²)",
									"∀k:num. "+
										"    real_measurable(𝕌, «lebesgueSets», «sliceIntegral»(h(k))) ∧ "+
										"    (∀t:real. |«sliceIntegral»(h(k), t)| ≤ C * π ^ n * (&1 / (&1 + t ^ 2)))",
									Derive(func(d *Argument) {
										k := d.FixAs[Nat]("k")
										d.Show(
											"the slice integral of h(k)",
											By(
												continuity.At(k),
												weighted.At(k),
												inner.At(d.TermAs[Fun[Fun[Nat, Real], Real]]("h(k)"), C),
												lebesgue_integral.ContinuousLebesgueMeasurable.At(
													d.TermAs[Fun[Real, Real]]("«sliceIntegral»(h(k))"))))
									}))
								converging := c.Have(
									"at each t the slice integrals of the h(k) converge to that of f, by the limit at n on the slices",
									"∀t:real. (λk:num. «sliceIntegral»(h(k), t)) ⟶ «sliceIntegral»(f, t)",
									Derive(func(d *Argument) {
										t := d.FixAs[Real]("t")
										sliceContinuity := d.Have(
											"the slices of the h(k) at t are continuous",
											"∀k:num. "+
												"    continuous_map(euclidean_topology(n), real_topology, λx:(num → real). h(k, «append»(x, t)))",
											Derive(func(e *Argument) {
												k := e.FixAs[Nat]("k")
												e.Show(
													"a slice of h(k), continuous on ℝⁿ⁺¹",
													ByArith(
														continuity.At(k),
														SlicesContinuous.At(n, e.TermAs[Fun[Fun[Nat, Real], Real]]("h(k)")),
														nat_arith.Add1.At(n)))
											}))
										dominated := d.Have(
											"the slices of the h(k) at t obey the weight C/(1 + t²)",
											"∀k:num. ∀x:(num → real). vec⟨n⟩(x) ⇒ |h(k, «append»(x, t))| * «weight»(x) ≤ C / (&1 + t ^ 2)",
											Derive(func(e *Argument) {
												k := e.FixAs[Nat]("k")
												x := e.VecFixAs[Real, DimN]("x")
												isVec := e.Assume()
												e.Show(
													"the slice weight of h(k) divided by 1 + t²",
													ByArith(
														weighted.At(k),
														isVec,
														sliceWeight.At(e.TermAs[Fun[Fun[Nat, Real], Real]]("h(k)"), C, t, x)))
											}))
										pointwise := d.Have(
											"at each n-vector x the h(k) converge at «append»(x, t), an (n + 1)-vector",
											"∀x:(num → real). vec⟨n⟩(x) ⇒ (λk:num. h(k, «append»(x, t))) ⟶ f(«append»(x, t))",
											Derive(func(e *Argument) {
												x := e.VecFixAs[Real, DimN]("x")
												isVec := e.Assume()
												e.Show(
													"the convergence at the appended point",
													By(
														isVec,
														converges.At(e.TermAs[Fun[Nat, Real]]("«append»(x, t)")),
														euclidean_topology.AppendCoordinateVec.At(proof.Inhabit(x, isVec), t),
														nat_arith.Add1.At(n)))
											}))
										d.Show(
											"the limit at n on the slices",
											By(
												sliceContinuity,
												dominated,
												pointwise,
												limits.At(
													d.TermAs[Fun[Nat, Fun[Fun[Nat, Real], Real]]](
														"λk:num. λx:(num → real). h(k, «append»(x, t))"),
													d.TermAs[Fun[Fun[Nat, Real], Real]]("λx:(num → real). f(«append»(x, t))"),
													d.TermAs[Real]("C / (&1 + t ^ 2)"))))
									}))
								c.Show(
									"dominated convergence on the line",
									Simp(Fwd(VecIntegralDef), Fwd(lebesgue_integral.LebesgueIntegralEq)),
									By(
										each,
										converging,
										lebesgue_riemann.ArctanIntegralScale.At(c.TermAs[Real]("C * π ^ n")),
										lebesgue_measure.LebesgueMeasureOn,
										integral_convergence.DominatedConvergence.At(
											reals,
											lebesgue,
											μ,
											c.TermAs[Fun2[Nat, Real, Real]]("λk:num. «sliceIntegral»(h(k))"),
											c.TermAs[Fun[Real, Real]]("«sliceIntegral»(f)"),
											c.TermAs[Fun[Real, Real]]("λt:real. C * π ^ n * (&1 / (&1 + t ^ 2))"))))
							}))))
				})
		})
	}),
})}

// IntegralAdd — the integral of a sum of two functions of rapid decay is
// the sum of their integrals. By induction on n, for every pair of functions
// at once: over ℝ⁰ both sides are values at the zero vector; over ℝⁿ⁺¹ the
// slices of g and h decrease rapidly and their slice integrals are Lebesgue
// integrable in t (RapidSliceIntegral), so at every t the slice integral of
// g + h is the sum of theirs by the hypothesis at n, and the integral on
// the line, the general integral at the Lebesgue measure, adds the two.
var IntegralAdd = integralAddThm{family.Add(registry.ProofEntry{
	Name: "IntegralAdd",
	Key:  "prop_86c210160d1f565c",
	Reading: "«rapid» is load-bearing: at n = 1, g ≡ 1 has an infinite positive part, read as 0, and " +
		"with h a continuous bump between −1 and 0 of integral −1/2 the left side is 0 and the right −1/2.",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. ∀g h:((num → real) → real).",
		Hypotheses: []string{
			"«rapid»(n, g)",
			"«rapid»(n, h)",
		},
		Conclusion: "vec_integral⟨n⟩(λx:(num → real). g(x) + h(x)) = " +
			"vec_integral⟨n⟩(g) + vec_integral⟨n⟩(h)",
	}, func(a *Argument, n *Expr[Nat]) {
		// g and h stay inside the property: the step reads the hypothesis
		// at the slices of the two functions.
		a.Induct(n)
		a.Base(
			"over ℝ⁰ both sides are values at the zero vector",
			Simp(Fwd(VecIntegralDef)),
			Basic())
		a.Step(
			"over ℝⁿ⁺¹ both sides integrate over t the slice integrals over ℝⁿ",
			func(b *Argument, ih Fact) {
				g := b.FixAs[Fun[Fun[Nat, Real], Real]]("g")
				h := b.FixAs[Fun[Fun[Nat, Real], Real]]("h")
				// suc(n) read as n + 1, the dimension RapidSliceIntegral is stated at.
				rapid := b.Simplified(b.Assume(), Fwd(nat_arith.Add1))
				slicesG := b.Have(
					"the slices of g decrease rapidly, and its slice integral is Lebesgue integrable in t",
					"(∀t:real. «rapid»(n, λx:(num → real). g(«append»(x, t)))) ∧ "+
						"lebesgue_integrable(λt:real. vec_integral⟨n⟩(λx:(num → real). g(«append»(x, t))))",
					By(rapid, RapidSliceIntegral.At(n, g)))
				slicesH := b.Have(
					"and so do those of h",
					"(∀t:real. «rapid»(n, λx:(num → real). h(«append»(x, t)))) ∧ "+
						"lebesgue_integrable(λt:real. vec_integral⟨n⟩(λx:(num → real). h(«append»(x, t))))",
					By(rapid, RapidSliceIntegral.At(n, h)))
				sums := b.Have(
					"at every t the slice integral of g + h is the sum of theirs, by the hypothesis at n",
					"∀t:real. "+
						"    vec_integral⟨n⟩(λx:(num → real). g(«append»(x, t)) + h(«append»(x, t))) = "+
						"    vec_integral⟨n⟩(λx:(num → real). g(«append»(x, t))) + "+
						"    vec_integral⟨n⟩(λx:(num → real). h(«append»(x, t)))",
					By(ih, slicesG, slicesH))
				b.Show(
					"and the integral on the line, at the Lebesgue measure, adds the two integrable slice integrals",
					Simp(Fwd(VecIntegralDef), Fwd(sums), Fwd(lebesgue_integral.LebesgueIntegralEq)),
					By(
						slicesG,
						slicesH,
						lebesgue_measure.LebesgueMeasureOn,
						lebesgue_integral.LebesgueIntegrableIff.At(
							b.TermAs[Fun[Real, Real]]("λt:real. vec_integral⟨n⟩(λx:(num → real). g(«append»(x, t)))")),
						lebesgue_integral.LebesgueIntegrableIff.At(
							b.TermAs[Fun[Real, Real]]("λt:real. vec_integral⟨n⟩(λx:(num → real). h(«append»(x, t)))")),
						measure_integral.IntegralAdd))
			})
	}),
})}

// IntegralSum — the integral of a finite sum is the sum of the integrals.
var IntegralSum = integralSumThm{family.Add(registry.ProofEntry{
	Name:    "IntegralSum",
	Key:     "prop_675ce117c291ec3c",
	Reading: "At N = 0 both sides are 0, the integral of the zero function.",
	Deps:    []registry.EntryLike{IntegralAdd, IntegralCongruence},
	Build: family.Card(Statement{
		Binders: "∀n N:num. ∀h:(num → (num → real) → real).",
		Hypotheses: []string{
			"∀i:num. i < N ⇒ «rapid»(n, h(i))",
		},
		Conclusion: "vec_integral⟨n⟩(λx:(num → real). Σ_{i<N} h(i)(x)) = Σ_{i<N} vec_integral⟨n⟩(h(i))",
	},
		"induction on N with IntegralAdd, a finite sum of continuous functions of rapid decay being "+
			"one; the zero function integrates to 0 (induction on n, lebesgue_integral of the zero function)"),
})}

// IntegralMono — the integral is monotone.
var IntegralMono = integralMonoThm{family.Add(registry.ProofEntry{
	Name: "IntegralMono",
	Key:  "prop_ef8a09944381051b",
	Reading: "«rapid»(n, h) is load-bearing: at n = 1 a bump g with 0 ≤ " +
		"g ≤ 1 and positive integral lies below h ≡ 1, whose integral reads 0.",
	Deps: []registry.EntryLike{
		VecIntegralDef,
		RapidSliceIntegral,
		measure_integral.IntegralMono,
		lebesgue_integral.LebesgueIntegrableIff,
		lebesgue_integral.LebesgueIntegralEq,
	},
	Build: family.Card(Statement{
		Binders: "∀n:num. ∀g h:((num → real) → real).",
		Hypotheses: []string{
			"«rapid»(n, g)",
			"«rapid»(n, h)",
			"∀x:(num → real). vec⟨n⟩(x) ⇒ g(x) ≤ h(x)",
		},
		Conclusion: "vec_integral⟨n⟩(g) ≤ vec_integral⟨n⟩(h)",
	},
		"induction on n: the slice integrals compare at every t by the induction hypothesis and are "+
			"integrable (RapidSliceIntegral), and measure_integral.IntegralMono, read on the line through "+
			"lebesgue_integral.LebesgueIntegrableIff and LebesgueIntegralEq, compares their integrals"),
})}

// IntegralProduct — the integral of a product of functions of separate
// coordinates is the product of their integrals.
var IntegralProduct = integralProductThm{family.Add(registry.ProofEntry{
	Name: "IntegralProduct",
	Key:  "prop_3d1aea1786c7520c",
	Reading: "No hypothesis: each slice of such a product is a multiple of a " +
		"product of the same kind, and the Lebesgue integral of a multiple is the " +
		"multiple of the integral at every function (IntegralScale at n = 1), so " +
		"every level of the iterated integral factors. At n = 0 both sides are 1.",
	Deps: []registry.EntryLike{
		VecIntegralDef,
		IntegralCongruence,
		IntegralScale,
	},
	Build: family.Card(
		"∀n:num. ∀φ:(num → real → real). "+
			"    vec_integral⟨n⟩( "+
			"        λx:(num → real). module_sum(real_mul, &1, {i:num | i < n}, λi:num. φ(i, x(i)))) = "+
			"    module_sum(real_mul, &1, {i:num | i < n}, λi:num. lebesgue_integral(φ(i)))",
		"induction on n, proving at once vec_integral⟨n⟩(λx. c·Πᵢ φ(i, x(i))) = c·Πᵢ "+
			"lebesgue_integral(φ(i)) for every real c: at n + 1 the slice at t is c·φ(n, "+
			"t) times the product over i < n, «append»(x, t) keeping x's coordinates "+
			"below n, whose integral is c·φ(n, t)·Π_{i<n} lebesgue_integral(φ(i)) by the "+
			"hypothesis at n, and the integral over t of that multiple of φ(n) is the "+
			"multiple of its integral (IntegralScale at n = 1). At n = 0 both sides are c"),
})}
