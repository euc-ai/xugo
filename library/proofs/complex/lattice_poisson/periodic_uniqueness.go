package lattice_poisson

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_abs"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_exp"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_field"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_power_series"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_product"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/measure/borel_function"
	"github.com/euc-ai/xugo/library/proofs/measure/complex_measure_integral"
	"github.com/euc-ai/xugo/library/proofs/measure/measurable_function"
	"github.com/euc-ai/xugo/library/proofs/measure/measure_integral"
	"github.com/euc-ai/xugo/library/proofs/measure/measure_space"
	"github.com/euc-ai/xugo/library/proofs/measure/product_coordinates/linear_change"
	"github.com/euc-ai/xugo/library/proofs/measure/product_coordinates/product_coordinates"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/real/extended_nonneg_real"
	"github.com/euc-ai/xugo/library/proofs/real/rational"
	"github.com/euc-ai/xugo/library/proofs/real/real_archimedean"
	"github.com/euc-ai/xugo/library/proofs/real/real_int"
	"github.com/euc-ai/xugo/library/proofs/real/real_pow"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_sgn_abs"
	"github.com/euc-ai/xugo/library/proofs/real/real_topology"
	"github.com/euc-ai/xugo/library/proofs/real/real_trigonometry"
	"github.com/euc-ai/xugo/library/proofs/sets/measurable_space"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/topology/borel_space"
	"github.com/euc-ai/xugo/library/proofs/topology/continuous"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean_topology"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
)

// CosNearInteger — for 0 < r ≤ 1/2, a number s within a half of an integer
// m at which cos(2πs) is within 2·sin(πr)² of 1 lies within r of m. By
// periodicity and the double angle, 1 − cos(2πs) = 2·sin(π|s − m|)², and the
// sine increases on [0, π/2].
var CosNearInteger = cosNearIntegerThm{family.Add(registry.ProofEntry{
	Name: "CosNearInteger",
	Key:  "prop_a79004e999b298fd",
	Build: family.Theorem(Statement{
		Binders: "∀r s m:real.",
		Hypotheses: []string{
			"&0 < r",
			"r ≤ &1 / &2",
			"integer(m)",
			"|s - m| ≤ &1 / &2",
			"&1 - cos(&2 * π * s) < &2 * sin(π * r) ^ 2",
		},
		Conclusion: "|s - m| < r",
	}, func(a *Argument, r, s, m *Expr[Real], h Fact) {
		hyp := a.Conjuncts(
			h,
			"r is positive",
			"r is at most a half",
			"m is an integer",
			"s lies within a half of m",
			"cos(2πs) lies near 1")
		periodic := a.Have(
			"the cosine of 2πs repeats at the integer m",
			"cos(&2 * π * s) = cos(&2 * π * (s - m))",
			ByArith(hyp[2], real_trigonometry.CosPeriodicInteger.At(a.TermAs[Real]("&2 * π * (s - m)"), m)))
		double := a.Have(
			"the double angle",
			"cos(&2 * π * (s - m)) = &1 - &2 * sin(π * (s - m)) ^ 2",
			ByArith(
				real_trigonometry.CosAdd.At(a.TermAs[Real]("π * (s - m)"), a.TermAs[Real]("π * (s - m)")),
				real_trigonometry.SinSquareAddCosSquare.At(a.TermAs[Real]("π * (s - m)"))))
		even := a.Have(
			"the square of the sine does not see the sign of s − m",
			"sin(π * |s - m|) ^ 2 = sin(π * (s - m)) ^ 2",
			Derive(func(b *Argument) {
				b.Cases(b.TermAs[Bool]("&0 ≤ s - m"))
				b.When(
					"for s − m ≥ 0 the two arguments agree",
					func(c *Argument, nonnegative Fact) {
						c.Show(
							"|s − m| is s − m",
							ByArith(nonnegative))
					})
				b.Otherwise(
					"for s − m < 0 it is the sine at −π(s − m), and the sine is odd",
					func(c *Argument, negative Fact) {
						reflected := c.Have(
							"π|s − m| is −π(s − m)",
							"sin(π * |s - m|) = sin(-(π * (s - m)))",
							ByArith(negative))
						c.Show(
							"a square does not see the sign",
							reflected.Rw(),
							Simp(Fwd(real_trigonometry.SinNeg)),
							ByArith())
					})
			}))
		small := a.Have(
			"so the sine at π|s − m| is smaller than at πr",
			"sin(π * |s - m|) ^ 2 < sin(π * r) ^ 2",
			ByArith(periodic, double, even, hyp[4]))
		a.Cases(a.TermAs[Bool]("r < |s - m|"))
		a.When(
			"beyond r the sine, increasing on [0, π/2], would be larger",
			func(b *Argument, beyond Fact) {
				b.Show(
					"impossible",
					ByArith(
						hyp[3],
						beyond,
						hyp[0],
						small,
						real_trigonometry.PiBounds,
						real_trigonometry.SinPositivePi.At(b.TermAs[Real]("π * r")),
						real_trigonometry.SinStrictlyIncreasingHalfPi.At(
							b.TermAs[Real]("π * r"),
							b.TermAs[Real]("π * |s - m|"))))
			})
		a.Otherwise(
			"and at r itself the two sines would be equal",
			func(b *Argument, within Fact) {
				b.Show(
					"so |s − m| < r",
					ByArith(within, small))
			})
	}),
})}

// CoordinatewiseContinuous — a real function on ℝⁿ whose values at x are
// within any ε of its values at the points within some r of x in each of the
// first n coordinates is continuous on ℝⁿ: each coordinate of y − x is at most
// its norm.
var CoordinatewiseContinuous = coordinatewiseContinuousThm{family.Add(registry.ProofEntry{
	Name: "CoordinatewiseContinuous",
	Key:  "prop_ac39877ed7fc5fb0",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. ∀h:((num → real) → real).",
		Hypotheses: []string{
			"∀x:(num → real). ∀ε:real. " +
				"    &0 < ε ⇒ " +
				"    ∃r:real. &0 < r ∧ (∀y:(num → real). (∀i:num. i < n ⇒ |x(i) - y(i)| < r) ⇒ |h(x) - h(y)| < ε)",
		},
		Conclusion: "continuous_map(euclidean_topology(n), real_topology, h)",
	}, func(a *Argument, n *Expr[Nat], h *Arrow[Fun[Nat, Real], Real], near Fact) {
		pointwise := a.Have(
			"h is continuous at every point of ℝⁿ",
			Statement{
				Binders:    "∀x:(num → real).",
				Hypotheses: []string{"x ∈ ⋃euclidean_topology(n)"},
				Conclusion: "continuous_map_at(euclidean_topology(n), real_topology, h, x)",
			},
			Simp(Fwd(euclidean_topology.EuclideanSpace)),
			Derive(func(b *Argument) {
				x := b.FixAs[Fun[Nat, Real]]("x")
				inSpace := b.Assume()
				normForm := b.Have(
					"in the ε-δ form of the norm",
					Statement{
						Binders:    "∀ε:real.",
						Hypotheses: []string{"&0 < ε"},
						Conclusion: "∃δ:real. " +
							"    &0 < δ ∧ " +
							"    (∀y:(num → real). vec⟨n⟩(&0, y) ∧ ‖vec_sub(real_sub, y, x)‖_n < δ ⇒ |h(y) - h(x)| < ε)",
					},
					Derive(func(c *Argument) {
						eps := c.FixAs[Real]("ε")
						positive := c.Assume()
						r, radius := c.UnpackAs[Real](GroupPremises(positive, near.At(x, eps)), "r")
						radiusParts := c.Conjuncts(
							radius,
							"r is positive",
							"within r in each coordinate h is within ε")
						within := c.Have(
							"within r in norm, so within r in each coordinate",
							"∀y:(num → real). vec⟨n⟩(&0, y) ∧ ‖vec_sub(real_sub, y, x)‖_n < r ⇒ |h(y) - h(x)| < ε",
							Derive(func(d *Argument) {
								y := d.FixAs[Fun[Nat, Real]]("y")
								ball := d.Assume()
								coordinates := d.Have(
									"each coordinate of y − x is at most its norm",
									"∀i:num. i < n ⇒ |x(i) - y(i)| < r",
									Derive(func(e *Argument) {
										i := e.FixAs[Nat]("i")
										below := e.Assume()
										e.Show(
											"the i-th coordinate",
											ByArith(
												below,
												ball,
												At(euclidean.ComponentLeNorm, n, i, e.TermAs[Fun[Nat, Real]]("vec_sub(real_sub, y, x)")),
												vec_space.VecSubDef.At(e.TermAs[Op[Real]]("real_sub"), y, x, i)))
									}))
								d.Show(
									"so h(y) is within ε of h(x)",
									ByArith(coordinates, radiusParts[1].At(y)))
							}))
						c.Take(r)
						c.Show(
							"δ = r",
							By(radiusParts[0], within))
					}))
				b.Show(
					"continuity at x in the norm",
					By(inSpace, normForm, At(euclidean_topology.ContinuousAtEpsilonDelta, n, h, x)))
			}))
		a.Show(
			"continuous at every point is continuous",
			By(
				pointwise,
				euclidean_topology.EuclideanTopology.At(n),
				continuous.ContinuousIffAt.At(
					a.TermAs[Set[Set[Fun[Nat, Real]]]]("euclidean_topology(n)"),
					a.TermAs[Set[Set[Real]]]("real_topology"),
					h)))
	}),
})}

// EuclideanContinuousMeasurable — a continuous real function on ℝⁿ is Borel
// measurable: a continuous map is a Borel map.
var EuclideanContinuousMeasurable = euclideanContinuousMeasurableThm{family.Add(registry.ProofEntry{
	Name: "EuclideanContinuousMeasurable",
	Key:  "prop_198b9bf3575e0339",
	Build: family.Theorem(Statement{
		Binders:    "∀n:num. ∀h:((num → real) → real).",
		Hypotheses: []string{"continuous_map(euclidean_topology(n), real_topology, h)"},
		Conclusion: "real_measurable({x:num → real | vec⟨n⟩(&0, x)}, borel_sets(euclidean_topology(n)), h)",
	}, func(a *Argument, n *Expr[Nat], h *Arrow[Fun[Nat, Real], Real], continuousMap Fact) {
		a.Show(
			"a continuous map is a Borel map, and a real Borel map on ℝⁿ is measurable",
			By(
				continuousMap,
				euclidean_topology.EuclideanTopology.At(n),
				real_topology.RealTopology,
				borel_space.ContinuousMapBorel.At(
					a.TermAs[Set[Set[Fun[Nat, Real]]]]("euclidean_topology(n)"),
					a.TermAs[Set[Set[Real]]]("real_topology"),
					h),
				borel_space.BorelMapDef,
				euclidean_topology.EuclideanSpace.At(n),
				real_topology.RealSpace,
				measurable_function.RealMeasurableDef))
	}),
})}

// EuclideanContinuousCubeBound — a continuous real function on ℝⁿ is bounded
// on the unit cube: the image of the compact cube is compact.
var EuclideanContinuousCubeBound = euclideanContinuousCubeBoundThm{family.Add(registry.ProofEntry{
	Name: "EuclideanContinuousCubeBound",
	Key:  "prop_ecc857bb3a7ef74f",
	Build: family.Theorem(Statement{
		Binders:    "∀n:num. ∀h:((num → real) → real).",
		Hypotheses: []string{"continuous_map(euclidean_topology(n), real_topology, h)"},
		Conclusion: "∃B:real. ∀x:(num → real). x ∈ «cube» ⇒ |h(x)| ≤ B",
		Abbrev: Abbrev{
			{Name: "cube", Text: "{u:num → real | vec⟨n⟩(&0, u) ∧ (∀i:num. i < n ⇒ &0 ≤ u(i) ∧ u(i) ≤ &1)}"},
		},
	}, func(a *Argument, n *Expr[Nat], h *Arrow[Fun[Nat, Real], Real], continuousMap Fact) {
		compact := a.Have(
			"the image of the compact cube is compact",
			"compact_in(real_topology, image(h, «cube»))",
			By(
				continuousMap,
				euclidean_topology.BoxCompact.At(n, a.TermAs[Real]("&0"), a.TermAs[Real]("&1")),
				At(
					continuous.ImageCompact.Inst(TypeBinder.BindA[Fun[Nat, Real]](), TypeBinder.BindB[Real]()),
					a.TermAs[Set[Set[Fun[Nat, Real]]]]("euclidean_topology(n)"),
					a.TermAs[Set[Set[Real]]]("real_topology"),
					h)))
		B, bounded := a.ObtainAs[Real](
			"so it is bounded",
			"∃B:real. ∀y:real. y ∈ image(h, «cube») ⇒ |y| ≤ B",
			By(compact, real_topology.CompactBounded),
			Named("B"))
		a.Take(B)
		x := a.FixAs[Fun[Nat, Real]]("x")
		inCube := a.Assume()
		value := a.Have(
			"h(x) is a value of h on the cube",
			"h(x) ∈ image(h, «cube»)",
			Simp(Fwd(set_basic.InImage)),
			Derive(func(b *Argument) {
				b.Take(x)
				b.Show(
					"at x itself",
					By(inCube))
			}))
		a.Show(
			"bounded by B",
			By(value, bounded))
	}),
})}

// PhaseMeasurable — the phase x ↦ e^{−2πi⟨x, c⟩} on ℝⁿ is Borel measurable:
// ⟨x, c⟩ is a finite sum of measurable coordinates, and the exponential along
// a line through 0 has continuous parts.
var PhaseMeasurable = phaseMeasurableThm{family.Add(registry.ProofEntry{
	Name: "PhaseMeasurable",
	Key:  "prop_a61c5de927ccc420",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. ∀c:(num → real).",
		Conclusion: "complex_measurable(«space», " +
			"    borel_sets(euclidean_topology(n)), " +
			"    λx:(num → real). exp(-complex_i * complex_of_real(&2 * π * poisson_dot(n, x, c))))",
		Abbrev: Abbrev{
			{Name: "space", Text: "{x:num → real | vec⟨n⟩(&0, x)}"},
		},
	}, func(a *Argument, n *Expr[Nat], c *Arrow[Nat, Real]) {
		space := a.TermAs[Set[Fun[Nat, Real]]]("«space»")
		borel := a.TermAs[Set[Set[Fun[Nat, Real]]]]("borel_sets(euclidean_topology(n))")
		sigma := a.Have(
			"the Borel sets of ℝⁿ form a σ-algebra on it",
			"sigma_algebra_on(«space», borel_sets(euclidean_topology(n)))",
			By(
				euclidean_topology.EuclideanSpace.At(n),
				borel_space.BorelSigmaAlgebra.At(a.TermAs[Set[Set[Fun[Nat, Real]]]]("euclidean_topology(n)"))))
		terms := a.Have(
			"each term x(j)·c(j) of ⟨x, c⟩ is measurable",
			Statement{
				Binders:    "∀j:num.",
				Hypotheses: []string{"j < n"},
				Conclusion: "real_measurable(«space», " +
					"    borel_sets(euclidean_topology(n)), " +
					"    λx:(num → real). x(j) * c(j))",
			},
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				b.Assume()
				b.Show(
					"a coordinate times a constant",
					By(
						sigma,
						product_coordinates.CoordinateMeasurable.At(n, j),
						measurable_function.RealMeasurableConst.Inst[Fun[Nat, Real]]().At(
							space, borel, b.TermAs[Real]("c(j)")),
						measurable_function.RealMeasurableMul.At(
							space,
							borel,
							b.TermAs[Fun[Fun[Nat, Real], Real]]("λx:(num → real). x(j)"),
							b.TermAs[Fun[Fun[Nat, Real], Real]]("λx:(num → real). c(j)"))))
			}))
		dot := a.Have(
			"so is ⟨x, c⟩",
			"real_measurable(«space», "+
				"    borel_sets(euclidean_topology(n)), "+
				"    λx:(num → real). poisson_dot(n, x, c))",
			Simp(Fwd(PoissonDotDef)),
			By(
				sigma,
				terms,
				measurable_function.RealMeasurableSum.At(
					space,
					borel,
					a.TermAs[Fun[Nat, Fun[Fun[Nat, Real], Real]]]("λj:num. λx:(num → real). x(j) * c(j)"),
					n)))
		line := a.Have(
			"the phase is the exponential along the line through −2πi",
			"(λx:(num → real). exp(-complex_i * complex_of_real(&2 * π * poisson_dot(n, x, c)))) = "+
				"(λx:(num → real). "+
				"    exp(complex_of_real(poisson_dot(n, x, c)) * (-complex_i * complex_of_real(&2 * π))))",
			Funext(),
			Derive(func(b *Argument) {
				b.FixAs[Fun[Nat, Real]]("x")
				b.Show(
					"the real factor 2π⟨x, c⟩ splits",
					ByArith(Scaled(
						b.TermAs[Complex]("-complex_i"),
						complex_field.OfRealMul.At(b.TermAs[Real]("&2 * π"), b.TermAs[Real]("poisson_dot(n, x, c)")))))
			}))
		realPart := a.TermAs[Fun[Real, Real]](
			"λt:real. re(exp(complex_of_real(t) * (-complex_i * complex_of_real(&2 * π))))")
		imaginaryPart := a.TermAs[Fun[Real, Real]](
			"λt:real. im(exp(complex_of_real(t) * (-complex_i * complex_of_real(&2 * π))))")
		dotMap := a.TermAs[Fun[Fun[Nat, Real], Real]]("λx:(num → real). poisson_dot(n, x, c)")
		a.Show(
			"its parts are continuous functions of the measurable ⟨x, c⟩",
			line.Rw(),
			Simp(Fwd(complex_measure_integral.ComplexMeasurableDef)),
			By(
				dot,
				ExpLineContinuous.At(a.TermAs[Complex]("-complex_i * complex_of_real(&2 * π)")),
				borel_function.ContinuousBorelMeasurable.At(realPart),
				borel_function.ContinuousBorelMeasurable.At(imaginaryPart),
				At(borel_function.RealMeasurableCompose.Inst[Fun[Nat, Real]](), space, borel, dotMap, realPart),
				borel_function.RealMeasurableCompose.At(
					space, borel, dotMap, imaginaryPart)))
	}),
})}

// CubeIntegrable — a measurable complex function on ℝⁿ bounded on the unit
// cube, cut off to the cube, is integrable: it is measurable because the cube
// is Borel, and dominated by the constant bound on the cube, whose measure is 1.
var CubeIntegrable = cubeIntegrableThm{family.Add(registry.ProofEntry{
	Name: "CubeIntegrable",
	Key:  "prop_3719407df28e5ff1",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. ∀g:((num → real) → complex). ∀B:real.",
		Hypotheses: []string{
			"complex_measurable(«space», borel_sets(euclidean_topology(n)), g)",
			"∀x:(num → real). x ∈ «cube» ⇒ |g(x)| ≤ B",
		},
		Conclusion: "complex_integrable(«space», " +
			"    borel_sets(euclidean_topology(n)), " +
			"    product_lebesgue(n), " +
			"    «cut»)",
		Abbrev: Abbrev{
			{Name: "space", Text: "{x:num → real | vec⟨n⟩(&0, x)}"},
			{Name: "cube", Text: "{u:num → real | vec⟨n⟩(&0, u) ∧ (∀i:num. i < n ⇒ &0 ≤ u(i) ∧ u(i) ≤ &1)}"},
			{Name: "cut", Text: "λx:(num → real). COND((∀j:num. j < n ⇒ &0 ≤ x(j) ∧ x(j) ≤ &1), g(x), &0)"},
		},
	}, func(
		a *Argument,
		n *Expr[Nat],
		g *Arrow[Fun[Nat, Real], Complex],
		B *Expr[Real],
		measurable, bounded Fact,
	) {
		space := a.TermAs[Set[Fun[Nat, Real]]]("«space»")
		borelSets := a.TermAs[Set[Set[Fun[Nat, Real]]]]("borel_sets(euclidean_topology(n))")
		measure := a.TermAs[Fun[Set[Fun[Nat, Real]], extended_nonneg_real.ExtendedNonnegReal]](
			"product_lebesgue(n)")
		sigma := a.Have(
			"the Borel sets form a σ-algebra on ℝⁿ",
			"sigma_algebra_on(«space», borel_sets(euclidean_topology(n)))",
			By(
				euclidean_topology.EuclideanSpace.At(n),
				borel_space.BorelSigmaAlgebra.At(a.TermAs[Set[Set[Fun[Nat, Real]]]]("euclidean_topology(n)"))))
		onCube := a.Have(
			"the parts of g cut off to the Borel cube are measurable",
			"real_measurable(«space», "+
				"    borel_sets(euclidean_topology(n)), "+
				"    λx:(num → real). COND(x ∈ «cube», re(g(x)), &0)) ∧ "+
				"real_measurable(«space», "+
				"    borel_sets(euclidean_topology(n)), "+
				"    λx:(num → real). COND(x ∈ «cube», im(g(x)), &0))",
			By(
				linear_change.ClosedCubeBorel.At(n),
				euclidean_topology.UnitCubeDef.At(n),
				sigma,
				measurable,
				complex_measure_integral.ComplexMeasurableDef,
				measurable_function.RealMeasurableOnEvent.At(
					space,
					borelSets,
					a.TermAs[Set[Fun[Nat, Real]]]("«cube»"),
					a.TermAs[Fun[Fun[Nat, Real], Real]]("λx:(num → real). re(g(x))")),
				measurable_function.RealMeasurableOnEvent.At(
					space,
					borelSets,
					a.TermAs[Set[Fun[Nat, Real]]]("«cube»"),
					a.TermAs[Fun[Fun[Nat, Real], Real]]("λx:(num → real). im(g(x))"))))
		agree := a.Have(
			"on ℝⁿ they are the parts of the cut-off",
			Statement{
				Binders:    "∀x:(num → real).",
				Hypotheses: []string{"x ∈ «space»"},
				Conclusion: "COND(x ∈ «cube», re(g(x)), &0) = re(«cut»(x)) ∧ " +
					"COND(x ∈ «cube», im(g(x)), &0) = im(«cut»(x))",
			},
			Derive(func(b *Argument) {
				b.FixAs[Fun[Nat, Real]]("x")
				inSpace := b.Assume()
				b.Cases(b.TermAs[Bool]("∀j:num. j < n ⇒ &0 ≤ x(j) ∧ x(j) ≤ &1"))
				b.When(
					"in the cube both are the parts of g(x)",
					func(c *Argument, inside Fact) {
						c.Show(
							"both are the parts of g(x)",
							By(inside, inSpace))
					})
				b.Otherwise(
					"off the cube both vanish",
					func(c *Argument, outside Fact) {
						c.Show(
							"both vanish",
							By(outside, complex_field.PartsOfReal.At(c.TermAs[Real]("&0"))))
					})
			}))
		cutMeasurable := a.Have(
			"so the cut-off is measurable",
			"complex_measurable(«space», borel_sets(euclidean_topology(n)), «cut»)",
			Simp(
				Fwd(complex_measure_integral.ComplexMeasurableDef),
				Fwd(measurable_function.RealMeasurableDef)),
			By(
				onCube,
				agree,
				measurable_function.RealMeasurableDef,
				measurable_space.MeasurableCongruence.At(
					space,
					borelSets,
					a.TermAs[Set[Real]]("𝕌"),
					a.TermAs[Set[Set[Real]]]("borel_sets(real_topology)"),
					a.TermAs[Fun[Fun[Nat, Real], Real]]("λx:(num → real). COND(x ∈ «cube», re(g(x)), &0)"),
					a.TermAs[Fun[Fun[Nat, Real], Real]]("λx:(num → real). re(«cut»(x))")),
				measurable_space.MeasurableCongruence.At(
					space,
					borelSets,
					a.TermAs[Set[Real]]("𝕌"),
					a.TermAs[Set[Set[Real]]]("borel_sets(real_topology)"),
					a.TermAs[Fun[Fun[Nat, Real], Real]]("λx:(num → real). COND(x ∈ «cube», im(g(x)), &0)"),
					a.TermAs[Fun[Fun[Nat, Real], Real]]("λx:(num → real). im(«cut»(x))"))))
		lebesgue := product_coordinates.ProductLebesgueMeasureOn.At(n)
		cube := a.Have(
			"the unit cube is Borel, of measure 1",
			"«cube» ∈ borel_sets(euclidean_topology(n)) ∧ product_lebesgue(n, «cube») ≠ extended_infinity",
			By(
				euclidean_topology.UnitCubeDef.At(n),
				linear_change.ClosedCubeBorel.At(n),
				linear_change.ClosedUnitCubeMeasure.At(n),
				extended_nonneg_real.OfRealNotInfinity))
		majorant := a.TermAs[Fun[Fun[Nat, Real], Real]]("λx:(num → real). COND(x ∈ «cube», |B|, &0)")
		indicator := a.Have(
			"the bound |B| on the cube is integrable",
			"real_integrable(«space», "+
				"    borel_sets(euclidean_topology(n)), "+
				"    product_lebesgue(n), "+
				"    λx:(num → real). COND(x ∈ «cube», |B|, &0))",
			By(
				lebesgue,
				cube,
				measure_integral.IntegrableIndicator.At(
					space,
					borelSets,
					measure,
					a.TermAs[Set[Fun[Nat, Real]]]("«cube»"),
					a.TermAs[Real]("|B|"))))
		dominated := a.Have(
			"the cut-off is at most |B| on the cube and vanishes off it",
			"∀x:(num → real). x ∈ «space» ⇒ |«cut»(x)| ≤ COND(x ∈ «cube», |B|, &0)",
			Derive(func(b *Argument) {
				x := b.FixAs[Fun[Nat, Real]]("x")
				inSpace := b.Assume()
				b.Cases(b.TermAs[Bool]("∀j:num. j < n ⇒ &0 ≤ x(j) ∧ x(j) ≤ &1"))
				b.When(
					"in the cube g(x) is bounded by B",
					func(c *Argument, inside Fact) {
						c.Show(
							"so the bound holds",
							ByArith(
								inside,
								c.Have(
									"|g(x)| ≤ B",
									"|g(x)| ≤ B",
									By(inSpace, inside, bounded.At(x))),
								c.Have(
									"x lies in the cube",
									"x ∈ «cube»",
									By(inSpace, inside))))
					})
				b.Otherwise(
					"off the cube the cut-off is 0",
					func(c *Argument, outside Fact) {
						zero := c.Have(
							"the cut-off vanishes",
							"«cut»(x) = &0",
							By(outside))
						c.Show(
							"and |0| = 0",
							zero.Rw(),
							ByArith(complex_abs.AbsOfReal.At(c.TermAs[Real]("&0")), real_sgn_abs.AbsNonneg.At(B)))
					})
			}))
		a.Show(
			"measurable, and dominated by an integrable bound",
			By(
				lebesgue,
				cutMeasurable,
				indicator,
				dominated,
				measure_space.AEOfEverywhere.At(
					space,
					borelSets,
					measure,
					a.TermAs[Set[Fun[Nat, Real]]]("λx:(num → real). |«cut»(x)| ≤ COND(x ∈ «cube», |B|, &0)")),
				complex_measure_integral.ComplexIntegrableDominated.At(
					space,
					borelSets,
					measure,
					a.TermAs[Fun[Fun[Nat, Real], Complex]]("«cut»"),
					majorant)))
	}),
})}

// CoefficientIntegrable — for a function f on ℝⁿ continuous in the
// coordinates, f(y)·e^{−2πi⟨y, c⟩} cut off to the unit cube is integrable:
// the parts and the modulus of f are continuous on ℝⁿ, so f is measurable and
// bounded on the cube, and the phase is measurable of modulus one
// (CubeIntegrable).
var CoefficientIntegrable = coefficientIntegrableThm{family.Add(registry.ProofEntry{
	Name: "CoefficientIntegrable",
	Key:  "prop_5d33f3dfe3983c09",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. ∀f:((num → real) → complex). ∀c:(num → real).",
		Hypotheses: []string{
			"∀x:(num → real). ∀ε:real. " +
				"    &0 < ε ⇒ " +
				"    ∃r:real. &0 < r ∧ (∀y:(num → real). (∀i:num. i < n ⇒ |x(i) - y(i)| < r) ⇒ |f(x) - f(y)| < ε)",
		},
		Conclusion: "complex_integrable(«space», " +
			"    borel_sets(euclidean_topology(n)), " +
			"    product_lebesgue(n), " +
			"    λy:(num → real). COND((∀j:num. j < n ⇒ &0 ≤ y(j) ∧ y(j) ≤ &1), f(y) * «phase»(y), &0))",
		Abbrev: Abbrev{
			{Name: "space", Text: "{x:num → real | vec⟨n⟩(&0, x)}"},
			{Name: "cube", Text: "{u:num → real | vec⟨n⟩(&0, u) ∧ (∀i:num. i < n ⇒ &0 ≤ u(i) ∧ u(i) ≤ &1)}"},
			{Name: "phase", Text: "λy:(num → real). " +
				"    exp(-complex_i * complex_of_real(&2 * π * poisson_dot(n, y, c)))"},
		},
	}, func(
		a *Argument,
		n *Expr[Nat],
		f *Arrow[Fun[Nat, Real], Complex],
		c *Arrow[Nat, Real],
		near Fact,
	) {
		transfer := a.Have(
			"a function that moves no more than f is continuous in the coordinates as f is",
			Statement{
				Binders:    "∀h:((num → real) → real).",
				Hypotheses: []string{"∀x y:(num → real). |h(x) - h(y)| ≤ |f(x) - f(y)|"},
				Conclusion: "∀x:(num → real). ∀ε:real. " +
					"    &0 < ε ⇒ " +
					"    ∃r:real. &0 < r ∧ (∀y:(num → real). (∀i:num. i < n ⇒ |x(i) - y(i)| < r) ⇒ |h(x) - h(y)| < ε)",
			},
			Derive(func(b *Argument) {
				b.FixAs[Fun[Fun[Nat, Real], Real]]("h")
				dominated := b.Assume()
				x := b.FixAs[Fun[Nat, Real]]("x")
				eps := b.FixAs[Real]("ε")
				positive := b.Assume()
				r, radius := b.UnpackAs[Real](GroupPremises(positive, near.At(x, eps)), "r")
				b.Take(r)
				b.Show(
					"the radius that serves f serves h",
					ByArith(radius, dominated))
			}))
		realPart := a.TermAs[Fun[Fun[Nat, Real], Real]]("λx:(num → real). re(f(x))")
		imaginaryPart := a.TermAs[Fun[Fun[Nat, Real], Real]]("λx:(num → real). im(f(x))")
		modulus := a.TermAs[Fun[Fun[Nat, Real], Real]]("λx:(num → real). |f(x)|")
		continuousParts := a.Have(
			"the parts and the modulus of f are continuous on ℝⁿ",
			"continuous_map(euclidean_topology(n), real_topology, λx:(num → real). re(f(x))) ∧ "+
				"continuous_map(euclidean_topology(n), real_topology, λx:(num → real). im(f(x))) ∧ "+
				"continuous_map(euclidean_topology(n), real_topology, λx:(num → real). |f(x)|)",
			By(
				transfer.At(realPart),
				transfer.At(imaginaryPart),
				transfer.At(modulus),
				complex_abs.PartsNonexpanding,
				complex_abs.AbsTriangleReverse,
				CoordinatewiseContinuous))
		measurable := a.Have(
			"so f is measurable",
			"complex_measurable(«space», borel_sets(euclidean_topology(n)), f)",
			By(
				continuousParts,
				EuclideanContinuousMeasurable.At(n, realPart),
				EuclideanContinuousMeasurable.At(n, imaginaryPart),
				complex_measure_integral.ComplexMeasurableDef))
		B, bound := a.ObtainAs[Real](
			"and bounded on the cube",
			"∃B:real. ∀x:(num → real). x ∈ «cube» ⇒ ||f(x)|| ≤ B",
			By(continuousParts, EuclideanContinuousCubeBound.At(n, modulus)),
			Named("B"))
		productBound := a.Have(
			"the phase has modulus one, so f times the phase is bounded on the cube",
			"∀x:(num → real). x ∈ «cube» ⇒ |f(x) * «phase»(x)| ≤ B",
			Derive(func(b *Argument) {
				x := b.FixAs[Fun[Nat, Real]]("x")
				inCube := b.Assume()
				unit := b.Have(
					"the phase has modulus one",
					"|«phase»(x)| = &1",
					Derive(func(d *Argument) {
						turned := d.Have(
							"−i·2π⟨x, c⟩ is i times the real −2π⟨x, c⟩",
							"-complex_i * complex_of_real(&2 * π * poisson_dot(n, x, c)) = "+
								"complex_i * complex_of_real(-(&2 * π * poisson_dot(n, x, c)))",
							Simp(Fwd(complex_field.OfRealNeg)),
							ByArith())
						d.Show(
							"e^{iθ} has modulus one",
							turned.Rw(),
							By(complex_exp.AbsExpIOfReal.At(d.TermAs[Real]("-(&2 * π * poisson_dot(n, x, c))"))))
					}))
				b.Show(
					"the modulus of a product",
					ByArith(
						inCube,
						bound.At(x),
						unit,
						complex_abs.AbsMul.At(b.TermAs[Complex]("f(x)"), b.TermAs[Complex]("«phase»(x)")),
						complex_abs.AbsNonneg.At(b.TermAs[Complex]("f(x)"))))
			}))
		phase := a.TermAs[Fun[Fun[Nat, Real], Complex]]("«phase»")
		productMeasurable := a.Have(
			"f times the phase is measurable",
			"complex_measurable(«space», "+
				"    borel_sets(euclidean_topology(n)), "+
				"    λy:(num → real). f(y) * «phase»(y))",
			By(
				measurable,
				euclidean_topology.EuclideanSpace.At(n),
				borel_space.BorelSigmaAlgebra.At(a.TermAs[Set[Set[Fun[Nat, Real]]]]("euclidean_topology(n)")),
				PhaseMeasurable.At(n, c),
				complex_measure_integral.ComplexMeasurableMul.At(
					a.TermAs[Set[Fun[Nat, Real]]]("«space»"),
					a.TermAs[Set[Set[Fun[Nat, Real]]]]("borel_sets(euclidean_topology(n))"),
					f,
					phase)))
		a.Show(
			"a measurable function bounded on the cube, cut off to it",
			By(
				productMeasurable,
				productBound,
				CubeIntegrable.At(
					n,
					a.TermAs[Fun[Fun[Nat, Real], Complex]]("λy:(num → real). f(y) * «phase»(y)"),
					B)))
	}),
})}

// CosAsPhases — cos 2π(s − t) is the average of e^{2πis}e^{−2πit} and its
// conjugate e^{−2πis}e^{2πit}: Euler's formula at the four angles, the
// cosine even and the sine odd, and the cosine of a difference.
var CosAsPhases = cosAsPhasesThm{family.Add(registry.ProofEntry{
	Name: "CosAsPhases",
	Key:  "prop_1e6e0e408ca41657",
	Build: family.Theorem(
		"∀s t:real. "+
			"    complex_of_real(cos(&2 * π * (s - t))) = "+
			"    (exp(complex_i * complex_of_real(&2 * π * s)) * "+
			"        exp(complex_i * complex_of_real(&2 * π * -t)) + "+
			"        exp(complex_i * complex_of_real(&2 * π * -s)) * "+
			"        exp(complex_i * complex_of_real(&2 * π * t))) / "+
			"    &2",
		func(a *Argument, s, t *Expr[Real]) {
			angleS, angleT := a.TermAs[Real]("&2 * π * s"), a.TermAs[Real]("&2 * π * t")
			identities := a.Conjuncts(
				a.Have(
					"the cosine of the difference, the cosine even and the sine odd",
					"cos(&2 * π * (s - t)) = cos(&2 * π * s) * cos(&2 * π * t) + sin(&2 * π * s) * sin(&2 * π * t) ∧ "+
						"cos(&2 * π * -t) = cos(&2 * π * t) ∧ "+
						"sin(&2 * π * -t) = -sin(&2 * π * t) ∧ "+
						"cos(&2 * π * -s) = cos(&2 * π * s) ∧ "+
						"sin(&2 * π * -s) = -sin(&2 * π * s)",
					ByArith(
						real_trigonometry.CosNeg.At(angleT),
						real_trigonometry.SinNeg.At(angleT),
						real_trigonometry.CosNeg.At(angleS),
						real_trigonometry.SinNeg.At(angleS),
						real_trigonometry.CosSub.At(angleS, angleT))),
				"cos 2π(s − t) = cos 2πs cos 2πt + sin 2πs sin 2πt",
				"cos(−2πt) = cos 2πt",
				"sin(−2πt) = −sin 2πt",
				"cos(−2πs) = cos 2πs",
				"sin(−2πs) = −sin 2πs")
			a.Show(
				"Euler's formula at each angle, and i² = −1",
				Simp(Fwd(complex_exp.EulerOfReal)),
				identities[0].Rw(),
				identities[1].Rw(),
				identities[2].Rw(),
				identities[3].Rw(),
				identities[4].Rw(),
				Simp(Fwd(complex_field.OfRealAdd), Fwd(complex_field.OfRealMul), Fwd(complex_field.OfRealNeg)),
				ByArith(complex_field.ISquared))
		}),
})}

// KernelAnnihilated — if all integer Fourier coefficients of a function f,
// continuous in the coordinates, vanish, then f integrates to 0 over the unit
// cube against every power of the cosine kernel a + b·Σ_{j<n} cos 2π(x_j − y_j).
// The multipliers u for which every f·u·e^{−2πi⟨y, k⟩} integrates to 0 over
// the cube contain 1 (the coefficients), are closed under linear combinations
// and under multiplication by e^{2πi⟨y, m⟩}, which shifts the frequency; a
// cosine is the average of two such phases, so they are closed under
// multiplication by the kernel, and by induction contain its powers.
var KernelAnnihilated = kernelAnnihilatedThm{family.Add(registry.ProofEntry{
	Name: "KernelAnnihilated",
	Key:  "prop_fb27822012785163",
	Build: family.Sections(Statement{
		Binders: "∀n:num. ∀f:((num → real) → complex). ∀x:(num → real). ∀a b:real. ∀m:num.",
		Hypotheses: []string{
			"∀w:(num → real). ∀ε:real. " +
				"    &0 < ε ⇒ " +
				"    ∃r:real. &0 < r ∧ (∀y:(num → real). (∀i:num. i < n ⇒ |w(i) - y(i)| < r) ⇒ |f(w) - f(y)| < ε)",
			"∀k:(num → int). k ∈ poisson_indices(n) ⇒ poisson_coef(n, f, k) = &0",
		},
		Conclusion: "complex_integrable(«space», " +
			"    borel_sets(euclidean_topology(n)), " +
			"    product_lebesgue(n), " +
			"    «kernel») ∧ " +
			"complex_measure_integral(«space», " +
			"    borel_sets(euclidean_topology(n)), " +
			"    product_lebesgue(n), " +
			"    «kernel») = " +
			"&0",
		Abbrev: Abbrev{
			{Name: "space", Text: "{v:num → real | vec⟨n⟩(&0, v)}"},
			{Name: "kernel", Text: "λy:(num → real). " +
				"    COND((∀j:num. j < n ⇒ &0 ≤ y(j) ∧ y(j) ≤ &1), " +
				"        f(y) * complex_of_real((a + b * Σ_{j<n} cos(&2 * π * (x(j) - y(j)))) ^ m), " +
				"        &0)"},
			{Name: "phase", Text: "λk:(num → int). λy:(num → real). " +
				"    exp(-complex_i * complex_of_real(&2 * π * poisson_dot(n, y, λj:num. real_of_int(k(j)))))"},
			{Name: "cut", Text: "λu:((num → real) → complex). λk:(num → int). λy:(num → real). " +
				"    COND((∀j:num. j < n ⇒ &0 ≤ y(j) ∧ y(j) ≤ &1), f(y) * u(y) * «phase»(k, y), &0)"},
			{Name: "annihilates", Text: "λu:((num → real) → complex). ∀k:(num → int). " +
				"    k ∈ poisson_indices(n) ⇒ " +
				"    complex_integrable(«space», " +
				"        borel_sets(euclidean_topology(n)), " +
				"        product_lebesgue(n), " +
				"        «cut»(u, k)) ∧ " +
				"    complex_measure_integral(«space», " +
				"        borel_sets(euclidean_topology(n)), " +
				"        product_lebesgue(n), " +
				"        «cut»(u, k)) = " +
				"    &0"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		linear := ctx.Lemma(Statement{
			Binders:    "∀n:num. ∀f u v:((num → real) → complex). ∀α β:complex.",
			Hypotheses: []string{"«annihilates»(u)", "«annihilates»(v)"},
			Conclusion: "«annihilates»(λy:(num → real). α * u(y) + β * v(y))",
		}, func(
			arg *Argument,
			n *Expr[Nat],
			f, u, v *Arrow[Fun[Nat, Real], Complex],
			α, β *Expr[Complex],
			annU, annV Fact,
		) {
			k := arg.FixAs[Fun[Nat, Int]]("k")
			index := arg.Assume()
			split := arg.Have(
				"the cut-off integrand is linear in the multiplier",
				"«cut»(λy:(num → real). α * u(y) + β * v(y), k) = "+
					"(λy:(num → real). α * «cut»(u, k, y) + β * «cut»(v, k, y))",
				Funext(),
				Derive(func(b *Argument) {
					b.FixAs[Fun[Nat, Real]]("y")
					b.Show(
						"in the cube and off it",
						CondRewrite(),
						ByArith())
				}))
			space := arg.TermAs[Set[Fun[Nat, Real]]]("«space»")
			borel := arg.TermAs[Set[Set[Fun[Nat, Real]]]]("borel_sets(euclidean_topology(n))")
			measure := arg.TermAs[Fun[Set[Fun[Nat, Real]], extended_nonneg_real.ExtendedNonnegReal]](
				"product_lebesgue(n)")
			lebesgue := product_coordinates.ProductLebesgueMeasureOn.At(n)
			cutV := arg.TermAs[Fun[Fun[Nat, Real], Complex]]("«cut»(v, k)")
			arg.Show(
				"the integral is linear",
				split.Rw(),
				ByArith(
					lebesgue,
					index,
					annU.At(k),
					annV.At(k),
					complex_measure_integral.ComplexIntegralScale.At(space, borel, measure, cutV, β),
					complex_measure_integral.ComplexIntegralLinear.At(
						space,
						borel,
						measure,
						arg.TermAs[Fun[Fun[Nat, Real], Complex]]("«cut»(u, k)"),
						arg.TermAs[Fun[Fun[Nat, Real], Complex]]("λy:(num → real). β * «cut»(v, k, y)"),
						α)))
		})
		shift := ctx.Lemma(Statement{
			Binders:    "∀n:num. ∀f u:((num → real) → complex). ∀m:(num → int).",
			Hypotheses: []string{"m ∈ poisson_indices(n)", "«annihilates»(u)"},
			Conclusion: "«annihilates»(λy:(num → real). " +
				"        u(y) * " +
				"        exp(complex_i * complex_of_real(&2 * π * poisson_dot(n, y, λj:num. real_of_int(m(j))))))",
		}, func(
			arg *Argument,
			n *Expr[Nat],
			f, u *Arrow[Fun[Nat, Real], Complex],
			m *Arrow[Nat, Int],
			mIndex, annU Fact,
		) {
			arg.FixAs[Fun[Nat, Int]]("k")
			kIndex := arg.Assume()
			kVanishes := arg.Have(
				"k vanishes from n on",
				"∀j:num. n ≤ j ⇒ k(j) = &0",
				BySets(kIndex, PoissonIndicesZeroTail.At(n)))
			mVanishes := arg.Have(
				"and so does m",
				"∀j:num. n ≤ j ⇒ m(j) = &0",
				BySets(mIndex, PoissonIndicesZeroTail.At(n)))
			difference := arg.TermAs[Fun[Nat, Int]]("λj:num. k(j) - m(j)")
			shifted := arg.Have(
				"k − m is an index",
				"(λj:num. k(j) - m(j)) ∈ poisson_indices(n)",
				Simp(Fwd(PoissonIndicesZeroTail)),
				ByArith(kVanishes, mVanishes))
			dot := arg.Have(
				"⟨y, k − m⟩ = ⟨y, k⟩ − ⟨y, m⟩",
				"∀y:(num → real). "+
					"    poisson_dot(n, y, λj:num. real_of_int(k(j) - m(j))) = "+
					"    poisson_dot(n, y, λj:num. real_of_int(k(j))) - poisson_dot(n, y, λj:num. real_of_int(m(j)))",
				Derive(func(b *Argument) {
					b.FixAs[Fun[Nat, Real]]("y")
					termwise := b.Have(
						"term by term",
						"∀j:num. y(j) * real_of_int(k(j) - m(j)) = y(j) * real_of_int(k(j)) - y(j) * real_of_int(m(j))",
						Derive(func(c *Argument) {
							c.FixAs[Nat]("j")
							c.Show(
								"the cast of a difference",
								ByArith(Scaled(
									c.TermAs[Real]("y(j)"), real_int.SubBridge.At(c.TermAs[Int]("k(j)"), c.TermAs[Int]("m(j)")))))
						}))
					below := b.TermAs[Set[Nat]]("{j:num | j < n}")
					b.Show(
						"the sum of the differences",
						Simp(Fwd(PoissonDotDef)),
						By(
							termwise,
							num_segment.FiniteBelowStrict.At(n),
							real_sum.Sub.At(
								below,
								b.TermAs[Fun[Nat, Real]]("λj:num. y(j) * real_of_int(k(j))"),
								b.TermAs[Fun[Nat, Real]]("λj:num. y(j) * real_of_int(m(j))")),
							real_sum.CongruenceEverywhere.At(
								below,
								b.TermAs[Fun[Nat, Real]]("λj:num. y(j) * real_of_int(k(j) - m(j))"),
								b.TermAs[Fun[Nat, Real]]("λj:num. y(j) * real_of_int(k(j)) - y(j) * real_of_int(m(j))"))))
				}))
			moved := arg.Have(
				"the extra phase moves the frequency from k to k − m",
				"«cut»(λy:(num → real). "+
					"        u(y) * "+
					"        exp(complex_i * "+
					"            complex_of_real(&2 * π * poisson_dot(n, y, λj:num. real_of_int(m(j))))), "+
					"    k) = "+
					"«cut»(u, λj:num. k(j) - m(j))",
				Funext(),
				Derive(func(b *Argument) {
					y := b.FixAs[Fun[Nat, Real]]("y")
					cast := b.Have(
						"the real 2π⟨y, k − m⟩ splits under the cast",
						"complex_of_real(&2 * π * poisson_dot(n, y, λj:num. real_of_int(k(j) - m(j)))) = "+
							"complex_of_real(&2 * π * poisson_dot(n, y, λj:num. real_of_int(k(j)))) - "+
							"complex_of_real(&2 * π * poisson_dot(n, y, λj:num. real_of_int(m(j))))",
						dot.At(y).Rw(),
						ByArith(complex_field.OfRealSub.At(
							b.TermAs[Real]("&2 * π * poisson_dot(n, y, λj:num. real_of_int(k(j)))"),
							b.TermAs[Real]("&2 * π * poisson_dot(n, y, λj:num. real_of_int(m(j)))"))))
					exponent := b.Have(
						"so the exponent is a sum",
						"-complex_i * "+
							"(complex_of_real(&2 * π * poisson_dot(n, y, λj:num. real_of_int(k(j)))) - "+
							"    complex_of_real(&2 * π * poisson_dot(n, y, λj:num. real_of_int(m(j))))) = "+
							"complex_i * complex_of_real(&2 * π * poisson_dot(n, y, λj:num. real_of_int(m(j)))) + "+
							"-complex_i * complex_of_real(&2 * π * poisson_dot(n, y, λj:num. real_of_int(k(j))))",
						ByArith())
					b.Show(
						"e^{a+b} = e^a e^b",
						cast.Rw(),
						exponent.Rw(),
						Simp(Fwd(complex_power_series.ExpAdd)),
						CondRewrite(),
						ByArith())
				}))
			arg.Show(
				"by the vanishing at k − m",
				moved.Rw(),
				By(shifted, annU.At(difference)))
		})
		cosine := ctx.Lemma(Statement{
			Binders:    "∀n:num. ∀f u:((num → real) → complex). ∀x:(num → real). ∀j:num.",
			Hypotheses: []string{"j < n", "«annihilates»(u)"},
			Conclusion: "«annihilates»(λy:(num → real). u(y) * complex_of_real(cos(&2 * π * (x(j) - y(j)))))",
		}, func(
			arg *Argument,
			n *Expr[Nat],
			f, u *Arrow[Fun[Nat, Real], Complex],
			x *Arrow[Nat, Real],
			j *Expr[Nat],
			below, annU Fact,
		) {
			up := arg.TermAs[Fun[Nat, Int]]("λi:num. COND(i = j, int_of_num(1), int_of_num(0))")
			down := arg.TermAs[Fun[Nat, Int]]("λi:num. COND(i = j, -int_of_num(1), int_of_num(0))")
			units := arg.Conjuncts(
				arg.Have(
					"±1 at j and 0 elsewhere are indices",
					"(λi:num. COND(i = j, int_of_num(1), int_of_num(0))) ∈ poisson_indices(n) ∧ "+
						"(λi:num. COND(i = j, -int_of_num(1), int_of_num(0))) ∈ poisson_indices(n)",
					Simp(Fwd(PoissonIndicesZeroTail)),
					ByArith(below)),
				"the unit vector at j",
				"and its negative")
			coordinate := arg.Have(
				"pairing with them reads off ±y(j)",
				"∀y:(num → real). "+
					"    poisson_dot(n, y, λi:num. real_of_int(COND(i = j, int_of_num(1), int_of_num(0)))) = y(j) ∧ "+
					"    poisson_dot(n, y, λi:num. real_of_int(COND(i = j, -int_of_num(1), int_of_num(0)))) = -y(j)",
				Derive(func(b *Argument) {
					b.FixAs[Fun[Nat, Real]]("y")
					upTerms := b.Have(
						"pairing with e_j, only the term at j survives",
						"∀i:num. y(i) * real_of_int(COND(i = j, int_of_num(1), int_of_num(0))) = COND(i = j, y(j), &0)",
						Derive(func(c *Argument) {
							c.FixAs[Nat]("i")
							c.Show(
								"at i = j and elsewhere",
								CondRewrite(),
								ByArith(real_int.OfNumBridge))
						}))
					downTerms := b.Have(
						"and pairing with −e_j",
						"∀i:num. y(i) * real_of_int(COND(i = j, -int_of_num(1), int_of_num(0))) = COND(i = j, -y(j), &0)",
						Derive(func(c *Argument) {
							c.FixAs[Nat]("i")
							c.Show(
								"at i = j and elsewhere",
								CondRewrite(),
								ByArith(real_int.OfNumBridge, real_int.NegBridge))
						}))
					indices := b.TermAs[Set[Nat]]("{j:num | j < n}")
					b.Show(
						"a sum of one term",
						Simp(Fwd(PoissonDotDef)),
						By(
							below,
							upTerms,
							downTerms,
							real_sum.CongruenceEverywhere.At(
								indices,
								b.TermAs[Fun[Nat, Real]]("λi:num. y(i) * real_of_int(COND(i = j, int_of_num(1), int_of_num(0)))"),
								b.TermAs[Fun[Nat, Real]]("λi:num. COND(i = j, y(j), &0)")),
							real_sum.CongruenceEverywhere.At(
								indices,
								b.TermAs[Fun[Nat, Real]]("λi:num. y(i) * real_of_int(COND(i = j, -int_of_num(1), int_of_num(0)))"),
								b.TermAs[Fun[Nat, Real]]("λi:num. COND(i = j, -y(j), &0)")),
							real_sum.Delta.At(b.TermAs[Real]("y(j)"), indices, j),
							real_sum.Delta.At(b.TermAs[Real]("-y(j)"), indices, j)))
				}))
			backward := arg.TermAs[Fun[Fun[Nat, Real], Complex]](
				"λy:(num → real). " +
					"    u(y) * " +
					"    exp(complex_i * " +
					"        complex_of_real(&2 * " +
					"            π * " +
					"            poisson_dot(n, y, λi:num. real_of_int(COND(i = j, -int_of_num(1), int_of_num(0))))))")
			forward := arg.TermAs[Fun[Fun[Nat, Real], Complex]](
				"λy:(num → real). " +
					"    u(y) * " +
					"    exp(complex_i * " +
					"        complex_of_real(&2 * " +
					"            π * " +
					"            poisson_dot(n, y, λi:num. real_of_int(COND(i = j, int_of_num(1), int_of_num(0))))))")
			combined := arg.Have(
				"the two shifted multipliers and their combination annihilate",
				"«annihilates»(λy:(num → real). "+
					"        exp(complex_i * complex_of_real(&2 * π * x(j))) / "+
					"        &2 * "+
					"        (u(y) * "+
					"            exp(complex_i * "+
					"                complex_of_real(&2 * "+
					"                    π * "+
					"                    poisson_dot(n, "+
					"                        y, "+
					"                        λi:num. real_of_int(COND(i = j, -int_of_num(1), int_of_num(0))))))) + "+
					"        exp(complex_i * complex_of_real(&2 * π * -x(j))) / "+
					"        &2 * "+
					"        (u(y) * "+
					"            exp(complex_i * "+
					"                complex_of_real(&2 * "+
					"                    π * "+
					"                    poisson_dot(n, "+
					"                        y, "+
					"                        λi:num. real_of_int(COND(i = j, int_of_num(1), int_of_num(0))))))))",
				By(
					units[0],
					units[1],
					annU,
					At(shift, n, f, u, down),
					At(shift, n, f, u, up),
					At(
						linear,
						n,
						f,
						backward,
						forward,
						arg.TermAs[Complex]("exp(complex_i * complex_of_real(&2 * π * x(j))) / &2"),
						arg.TermAs[Complex]("exp(complex_i * complex_of_real(&2 * π * -x(j))) / &2"))))
			phases := arg.Have(
				"the cosine is the average of the two phases",
				"(λy:(num → real). u(y) * complex_of_real(cos(&2 * π * (x(j) - y(j))))) = "+
					"(λy:(num → real). "+
					"    exp(complex_i * complex_of_real(&2 * π * x(j))) / "+
					"    &2 * "+
					"    (u(y) * "+
					"        exp(complex_i * "+
					"            complex_of_real(&2 * "+
					"                π * "+
					"                poisson_dot(n, "+
					"                    y, "+
					"                    λi:num. real_of_int(COND(i = j, -int_of_num(1), int_of_num(0))))))) + "+
					"    exp(complex_i * complex_of_real(&2 * π * -x(j))) / "+
					"    &2 * "+
					"    (u(y) * "+
					"        exp(complex_i * "+
					"            complex_of_real(&2 * "+
					"                π * "+
					"                poisson_dot(n, "+
					"                    y, "+
					"                    λi:num. real_of_int(COND(i = j, int_of_num(1), int_of_num(0))))))))",
				Funext(),
				Derive(func(b *Argument) {
					y := b.FixAs[Fun[Nat, Real]]("y")
					read := b.Conjuncts(
						coordinate.At(y),
						"⟨y, e_j⟩ = y(j)",
						"⟨y, −e_j⟩ = −y(j)")
					b.Show(
						"cos 2π(x_j − y_j) in phases",
						read[0].Rw(),
						read[1].Rw(),
						ByArith(
							Scaled(b.TermAs[Complex]("u(y)"), CosAsPhases.At(b.TermAs[Real]("x(j)"), b.TermAs[Real]("y(j)")))))
				}))
			arg.Show(
				"so the cosine multiplier annihilates",
				phases.Rw(),
				By(combined))
		})
		kernelStep := ctx.Lemma(Statement{
			Binders:    "∀n:num. ∀f u:((num → real) → complex). ∀x:(num → real). ∀a b:real.",
			Hypotheses: []string{"«annihilates»(u)"},
			Conclusion: "«annihilates»( " +
				"    λy:(num → real). u(y) * complex_of_real(a + b * Σ_{j<n} cos(&2 * π * (x(j) - y(j)))))",
		}, func(
			arg *Argument,
			n *Expr[Nat],
			f, u *Arrow[Fun[Nat, Real], Complex],
			x *Arrow[Nat, Real],
			a, b *Expr[Real],
			annU Fact,
		) {
			partial := arg.Have(
				"so do the partial sums of the cosines, one cosine at a time",
				Statement{
					Binders:    "∀N:num.",
					Hypotheses: []string{"N ≤ n"},
					Conclusion: "«annihilates»( " +
						"    λy:(num → real). u(y) * complex_of_real(Σ_{j<N} cos(&2 * π * (x(j) - y(j)))))",
				},
				Derive(func(c *Argument) {
					N := c.Binder("N")
					c.Induct(N)
					c.Base(
						"the empty sum is 0",
						func(d *Argument) {
							d.Assume()
							empty := d.Have(
								"u times the empty sum is 0·u + 0·u",
								"(λy:(num → real). u(y) * complex_of_real(Σ_{j<0} cos(&2 * π * (x(j) - y(j))))) = "+
									"(λy:(num → real). &0 * u(y) + &0 * u(y))",
								Funext(),
								Derive(func(e *Argument) {
									e.FixAs[Fun[Nat, Real]]("y")
									e.Show(
										"an empty sum",
										ByArith(real_sum.BelowClauses.At(e.TermAs[Fun[Nat, Real]]("λj:num. cos(&2 * π * (x(j) - y(j)))"))))
								}))
							zero := d.TermAs[Complex]("&0")
							d.Show(
								"a linear combination",
								empty.Rw(),
								By(annU, At(linear, n, f, u, u, zero, zero)))
						})
					c.Step(
						"one cosine more",
						func(d *Argument, inductive Fact) {
							bound := d.Assume()
							below := d.Have(
								"N lies below n",
								"N ≤ n ∧ N < n",
								ByArith(bound))
							more := d.Have(
								"the sum to N + 1 is the sum to N plus the cosine at N",
								"(λy:(num → real). u(y) * complex_of_real(Σ_{j<suc(N)} cos(&2 * π * (x(j) - y(j))))) = "+
									"(λy:(num → real). "+
									"    &1 * (u(y) * complex_of_real(Σ_{j<N} cos(&2 * π * (x(j) - y(j))))) + "+
									"    &1 * (u(y) * complex_of_real(cos(&2 * π * (x(N) - y(N))))))",
								Funext(),
								Derive(func(e *Argument) {
									e.FixAs[Fun[Nat, Real]]("y")
									e.Show(
										"one more term",
										Simp(Fwd(real_sum.BelowClauses), Fwd(complex_field.OfRealAdd)),
										ByArith())
								}))
							one := d.TermAs[Complex]("&1")
							d.Show(
								"by the induction and the cosine at N",
								more.Rw(),
								By(
									below,
									annU,
									inductive,
									At(cosine, n, f, u, x, N),
									At(
										linear,
										n,
										f,
										d.TermAs[Fun[Fun[Nat, Real], Complex]](
											"λy:(num → real). u(y) * complex_of_real(Σ_{j<N} cos(&2 * π * (x(j) - y(j))))"),
										d.TermAs[Fun[Fun[Nat, Real], Complex]](
											"λy:(num → real). u(y) * complex_of_real(cos(&2 * π * (x(N) - y(N))))"),
										one,
										one)))
						})
				}))
			affine := arg.Have(
				"the kernel is a + b times the sum",
				"(λy:(num → real). u(y) * complex_of_real(a + b * Σ_{j<n} cos(&2 * π * (x(j) - y(j))))) = "+
					"(λy:(num → real). "+
					"    complex_of_real(a) * u(y) + "+
					"    complex_of_real(b) * (u(y) * complex_of_real(Σ_{j<n} cos(&2 * π * (x(j) - y(j))))))",
				Funext(),
				Derive(func(c *Argument) {
					c.FixAs[Fun[Nat, Real]]("y")
					c.Show(
						"the cast of an affine expression",
						Simp(Fwd(complex_field.OfRealAdd), Fwd(complex_field.OfRealMul)),
						ByArith())
				}))
			arg.Show(
				"a combination of u and the full sum",
				affine.Rw(),
				By(
					annU,
					partial.At(n),
					nat_order.LessEqRefl,
					At(
						linear,
						n,
						f,
						u,
						arg.TermAs[Fun[Fun[Nat, Real], Complex]](
							"λy:(num → real). u(y) * complex_of_real(Σ_{j<n} cos(&2 * π * (x(j) - y(j))))"),
						arg.TermAs[Complex]("complex_of_real(a)"),
						arg.TermAs[Complex]("complex_of_real(b)"))))
		})
		power := ctx.Lemma(Statement{
			Binders:    "∀n:num. ∀f:((num → real) → complex). ∀x:(num → real). ∀a b:real. ∀m:num.",
			Hypotheses: []string{"«annihilates»(λy:(num → real). complex_of_real(&1))"},
			Conclusion: "«annihilates»( " +
				"    λy:(num → real). complex_of_real((a + b * Σ_{j<n} cos(&2 * π * (x(j) - y(j)))) ^ m))",
		}, func(
			arg *Argument,
			n *Expr[Nat],
			f *Arrow[Fun[Nat, Real], Complex],
			x *Arrow[Nat, Real],
			a, b *Expr[Real],
		) {
			m := arg.Binder("m")
			arg.Induct(m)
			arg.Base(
				"the zeroth power is 1",
				func(c *Argument) {
					one := c.Assume()
					c.Show(
						"so 1 annihilates",
						Simp(Fwd(real_pow.PowExpZeroClause)),
						By(one))
				})
			arg.Step(
				"one factor of the kernel more",
				func(c *Argument, inductive Fact) {
					one := c.Assume()
					grown := c.Have(
						"the next power is the last times the kernel",
						"(λy:(num → real). complex_of_real((a + b * Σ_{j<n} cos(&2 * π * (x(j) - y(j)))) ^ suc(m))) = "+
							"(λy:(num → real). "+
							"    complex_of_real((a + b * Σ_{j<n} cos(&2 * π * (x(j) - y(j)))) ^ m) * "+
							"    complex_of_real(a + b * Σ_{j<n} cos(&2 * π * (x(j) - y(j)))))",
						Funext(),
						Derive(func(d *Argument) {
							d.FixAs[Fun[Nat, Real]]("y")
							d.Show(
								"a power with one more factor",
								Simp(Fwd(real_pow.PowExpSucClause), Fwd(complex_field.OfRealMul)),
								ByArith())
						}))
					c.Show(
						"multiplying by the kernel keeps the vanishing",
						grown.Rw(),
						By(
							one,
							inductive,
							At(
								kernelStep,
								n,
								f,
								c.TermAs[Fun[Fun[Nat, Real], Complex]](
									"λy:(num → real). complex_of_real((a + b * Σ_{j<n} cos(&2 * π * (x(j) - y(j)))) ^ m)"),
								x,
								a,
								b)))
				})
		})
		base := ctx.Lemma(Statement{
			Binders: "∀n:num. ∀f:((num → real) → complex).",
			Hypotheses: []string{
				"∀x:(num → real). ∀ε:real. " +
					"    &0 < ε ⇒ " +
					"    ∃r:real. &0 < r ∧ (∀y:(num → real). (∀i:num. i < n ⇒ |x(i) - y(i)| < r) ⇒ |f(x) - f(y)| < ε)",
				"∀k:(num → int). k ∈ poisson_indices(n) ⇒ poisson_coef(n, f, k) = &0",
			},
			Conclusion: "«annihilates»(λy:(num → real). complex_of_real(&1))",
		}, func(
			arg *Argument,
			n *Expr[Nat],
			f *Arrow[Fun[Nat, Real], Complex],
			continuous, coefficients Fact,
		) {
			k := arg.FixAs[Fun[Nat, Int]]("k")
			index := arg.Assume()
			plain := arg.Have(
				"the multiplier 1 leaves the integrand of the coefficient at k",
				"«cut»(λy:(num → real). complex_of_real(&1), k) = "+
					"(λx:(num → real). "+
					"    COND((∀j:num. j < n ⇒ &0 ≤ x(j) ∧ x(j) ≤ &1), "+
					"        f(x) * "+
					"        exp(-complex_i * "+
					"            complex_of_real(&2 * π * poisson_dot(n, x, λj:num. real_of_int(k(j))))), "+
					"        &0))",
				Funext(),
				Derive(func(b *Argument) {
					b.FixAs[Fun[Nat, Real]]("y")
					b.Show(
						"in the cube and off it",
						CondRewrite(),
						ByArith())
				}))
			arg.Show(
				"the coefficient at k vanishes, and its integrand is integrable",
				plain.Rw(),
				By(
					continuous,
					index,
					coefficients.At(k),
					CoefficientIntegrable.At(n, f, arg.TermAs[Fun[Nat, Real]]("λj:num. real_of_int(k(j))")),
					PoissonCoefDef))
		})
		return ctx.Theorem(headline, func(
			arg *Argument,
			n *Expr[Nat],
			f *Arrow[Fun[Nat, Real], Complex],
			x *Arrow[Nat, Real],
			a, b *Expr[Real],
			m *Expr[Nat],
			continuous, coefficients Fact,
		) {
			powers := arg.Have(
				"the powers of the kernel annihilate",
				"«annihilates»( "+
					"    λy:(num → real). complex_of_real((a + b * Σ_{j<n} cos(&2 * π * (x(j) - y(j)))) ^ m))",
				By(continuous, coefficients, At(base, n, f), At(power, n, f, x, a, b, m)))
			origin := arg.TermAs[Fun[Nat, Int]]("λj:num. int_of_num(0)")
			zero := arg.Have(
				"the zero frequency is an index",
				"(λj:num. int_of_num(0)) ∈ poisson_indices(n)",
				Simp(Fwd(PoissonIndicesZeroTail)),
				ByArith())
			trivial := arg.Have(
				"at the zero frequency the phase is 1",
				"«cut»(λy:(num → real). complex_of_real((a + b * Σ_{j<n} cos(&2 * π * (x(j) - y(j)))) ^ m), "+
					"    λj:num. int_of_num(0)) = "+
					"«kernel»",
				Funext(),
				Derive(func(c *Argument) {
					c.FixAs[Fun[Nat, Real]]("y")
					unit := c.Have(
						"e^0 = 1",
						"exp(-complex_i * complex_of_real(&0)) = complex_of_real(&1)",
						ByArith(complex_exp.ExpZero))
					c.Show(
						"⟨y, 0⟩ = 0",
						Simp(Fwd(PoissonDotDef), Fwd(real_int.OfNumBridge)),
						Simp(Fwd(real_ring.MulRightZero), Fwd(real_sum.Zero), Fwd(real_ring.MulRightZero)),
						unit.Rw(),
						ByArith())
				}))
			arg.Show(
				"the vanishing at the zero frequency",
				trivial.RwRev(),
				By(zero, powers.At(origin)))
		})
	}),
})}

// NearModuloLattice — a ℤⁿ-periodic function whose values within r of x, in
// each of the first n coordinates, are within ε of f(x) has values within ε
// of f(x) at every y with cos 2π(x_j − y_j) within 2 sin²(πr) of 1 for every
// j < n: moving each coordinate of y by its nearest integer to x − y lands
// within r of x (CosNearInteger), and the move does not change f.
var NearModuloLattice = nearModuloLatticeThm{family.Add(registry.ProofEntry{
	Name: "NearModuloLattice",
	Key:  "prop_9aae106ac3c9a477",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. ∀f:((num → real) → complex). ∀x y:(num → real). ∀r ε:real.",
		Hypotheses: []string{
			"∀z:(num → real). (∀i:num. i < n ⇒ |x(i) - z(i)| < r) ⇒ |f(x) - f(z)| < ε",
			"∀z:(num → real). ∀k:(num → int). f(λj:num. z(j) + real_of_int(k(j))) = f(z)",
			"&0 < r",
			"r ≤ &1 / &2",
			"∀j:num. j < n ⇒ &1 - cos(&2 * π * (x(j) - y(j))) < &2 * sin(π * r) ^ 2",
		},
		Conclusion: "|f(x) - f(y)| < ε",
	}, func(
		a *Argument,
		n *Expr[Nat],
		f *Arrow[Fun[Nat, Real], Complex],
		x, y *Arrow[Nat, Real],
		r, ε *Expr[Real],
		hyps Fact,
	) {
		hyp := a.Conjuncts(
			hyps,
			"within r of x, f is within ε of f(x)",
			"f is ℤⁿ-periodic",
			"r is positive",
			"r is at most a half",
			"each coordinate of x − y has cosine near 1")
		_, nearest := a.ObtainAs[Fun[Real, Real]](
			"choose a nearest integer to each real",
			"∃h:(real → real). ∀s:real. integer(h(s)) ∧ |s - h(s)| ≤ &1 / &2",
			By(rational.NearestInteger),
			Named("h"))
		shift := a.TermAs[Fun[Nat, Int]]("λj:num. int_of_real(h(x(j) - y(j)))")
		close := a.Have(
			"y moved by those integers lies within r of x",
			"∀i:num. i < n ⇒ |x(i) - (y(i) + real_of_int(int_of_real(h(x(i) - y(i)))))| < r",
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				below := b.Assume()
				offset := b.TermAs[Real]("x(i) - y(i)")
				integerPart := b.TermAs[Real]("h(x(i) - y(i))")
				b.Show(
					"the offset lies within r of its nearest integer",
					ByArith(
						hyp[2],
						hyp[3],
						below,
						nearest.At(offset),
						hyp[4].At(i),
						real_int.IntOfRealMembership.At(integerPart),
						CosNearInteger.At(r, offset, integerPart)))
			}))
		a.Show(
			"and f does not see the move",
			By(
				close,
				hyp[0].At(a.TermAs[Fun[Nat, Real]]("λj:num. y(j) + real_of_int(int_of_real(h(x(j) - y(j))))")),
				hyp[1].At(y, shift)))
	}),
})}

// PeakedIntegralPositive — a weight u·p^{2m} on the unit cube has positive
// integral once the peak dominates: if on a half-open box of side η inside the
// cube u ≥ c > 0 and p ≥ A > 1, if |u| ≤ M on the cube, if |p| ≤ 1 where u is
// negative, and if M < c·ηⁿ·A^{2m}. The weight is at least c·A^{2m} on the
// box minus M on the cube, whose integral is c·ηⁿ·A^{2m} − M, the cube having
// measure 1.
var PeakedIntegralPositive = peakedIntegralPositiveThm{family.Add(registry.ProofEntry{
	Name: "PeakedIntegralPositive",
	Key:  "prop_b914931d8d65c0d1",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. ∀u p:((num → real) → real). ∀a:(num → real). ∀η c M A:real. ∀m:num.",
		Hypotheses: []string{
			"real_integrable(«space», borel_sets(euclidean_topology(n)), product_lebesgue(n), «weighted»)",
			"&0 < η",
			"&0 < c",
			"&1 < A",
			"&0 ≤ M",
			"∀y:(num → real). y ∈ «cube» ⇒ |u(y)| ≤ M",
			"∀y:(num → real). y ∈ «box» ⇒ y ∈ «cube» ∧ c ≤ u(y) ∧ A ≤ p(y)",
			"∀y:(num → real). y ∈ «cube» ∧ u(y) < &0 ⇒ |p(y)| ≤ &1",
			"M < c * η ^ n * A ^ (2 * m)",
		},
		Conclusion: "&0 < " +
			"measure_integral(«space», borel_sets(euclidean_topology(n)), product_lebesgue(n), «weighted»)",
		Abbrev: Abbrev{
			{Name: "space", Text: "{x:num → real | vec⟨n⟩(&0, x)}"},
			{Name: "cube", Text: "{y:num → real | vec⟨n⟩(&0, y) ∧ (∀i:num. i < n ⇒ &0 ≤ y(i) ∧ y(i) ≤ &1)}"},
			{Name: "box", Text: "euclidean_box⟨n⟩(a, λi:num. a(i) + η)"},
			{Name: "weighted", Text: "λy:(num → real). " +
				"    COND((∀j:num. j < n ⇒ &0 ≤ y(j) ∧ y(j) ≤ &1), u(y) * p(y) ^ (2 * m), &0)"},
		},
	}, func(
		arg *Argument,
		n *Expr[Nat],
		u, p *Arrow[Fun[Nat, Real], Real],
		a *Arrow[Nat, Real],
		η, c, M, A *Expr[Real],
		m *Expr[Nat],
		hyps Fact,
	) {
		hyp := arg.Conjuncts(
			hyps,
			"the weight is integrable",
			"η is positive",
			"c is positive",
			"A exceeds 1",
			"M is nonnegative",
			"|u| ≤ M on the cube",
			"on the box, inside the cube, u ≥ c and p ≥ A",
			"where u is negative, |p| ≤ 1",
			"the peak dominates")
		space := arg.TermAs[Set[Fun[Nat, Real]]]("«space»")
		borel := arg.TermAs[Set[Set[Fun[Nat, Real]]]]("borel_sets(euclidean_topology(n))")
		measure := arg.TermAs[Fun[Set[Fun[Nat, Real]], extended_nonneg_real.ExtendedNonnegReal]](
			"product_lebesgue(n)")
		box := arg.TermAs[Set[Fun[Nat, Real]]]("«box»")
		cube := arg.TermAs[Set[Fun[Nat, Real]]]("«cube»")
		peak := arg.TermAs[Real]("c * A ^ (2 * m)")
		lebesgue := product_coordinates.ProductLebesgueMeasureOn.At(n)
		indices := arg.TermAs[Set[Nat]]("{i:num | i < n}")
		sides := arg.Have(
			"the sides of the box have length η",
			"(∀i:num. i < n ⇒ a(i) ≤ a(i) + η) ∧ (∀i:num. i ∈ {i:num | i < n} ⇒ (a(i) + η) - a(i) = η)",
			ByArith(hyp[1]))
		volume := arg.Have(
			"so its volume is ηⁿ",
			"Π_{i<n} ((a(i) + η) - a(i)) = η ^ n",
			By(
				num_segment.FiniteBelowStrict.At(n),
				num_segment.CardBelowStrict.At(n),
				sides,
				real_product.Congruence.At(
					indices,
					arg.TermAs[Fun[Nat, Real]]("λi:num. (a(i) + η) - a(i)"),
					arg.TermAs[Fun[Nat, Real]]("λi:num. η")),
				real_product.ProductConst.At(indices, η)))
		boxMeasure := arg.Have(
			"the box is Borel of volume ηⁿ",
			"«box» ∈ borel_sets(euclidean_topology(n)) ∧ product_lebesgue(n, «box») = extended_of_real(η ^ n)",
			By(
				sides,
				volume,
				At(product_coordinates.BoxMeasure, n, a, arg.TermAs[Fun[Nat, Real]]("λi:num. a(i) + η"))))
		cubeMeasure := arg.Have(
			"the cube is Borel of volume 1",
			"«cube» ∈ borel_sets(euclidean_topology(n)) ∧ product_lebesgue(n, «cube») = extended_of_real(&1)",
			By(
				euclidean_topology.UnitCubeDef.At(n),
				linear_change.ClosedCubeBorel.At(n),
				linear_change.ClosedUnitCubeMeasure.At(n)))
		peakFunction := arg.TermAs[Fun[Fun[Nat, Real], Real]](
			"λy:(num → real). COND(y ∈ «box», c * A ^ (2 * m), &0)")
		cubeFunction := arg.TermAs[Fun[Fun[Nat, Real], Real]]("λy:(num → real). COND(y ∈ «cube», M, &0)")
		lower := arg.TermAs[Fun[Fun[Nat, Real], Real]](
			"λy:(num → real). COND(y ∈ «box», c * A ^ (2 * m), &0) - COND(y ∈ «cube», M, &0)")
		indicators := arg.Have(
			"the peak on the box and M on the cube are integrable",
			"real_integrable(«space», "+
				"    borel_sets(euclidean_topology(n)), "+
				"    product_lebesgue(n), "+
				"    λy:(num → real). COND(y ∈ «box», c * A ^ (2 * m), &0)) ∧ "+
				"real_integrable(«space», "+
				"    borel_sets(euclidean_topology(n)), "+
				"    product_lebesgue(n), "+
				"    λy:(num → real). COND(y ∈ «cube», M, &0))",
			By(
				lebesgue,
				boxMeasure,
				cubeMeasure,
				extended_nonneg_real.OfRealNotInfinity,
				measure_integral.IntegrableIndicator.At(space, borel, measure, box, peak),
				measure_integral.IntegrableIndicator.At(space, borel, measure, cube, M)))
		lowerIntegrable := arg.Have(
			"so is the lower function, their difference",
			"real_integrable(«space», "+
				"    borel_sets(euclidean_topology(n)), "+
				"    product_lebesgue(n), "+
				"    λy:(num → real). COND(y ∈ «box», c * A ^ (2 * m), &0) - COND(y ∈ «cube», M, &0))",
			By(
				lebesgue,
				indicators,
				measure_integral.IntegrableSub.At(space, borel, measure, peakFunction, cubeFunction)))
		lowerValue := arg.Have(
			"whose integral is c·ηⁿ·A^{2m} − M",
			"measure_integral(«space», "+
				"    borel_sets(euclidean_topology(n)), "+
				"    product_lebesgue(n), "+
				"    λy:(num → real). COND(y ∈ «box», c * A ^ (2 * m), &0) - COND(y ∈ «cube», M, &0)) = "+
				"c * A ^ (2 * m) * η ^ n - M",
			ByArith(
				GroupPremises(
					lebesgue,
					indicators,
					measure_integral.IntegralSub.At(space, borel, measure, peakFunction, cubeFunction)),
				GroupPremises(
					lebesgue, boxMeasure, measure_integral.IntegralIndicator.At(space, borel, measure, box, peak)),
				GroupPremises(
					lebesgue, cubeMeasure, measure_integral.IntegralIndicator.At(space, borel, measure, cube, M)),
				boxMeasure,
				cubeMeasure,
				extended_nonneg_real.ToRealOfRealMax.At(arg.TermAs[Real]("η ^ n")),
				extended_nonneg_real.ToRealOfRealMax.At(arg.TermAs[Real]("&1")),
				GroupPremises(hyp[1], real_pow.PowPos.At(η, n))))
		below := arg.Have(
			"the weight lies above the lower function",
			Statement{
				Binders:    "∀y:(num → real).",
				Hypotheses: []string{"y ∈ «space»"},
				Conclusion: "COND(y ∈ «box», c * A ^ (2 * m), &0) - COND(y ∈ «cube», M, &0) ≤ «weighted»(y)",
			},
			Derive(func(b *Argument) {
				y := b.FixAs[Fun[Nat, Real]]("y")
				inSpace := b.Assume()
				evenPower := b.Have(
					"an even power is nonnegative",
					"&0 ≤ p(y) ^ (2 * m)",
					By(
						real_pow.PowPow.At(b.TermAs[Real]("p(y)"), b.TermAs[Nat]("2"), m),
						real_pow.PowTwoNonneg.At(b.TermAs[Real]("p(y)")),
						real_pow.PowNonneg.At(b.TermAs[Real]("p(y) ^ 2"), m)))
				b.Cases(b.TermAs[Bool]("y ∈ «box»"))
				b.When(
					"on the box the weight is at least c·A^{2m}",
					func(w *Argument, inBox Fact) {
						props := w.Conjuncts(
							GroupPremises(inBox, hyp[6].At(y)),
							"y lies in the cube",
							"u(y) ≥ c",
							"p(y) ≥ A")
						grown := w.Have(
							"A^{2m} ≤ p(y)^{2m}",
							"A ^ (2 * m) ≤ p(y) ^ (2 * m)",
							ByArith(
								hyp[3],
								props[2],
								real_pow.PowMonoBase.At(A, w.TermAs[Real]("p(y)"), w.TermAs[Nat]("2 * m"))))
						key := w.Have(
							"c·A^{2m} ≤ u(y)·p(y)^{2m}",
							"c * A ^ (2 * m) ≤ u(y) * p(y) ^ (2 * m)",
							ByArith(
								props[1],
								hyp[2],
								grown,
								w.Have(
									"A is positive",
									"&0 < A",
									ByArith(hyp[3])),
								real_pow.PowPos.At(A, w.TermAs[Nat]("2 * m"))))
						w.Show(
							"so the lower function lies below",
							CondRewrite(),
							ByArith(inBox, props[0], key, hyp[4]))
					})
				b.Otherwise(
					"off the box the lower function is at most 0 or −M",
					func(w *Argument, outBox Fact) {
						w.Cases(w.TermAs[Bool]("∀j:num. j < n ⇒ &0 ≤ y(j) ∧ y(j) ≤ &1"))
						w.When(
							"in the cube the weight is at least −M",
							func(d *Argument, inCube Fact) {
								cubed := d.Have(
									"y lies in the cube",
									"y ∈ «cube»",
									By(inSpace, inCube))
								bound := d.Have(
									"|u(y)| ≤ M",
									"|u(y)| ≤ M",
									By(cubed, hyp[5].At(y)))
								d.Cases(d.TermAs[Bool]("u(y) < &0"))
								d.When(
									"where u is negative, 0 ≤ p^{2m} ≤ 1",
									func(e *Argument, negative Fact) {
										small := e.Have(
											"|p(y)| ≤ 1",
											"|p(y)| ≤ &1",
											By(cubed, negative, hyp[7].At(y)))
										square := e.Have(
											"p(y)² ≤ 1",
											"p(y) ^ 2 ≤ &1",
											ByArith(small))
										capped := e.Have(
											"so p(y)^{2m} ≤ 1",
											"p(y) ^ (2 * m) ≤ &1",
											ByArith(
												square,
												real_pow.PowTwoNonneg.At(e.TermAs[Real]("p(y)")),
												real_pow.PowPow.At(e.TermAs[Real]("p(y)"), e.TermAs[Nat]("2"), m),
												real_pow.PowMonoBase.At(e.TermAs[Real]("p(y) ^ 2"), e.TermAs[Real]("&1"), m),
												real_pow.OnePow.At(m)))
										e.Show(
											"u(y)·p(y)^{2m} ≥ u(y) ≥ −M",
											CondRewrite(),
											ByArith(outBox, inCube, cubed, negative, bound, evenPower, capped))
									})
								d.Otherwise(
									"where u is nonnegative the weight is nonnegative",
									func(e *Argument, nonnegative Fact) {
										e.Show(
											"u(y)·p(y)^{2m} ≥ 0 ≥ −M",
											CondRewrite(),
											ByArith(outBox, inCube, cubed, nonnegative, hyp[4], evenPower))
									})
							})
						w.Otherwise(
							"off the cube the weight is 0",
							func(d *Argument, outCube Fact) {
								d.Show(
									"the lower function is at most 0",
									CondRewrite(),
									ByArith(outBox, outCube, hyp[4]))
							})
					})
			}))
		weighted := arg.TermAs[Fun[Fun[Nat, Real], Real]]("«weighted»")
		arg.Show(
			"so the integral of the weight is at least c·ηⁿ·A^{2m} − M > 0",
			ByArith(
				hyp[8],
				lowerIntegrable,
				lowerValue,
				hyp[0],
				below,
				measure_integral.IntegralMono.At(space, borel, measure, lower, weighted)))
	}),
})}

// KernelAwayFromPeak — the cosine kernel
// 1 + ε − n/(n+1) + (1/(n+1))·Σ_{j<n} cos 2π(x_j − y_j) exceeds 1 in modulus
// only where every cos 2π(x_j − y_j) lies within ε(n+1) of 1: the kernel is
// 1 + ε minus the average deficit (1/(n+1))·Σ (1 − cos), which lies in
// [0, 2n/(n+1)], so the kernel is above −1, and a modulus above 1 bounds the
// total deficit, and with it each term, by ε(n+1).
var KernelAwayFromPeak = kernelAwayFromPeakThm{family.Add(registry.ProofEntry{
	Name: "KernelAwayFromPeak",
	Key:  "prop_31da2782530bbfdc",
	Build: family.Theorem(Statement{
		Binders:    "∀n:num. ∀x y:(num → real). ∀ε:real. ∀i:num.",
		Hypotheses: []string{"&0 < ε", "&1 < |«kernel»|", "i < n"},
		Conclusion: "&1 - cos(&2 * π * (x(i) - y(i))) < ε * (&n + &1)",
		Abbrev: Abbrev{
			{Name: "kernel", Text: "&1 + " +
				"ε - " +
				"&n / (&n + &1) + " +
				"&1 / (&n + &1) * Σ_{j<n} cos(&2 * π * (x(j) - y(j)))"},
		},
	}, func(
		a *Argument,
		n *Expr[Nat],
		x, y *Arrow[Nat, Real],
		ε *Expr[Real],
		i *Expr[Nat],
		positive, large, below Fact,
	) {
		indices := a.TermAs[Set[Nat]]("{j:num | j < n}")
		deficit := a.TermAs[Fun[Nat, Real]]("λj:num. &1 - cos(&2 * π * (x(j) - y(j)))")
		nonnegative := a.Have(
			"each deficit 1 − cos is nonnegative",
			"∀j:num. j ∈ {j:num | j < n} ⇒ &0 ≤ &1 - cos(&2 * π * (x(j) - y(j)))",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("j")
				b.Assume()
				b.Show(
					"the cosine is at most 1",
					ByArith(real_trigonometry.CosAbsLessEqOne.At(b.TermAs[Real]("&2 * π * (x(j) - y(j))"))))
			}))
		atMostTwo := a.Have(
			"and at most 2",
			"∀j:num. j ∈ {j:num | j < n} ⇒ &1 - cos(&2 * π * (x(j) - y(j))) ≤ &2",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("j")
				b.Assume()
				b.Show(
					"the cosine is at least −1",
					ByArith(real_trigonometry.CosAbsLessEqOne.At(b.TermAs[Real]("&2 * π * (x(j) - y(j))"))))
			}))
		total := a.Have(
			"the total deficit is n minus the sum of the cosines, at most 2n",
			"Σ_{j<n} (&1 - cos(&2 * π * (x(j) - y(j)))) = &n - Σ_{j<n} cos(&2 * π * (x(j) - y(j))) ∧ "+
				"Σ_{j<n} (&1 - cos(&2 * π * (x(j) - y(j)))) ≤ &n * &2",
			ByArith(
				num_segment.FiniteBelowStrict.At(n),
				num_segment.CardBelowStrict.At(n),
				atMostTwo,
				real_sum.Sub.At(
					indices,
					a.TermAs[Fun[Nat, Real]]("λj:num. &1"),
					a.TermAs[Fun[Nat, Real]]("λj:num. cos(&2 * π * (x(j) - y(j)))")),
				real_sum.ConstBelow.At(n, a.TermAs[Real]("&1")),
				real_sum.Bound.At(indices, deficit, a.TermAs[Real]("&2"))))
		small := a.Have(
			"a kernel of modulus above 1 is above 1, so the total deficit is below ε(n + 1)",
			"Σ_{j<n} (&1 - cos(&2 * π * (x(j) - y(j)))) < ε * (&n + &1)",
			ByArith(positive, large, total))
		sum := a.TermAs[Real]("Σ_{j<n} (&1 - cos(&2 * π * (x(j) - y(j))))")
		a.Show(
			"one deficit is at most the total",
			ByArith(
				small,
				GroupPremises(
					num_segment.FiniteBelowStrict.At(n),
					num_segment.CardBelowStrict.At(n),
					nonnegative,
					a.Have(
						"the total bounds itself",
						"Σ_{j<n} (&1 - cos(&2 * π * (x(j) - y(j)))) ≤ Σ_{j<n} (&1 - cos(&2 * π * (x(j) - y(j))))",
						ByArith()),
					a.Have(
						"i is one of the terms",
						"i ∈ {j:num | j < n}",
						By(below)),
					real_sum.TermBound.At(indices, deficit, sum, i))))
	}),
})}

// KernelPeak — within η of x in every coordinate, with 8η ≤ 1 and 128η ≤ ε,
// the cosine kernel is at least 1 + ε/2: each deficit 1 − cos θ is at most
// θ² ≤ (2πη)² ≤ ε/2, and the kernel is 1 + ε less the average deficit.
var KernelPeak = kernelPeakThm{family.Add(registry.ProofEntry{
	Name: "KernelPeak",
	Key:  "prop_f3fc47c80f5db8f2",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. ∀x y:(num → real). ∀ε η:real.",
		Hypotheses: []string{
			"&0 < ε",
			"&0 ≤ η",
			"&8 * η ≤ &1",
			"&128 * η ≤ ε",
			"∀j:num. j < n ⇒ |x(j) - y(j)| ≤ η",
		},
		Conclusion: "&1 + ε / &2 ≤ «kernel»",
		Abbrev: Abbrev{
			{Name: "kernel", Text: "&1 + " +
				"ε - " +
				"&n / (&n + &1) + " +
				"&1 / (&n + &1) * Σ_{j<n} cos(&2 * π * (x(j) - y(j)))"},
		},
	}, func(a *Argument, n *Expr[Nat], x, y *Arrow[Nat, Real], ε, η *Expr[Real], hyps Fact) {
		hyp := a.Conjuncts(
			hyps,
			"ε is positive",
			"η is nonnegative",
			"8η ≤ 1",
			"128η ≤ ε",
			"y lies within η of x")
		indices := a.TermAs[Set[Nat]]("{j:num | j < n}")
		deficit := a.TermAs[Fun[Nat, Real]]("λj:num. &1 - cos(&2 * π * (x(j) - y(j)))")
		each := a.Have(
			"each deficit is at most ε/2",
			"∀j:num. j ∈ {j:num | j < n} ⇒ &1 - cos(&2 * π * (x(j) - y(j))) ≤ ε / &2",
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				index := b.Assume()
				angle := b.TermAs[Real]("&2 * π * (x(j) - y(j))")
				near := b.Have(
					"|x(j) − y(j)| ≤ η",
					"|x(j) - y(j)| ≤ η",
					By(index, hyp[4].At(j)))
				squared := b.Have(
					"(x(j) − y(j))² ≤ η²",
					"(x(j) - y(j)) ^ 2 ≤ η ^ 2",
					ByArith(near, hyp[1]))
				piSquared := b.Have(
					"π² ≤ 16",
					"π ^ 2 ≤ &16",
					ByArith(real_trigonometry.PiBounds))
				short := b.Have(
					"the angle is at most 8η ≤ 1 in size, and its square at most 64η²",
					"|&2 * π * (x(j) - y(j))| ≤ &1 ∧ (&2 * π * (x(j) - y(j))) ^ 2 ≤ &64 * η ^ 2",
					ByArith(
						near,
						hyp[1],
						hyp[2],
						real_trigonometry.PiBounds,
						squared,
						piSquared,
						real_pow.PowTwoNonneg.At(b.TermAs[Real]("x(j) - y(j)"))))
				b.Show(
					"1 − cos θ ≤ θ² ≤ 64η² ≤ ε/2",
					ByArith(short, hyp[1], hyp[2], hyp[3], real_trigonometry.CosQuadraticBound.At(angle)))
			}))
		total := a.Have(
			"so the total deficit is at most n·ε/2",
			"Σ_{j<n} (&1 - cos(&2 * π * (x(j) - y(j)))) = &n - Σ_{j<n} cos(&2 * π * (x(j) - y(j))) ∧ "+
				"Σ_{j<n} (&1 - cos(&2 * π * (x(j) - y(j)))) ≤ &n * (ε / &2)",
			ByArith(
				num_segment.FiniteBelowStrict.At(n),
				num_segment.CardBelowStrict.At(n),
				each,
				real_sum.Sub.At(
					indices,
					a.TermAs[Fun[Nat, Real]]("λj:num. &1"),
					a.TermAs[Fun[Nat, Real]]("λj:num. cos(&2 * π * (x(j) - y(j)))")),
				real_sum.ConstBelow.At(n, a.TermAs[Real]("&1")),
				real_sum.Bound.At(indices, deficit, a.TermAs[Real]("ε / &2"))))
		a.Show(
			"the kernel is 1 + ε less at most ε/2",
			ByArith(hyp[0], total))
	}),
})}

// RealPartNearPeak — for w within |c|/2 of c, the real part of c̄w exceeds
// |c|²/2: c̄w = |c|² − c̄(c − w), and the real part of c̄(c − w) is at most
// |c|·|c − w| < |c|²/2.
var RealPartNearPeak = realPartNearPeakThm{family.Add(registry.ProofEntry{
	Name: "RealPartNearPeak",
	Key:  "prop_1415273bb9234a15",
	Build: family.Theorem(Statement{
		Binders:    "∀c w:complex.",
		Hypotheses: []string{"|c - w| < |c| / &2"},
		Conclusion: "|c| ^ 2 / &2 < re(conj(c) * w)",
	}, func(a *Argument, c, w *Expr[Complex], near Fact) {
		gap := a.TermAs[Complex]("c - w")
		split := a.Have(
			"c̄w is c̄c less c̄(c − w)",
			"conj(c) * w = c * conj(c) - conj(c) * (c - w)",
			ByArith())
		square := a.Have(
			"so its real part is |c|² less the real part of c̄(c − w)",
			"re(conj(c) * w) = |c| ^ 2 - re(conj(c) * (c - w))",
			split.Rw(),
			ByArith(
				complex_field.PartsSub.At(a.TermAs[Complex]("c * conj(c)"), a.TermAs[Complex]("conj(c) * (c - w)")),
				complex_abs.MulConjAbs.At(c),
				complex_field.PartsOfReal.At(a.TermAs[Real]("|c| ^ 2"))))
		a.Show(
			"and that real part is at most |c|·|c − w| < |c|²/2",
			ByArith(
				near,
				square,
				complex_abs.ReLessEqAbs.At(a.TermAs[Complex]("conj(c) * (c - w)")),
				complex_abs.AbsMul.At(a.TermAs[Complex]("conj(c)"), gap),
				complex_abs.AbsConj.At(c),
				complex_abs.AbsNonneg.At(gap)))
	}),
})}

// PeriodicUniqueness — a ℤⁿ-periodic function on ℝⁿ, continuous in the
// coordinates, whose integer Fourier coefficients all vanish is 0. Suppose
// f(x) ≠ 0 and move x by integers to z in [0, 1)ⁿ. Near z the real part u of
// conj(f(z))·f exceeds |f(z)|²/2. The cosine kernel
// p(y) = 1 + e − n/(n+1) + (1/(n+1))·Σ_{j<n} cos 2π(z_j − y_j) is at least
// 1 + e/2 on a small box at z inside the cube (KernelPeak), and exceeds 1 in
// modulus only near z modulo ℤⁿ (KernelAwayFromPeak, NearModuloLattice), where
// u is positive. So the integral of u·p^{2m} over the cube is positive for m
// large (PeakedIntegralPositive), but it is the real part of conj(f(z)) times
// the integral of f·p^{2m}, which the vanishing coefficients make 0
// (KernelAnnihilated).
var PeriodicUniqueness = periodicUniquenessThm{family.Add(registry.ProofEntry{
	Name: "PeriodicUniqueness",
	Key:  "prop_b33f6c795f213c9b",
	Reading: "Continuous ℤᵈ-periodic functions are uniquely " +
		"determined by their integer Fourier coefficients.",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. ∀f:((num → real) → complex). ∀x:(num → real).",
		Hypotheses: []string{
			"∀x:(num → real). ∀ε:real. " +
				"    &0 < ε ⇒ " +
				"    ∃r:real. &0 < r ∧ (∀y:(num → real). (∀i:num. i < n ⇒ |x(i) - y(i)| < r) ⇒ |f(x) - f(y)| < ε)",
			"∀x:(num → real). ∀k:(num → int). f(λj:num. x(j) + real_of_int(k(j))) = f(x)",
			"∀k:(num → int). k ∈ poisson_indices(n) ⇒ poisson_coef(n, f, k) = &0",
		},
		Conclusion: "f(x) = &0",
		Abbrev: Abbrev{
			{Name: "cube", Text: "{u:num → real | vec⟨n⟩(&0, u) ∧ (∀i:num. i < n ⇒ &0 ≤ u(i) ∧ u(i) ≤ &1)}"},
			{Name: "kernel", Text: "λy:(num → real). " +
				"    &1 + e - &n / (&n + &1) + &1 / (&n + &1) * Σ_{j<n} cos(&2 * π * (z(j) - y(j)))"},
		},
	}, func(
		arg *Argument,
		n *Expr[Nat],
		f *Arrow[Fun[Nat, Real], Complex],
		x *Arrow[Nat, Real],
		continuous, periodic, coefficients Fact,
	) {
		nonzero := arg.SupposeNot()
		_, floor := arg.ObtainAs[Fun[Real, Real]](
			"choose an integer part of each real",
			"∃g:(real → real). ∀s:real. integer(g(s)) ∧ g(s) ≤ s ∧ s < g(s) + &1",
			By(rational.IntegerPart),
			Named("g"))
		z, zDef := arg.LetAs[Fun[Nat, Real]]("z", "λj:num. x(j) - g(x(j))")
		back := arg.Have(
			"moving z by the integer parts of x gives x back",
			"(λj:num. z(j) + real_of_int(int_of_real(g(x(j))))) = x",
			Funext(),
			Derive(func(b *Argument) {
				b.FixAs[Nat]("j")
				part := b.TermAs[Real]("g(x(j))")
				b.Show(
					"the integer part is an integer",
					ByArith(zDef, floor.At(b.TermAs[Real]("x(j)")), real_int.IntOfRealMembership.At(part)))
			}))
		same := arg.Have(
			"so f(z) = f(x) by periodicity",
			"f(z) = f(x)",
			By(back, periodic.At(z, arg.TermAs[Fun[Nat, Int]]("λj:num. int_of_real(g(x(j)))"))))
		unit := arg.Have(
			"z lies in [0, 1) in every coordinate",
			"∀j:num. &0 ≤ z(j) ∧ z(j) < &1",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("j")
				b.Show(
					"x(j) less its integer part",
					ByArith(zDef, floor.At(b.TermAs[Real]("x(j)"))))
			}))
		size := arg.Have(
			"f(z) is not 0",
			"&0 < |f(z)|",
			ByArith(nonzero, same))
		half := arg.Have(
			"so |f(z)|/2 is positive",
			"&0 < |f(z)| / &2",
			ByArith(size))
		_, near := arg.ObtainAs[Real](
			"f is continuous at z",
			"∃r:real. "+
				"    &0 < r ∧ (∀y:(num → real). (∀i:num. i < n ⇒ |z(i) - y(i)| < r) ⇒ |f(z) - f(y)| < |f(z)| / &2)",
			By(half, continuous.At(z, arg.TermAs[Real]("|f(z)| / &2"))),
			Named("r"))
		nearParts := arg.Conjuncts(
			near,
			"r is positive",
			"within r of z, f is within |f(z)|/2 of f(z)")
		_, ρDef := arg.LetAs[Real]("ρ", "min(r, &1 / &2)")
		radius := arg.Have(
			"0 < ρ ≤ 1/2 and ρ ≤ r",
			"&0 < ρ ∧ ρ ≤ &1 / &2 ∧ ρ ≤ r",
			ByArith(ρDef, nearParts[0]))
		nearRadius := arg.Have(
			"within ρ of z, f is within |f(z)|/2 of f(z)",
			"∀y:(num → real). (∀i:num. i < n ⇒ |z(i) - y(i)| < ρ) ⇒ |f(z) - f(y)| < |f(z)| / &2",
			Derive(func(b *Argument) {
				y := b.FixAs[Fun[Nat, Real]]("y")
				inside := b.Assume()
				smaller := b.Have(
					"within ρ is within r",
					"∀i:num. i < n ⇒ |z(i) - y(i)| < r",
					Derive(func(c *Argument) {
						i := c.FixAs[Nat]("i")
						below := c.Assume()
						c.Show(
							"ρ ≤ r",
							ByArith(radius, below, inside.At(i)))
					}))
				b.Show(
					"by the continuity at z",
					By(smaller, nearParts[1].At(y)))
			}))
		_, τDef := arg.LetAs[Real]("τ", "&2 * sin(π * ρ) ^ 2")
		gapFacts := arg.Have(
			"0 < τ ≤ 2",
			"&0 < τ ∧ τ ≤ &2",
			ByArith(
				τDef,
				radius,
				real_trigonometry.PiBounds,
				real_trigonometry.SinPositivePi.At(arg.TermAs[Real]("π * ρ")),
				real_trigonometry.SinAbsLessEqOne.At(arg.TermAs[Real]("π * ρ"))))
		e, eDef := arg.LetAs[Real]("e", "τ / (&n + &1)")
		sharpness := arg.Have(
			"0 < e ≤ 2 and e(n + 1) = τ",
			"&0 < e ∧ e ≤ &2 ∧ e * (&n + &1) = τ",
			ByArith(eDef, gapFacts))
		sharpParts := arg.Conjuncts(
			sharpness,
			"e is positive",
			"e is at most 2",
			"e(n + 1) = τ")
		η, ηDef := arg.LetAs[Real]("η", "min(ρ / &2, e / &128)")
		side := arg.Have(
			"0 < η, 8η ≤ 1, 128η ≤ e and η < ρ",
			"&0 < η ∧ &0 ≤ η ∧ &8 * η ≤ &1 ∧ &128 * η ≤ e ∧ η < ρ ∧ η ≤ &1 / &4",
			ByArith(ηDef, radius, sharpness))
		sides := arg.Conjuncts(
			side,
			"η is positive",
			"η is nonnegative",
			"8η ≤ 1",
			"128η ≤ e",
			"η < ρ",
			"η ≤ 1/4")
		modulusNear := arg.Have(
			"|f| is continuous in the coordinates",
			Statement{
				Binders:    "∀w:(num → real). ∀δ:real.",
				Hypotheses: []string{"&0 < δ"},
				Conclusion: "∃s:real. " +
					"    &0 < s ∧ (∀y:(num → real). (∀i:num. i < n ⇒ |w(i) - y(i)| < s) ⇒ ||f(w)| - |f(y)|| < δ)",
			},
			Derive(func(b *Argument) {
				w := b.FixAs[Fun[Nat, Real]]("w")
				δ := b.FixAs[Real]("δ")
				positive := b.Assume()
				s, within := b.UnpackAs[Real](GroupPremises(positive, continuous.At(w, δ)), "s")
				b.Take(s)
				b.Show(
					"the modulus moves no more than f",
					ByArith(within, complex_abs.AbsTriangleReverse))
			}))
		modulus := arg.TermAs[Fun[Fun[Nat, Real], Real]]("λw:(num → real). |f(w)|")
		_, bounded := arg.ObtainAs[Real](
			"|f| is bounded on the cube",
			"∃B:real. ∀y:(num → real). y ∈ «cube» ⇒ ||f(y)|| ≤ B",
			By(
				modulusNear,
				CoordinatewiseContinuous.At(n, modulus),
				EuclideanContinuousCubeBound.At(n, modulus)),
			Named("B"))
		weightBound := arg.Have(
			"so u = re(conj(f(z))·f) is at most |f(z)|·|B| on the cube",
			"∀y:(num → real). y ∈ «cube» ⇒ |re(conj(f(z)) * f(y))| ≤ |f(z)| * |B|",
			Derive(func(b *Argument) {
				y := b.FixAs[Fun[Nat, Real]]("y")
				inCube := b.Assume()
				product := b.TermAs[Complex]("conj(f(z)) * f(y)")
				b.Show(
					"|re w| ≤ |w| and |conj(f(z))·f(y)| = |f(z)|·|f(y)|",
					ByArith(
						inCube,
						bounded.At(y),
						size,
						complex_abs.ReLessEqAbs.At(product),
						complex_abs.AbsMul.At(b.TermAs[Complex]("conj(f(z))"), b.TermAs[Complex]("f(y)")),
						complex_abs.AbsConj.At(b.TermAs[Complex]("f(z)")),
						complex_abs.AbsNonneg.At(b.TermAs[Complex]("f(y)"))))
			}))
		_, qDef := arg.LetAs[Fun[Nat, Real]]("q", "λi:num. COND(z(i) ≤ &1 / &2, z(i), z(i) - η)")
		onBox := arg.Have(
			"on the box of side η at q, inside the cube, u ≥ |f(z)|²/2 and the kernel is at least 1 + e/2",
			Statement{
				Binders: "∀y:(num → real).",
				Hypotheses: []string{
					"y ∈ euclidean_box⟨n⟩(q, λi:num. q(i) + η)",
				},
				Conclusion: "y ∈ «cube» ∧ |f(z)| ^ 2 / &2 ≤ re(conj(f(z)) * f(y)) ∧ &1 + e / &2 ≤ «kernel»(y)",
			},
			Derive(func(b *Argument) {
				y := b.FixAs[Fun[Nat, Real]]("y")
				member := b.Conjuncts(
					b.Unfolded(b.Assume(), euclidean_topology.BoxDef),
					"y is a point of ℝⁿ",
					"each coordinate lies in its side")
				coordinates := b.Have(
					"each coordinate lies in [0, 1] within η of z",
					"∀i:num. i < n ⇒ &0 ≤ y(i) ∧ y(i) ≤ &1 ∧ |z(i) - y(i)| ≤ η",
					Derive(func(c *Argument) {
						i := c.FixAs[Nat]("i")
						below := c.Assume()
						c.Cases(c.TermAs[Bool]("z(i) ≤ &1 / &2"))
						c.When(
							"for z(i) ≤ 1/2 the side is [z(i), z(i) + η)",
							func(d *Argument, low Fact) {
								d.Show(
									"inside [0, 1]",
									ByArith(low, qDef, sides[0], sides[5], unit.At(i), member[1].At(i), below))
							})
						c.Otherwise(
							"for z(i) > 1/2 the side is [z(i) − η, z(i))",
							func(d *Argument, high Fact) {
								d.Show(
									"inside [0, 1]",
									ByArith(high, qDef, sides[0], sides[5], unit.At(i), member[1].At(i), below))
							})
					}))
				within := b.Have(
					"so y lies within ρ of z",
					"∀i:num. i < n ⇒ |z(i) - y(i)| < ρ",
					Derive(func(c *Argument) {
						i := c.FixAs[Nat]("i")
						below := c.Assume()
						c.Show(
							"η < ρ",
							ByArith(sides[4], below, coordinates.At(i)))
					}))
				closeTo := b.Have(
					"within η in each coordinate",
					"∀j:num. j < n ⇒ |z(j) - y(j)| ≤ η",
					Derive(func(c *Argument) {
						j := c.FixAs[Nat]("j")
						below := c.Assume()
						c.Show(
							"from the coordinates",
							ByArith(below, coordinates.At(j)))
					}))
				inCube := b.Have(
					"y lies in the cube",
					"y ∈ «cube»",
					By(member[0], coordinates))
				nearValue := b.Have(
					"f(y) is within |f(z)|/2 of f(z)",
					"|f(z) - f(y)| < |f(z)| / &2",
					By(within, nearRadius.At(y)))
				large := b.Have(
					"so u(y) exceeds |f(z)|²/2",
					"|f(z)| ^ 2 / &2 ≤ re(conj(f(z)) * f(y))",
					ByArith(GroupPremises(
						nearValue, RealPartNearPeak.At(arg.TermAs[Complex]("f(z)"), b.TermAs[Complex]("f(y)")))))
				peakValue := b.Have(
					"and the kernel is at least 1 + e/2",
					"&1 + e / &2 ≤ «kernel»(y)",
					By(GroupPremises(
						sharpParts[0], sides[1], sides[2], sides[3], closeTo, KernelPeak.At(n, z, y, e, η))))
				b.Show(
					"near z, u and the kernel are large",
					By(inCube, large, peakValue))
			}))
		awayFromPeak := arg.Have(
			"where u is negative on the cube the kernel is at most 1 in modulus",
			"∀y:(num → real). y ∈ «cube» ∧ re(conj(f(z)) * f(y)) < &0 ⇒ |«kernel»(y)| ≤ &1",
			Derive(func(b *Argument) {
				y := b.FixAs[Fun[Nat, Real]]("y")
				negative := b.Conjuncts(
					b.Assume(),
					"y lies in the cube",
					"u(y) is negative")
				large := b.SupposeNot()
				deficits := b.Have(
					"then every cos 2π(z_j − y_j) lies within e(n + 1) = τ of 1",
					"∀j:num. j < n ⇒ &1 - cos(&2 * π * (z(j) - y(j))) < &2 * sin(π * ρ) ^ 2",
					Derive(func(c *Argument) {
						j := c.FixAs[Nat]("j")
						below := c.Assume()
						exceeds := c.Have(
							"|p(y)| > 1",
							"&1 < |«kernel»(y)|",
							ByArith(large))
						c.Show(
							"the kernel exceeds 1 in modulus",
							ByArith(
								τDef,
								sharpness,
								GroupPremises(sharpParts[0], exceeds, below, KernelAwayFromPeak.At(n, z, y, e, j))))
					}))
				nearby := b.Have(
					"so y is near z modulo ℤⁿ, and f(y) is within |f(z)|/2 of f(z)",
					"|f(z) - f(y)| < |f(z)| / &2",
					By(
						nearRadius,
						periodic,
						radius,
						deficits,
						NearModuloLattice.At(n, f, z, y, arg.TermAs[Real]("ρ"), arg.TermAs[Real]("|f(z)| / &2"))))
				b.Show(
					"where u would be positive",
					ByArith(
						negative[1],
						size,
						GroupPremises(
							nearby, RealPartNearPeak.At(arg.TermAs[Complex]("f(z)"), b.TermAs[Complex]("f(y)")))))
			}))
		space := arg.TermAs[Set[Fun[Nat, Real]]]("{x:num → real | vec⟨n⟩(&0, x)}")
		borel := arg.TermAs[Set[Set[Fun[Nat, Real]]]]("borel_sets(euclidean_topology(n))")
		measure := arg.TermAs[Fun[Set[Fun[Nat, Real]], extended_nonneg_real.ExtendedNonnegReal]](
			"product_lebesgue(n)")
		lebesgue := product_coordinates.ProductLebesgueMeasureOn.At(n)
		vanishing := arg.Have(
			"the weight u·p^{2m} on the cube is integrable with integral 0, for every m",
			"∀m:num. "+
				"    real_integrable({x:num → real | vec⟨n⟩(&0, x)}, "+
				"        borel_sets(euclidean_topology(n)), "+
				"        product_lebesgue(n), "+
				"        λy:(num → real). "+
				"            COND((∀j:num. j < n ⇒ &0 ≤ y(j) ∧ y(j) ≤ &1), "+
				"                re(conj(f(z)) * f(y)) * «kernel»(y) ^ (2 * m), "+
				"                &0)) ∧ "+
				"    measure_integral({x:num → real | vec⟨n⟩(&0, x)}, "+
				"        borel_sets(euclidean_topology(n)), "+
				"        product_lebesgue(n), "+
				"        λy:(num → real). "+
				"            COND((∀j:num. j < n ⇒ &0 ≤ y(j) ∧ y(j) ≤ &1), "+
				"                re(conj(f(z)) * f(y)) * «kernel»(y) ^ (2 * m), "+
				"                &0)) = "+
				"    &0",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("m")
				double := b.TermAs[Nat]("2 * m")
				annihilated := b.Conjuncts(
					GroupPremises(
						continuous,
						coefficients,
						KernelAnnihilated.At(
							n,
							f,
							z,
							b.TermAs[Real]("&1 + e - &n / (&n + &1)"),
							b.TermAs[Real]("&1 / (&n + &1)"),
							double)),
					"f times the power of the kernel is integrable on the cube",
					"with integral 0")
				cut := b.TermAs[Fun[Fun[Nat, Real], Complex]](
					"λy:(num → real). " +
						"    COND((∀j:num. j < n ⇒ &0 ≤ y(j) ∧ y(j) ≤ &1), " +
						"        f(y) * complex_of_real(«kernel»(y) ^ (2 * m)), " +
						"        &0)")
				scaled := b.Conjuncts(
					GroupPremises(
						lebesgue,
						annihilated[0],
						complex_measure_integral.ComplexIntegralScale.At(
							space, borel, measure, cut, b.TermAs[Complex]("conj(f(z))"))),
					"so is its multiple by conj(f(z))",
					"with the multiple of the integral")
				scaledCut := b.TermAs[Fun[Fun[Nat, Real], Complex]](
					"λy:(num → real). " +
						"    conj(f(z)) * " +
						"    COND((∀j:num. j < n ⇒ &0 ≤ y(j) ∧ y(j) ≤ &1), " +
						"        f(y) * complex_of_real(«kernel»(y) ^ (2 * m)), " +
						"        &0)")
				realParts := b.Conjuncts(
					GroupPremises(
						scaled[0], complex_measure_integral.ComplexIntegrableParts.At(space, borel, measure, scaledCut)),
					"its real part is integrable",
					"and so is its imaginary part")
				integralParts := b.Conjuncts(
					complex_measure_integral.ComplexIntegralParts.At(space, borel, measure, scaledCut),
					"the real part of the integral is the integral of the real part",
					"and so for the imaginary part")
				weight := b.Have(
					"the real part of conj(f(z)) times the cut-off is the weight u·p^{2m}",
					"(λy:(num → real). "+
						"    re(conj(f(z)) * "+
						"        COND((∀j:num. j < n ⇒ &0 ≤ y(j) ∧ y(j) ≤ &1), "+
						"            f(y) * complex_of_real(«kernel»(y) ^ (2 * m)), "+
						"            &0))) = "+
						"(λy:(num → real). "+
						"    COND((∀j:num. j < n ⇒ &0 ≤ y(j) ∧ y(j) ≤ &1), "+
						"        re(conj(f(z)) * f(y)) * «kernel»(y) ^ (2 * m), "+
						"        &0))",
					Funext(),
					Derive(func(c *Argument) {
						c.FixAs[Fun[Nat, Real]]("y")
						power := c.TermAs[Real]("«kernel»(y) ^ (2 * m)")
						regroup := c.Have(
							"regroup the product",
							"conj(f(z)) * (f(y) * complex_of_real(«kernel»(y) ^ (2 * m))) = "+
								"conj(f(z)) * f(y) * complex_of_real(«kernel»(y) ^ (2 * m))",
							ByArith())
						c.Show(
							"a real factor scales the real part",
							CondRewrite(),
							regroup.Rw(),
							ByArith(
								complex_field.PartsMul.At(
									c.TermAs[Complex]("conj(f(z)) * f(y)"),
									c.TermAs[Complex]("complex_of_real(«kernel»(y) ^ (2 * m))")),
								complex_field.PartsOfReal.At(power),
								complex_field.PartsMul.At(
									c.TermAs[Complex]("conj(f(z))"), c.TermAs[Complex]("complex_of_real(&0)")),
								complex_field.PartsOfReal.At(c.TermAs[Real]("&0"))))
					}))
				b.Show(
					"the integral of the weight is the real part of conj(f(z))·0",
					weight.RwRev(),
					ByArith(
						realParts[0],
						integralParts[0],
						scaled[1],
						annihilated[1],
						complex_field.PartsOfReal.At(b.TermAs[Real]("&0"))))
			}))
		peakHeight := arg.Have(
			"|f(z)|²/2 is positive",
			"&0 < |f(z)| ^ 2 / &2",
			ByArith(size))
		peakSize := arg.Have(
			"1 + e/2 exceeds 1",
			"&1 < &1 + e / &2",
			ByArith(sharpParts[0]))
		floorBound := arg.Have(
			"|f(z)|·|B| is nonnegative",
			"&0 ≤ |f(z)| * |B|",
			ByArith(size, real_sgn_abs.AbsNonneg.At(arg.TermAs[Real]("B"))))
		volume := arg.Have(
			"c·ηⁿ·e is positive",
			"&0 < |f(z)| ^ 2 / &2 * η ^ n * e",
			ByArith(peakHeight, sharpParts[0], real_pow.PowPos.At(η, n), sides[0]))
		N, beyond := arg.ObtainAs[Nat](
			"take N past M/(c·ηⁿ·e)",
			"∃N:num. |f(z)| * |B| / (|f(z)| ^ 2 / &2 * η ^ n * e) < &N",
			By(real_archimedean.ExistsNumStrictlyAbove.At(
				arg.TermAs[Real]("|f(z)| * |B| / (|f(z)| ^ 2 / &2 * η ^ n * e)"))),
			Named("N"))
		bernoulli := arg.Have(
			"by Bernoulli, A^{2N} ≥ 1 + N·e",
			"&1 + &(2 * N) * (e / &2) ≤ (&1 + e / &2) ^ (2 * N)",
			By(
				arg.Have(
					"e/2 ≥ −1",
					"-&1 ≤ e / &2",
					ByArith(sharpParts[0])),
				real_pow.Bernoulli.At(arg.TermAs[Real]("e / &2"), arg.TermAs[Nat]("2 * N"))))
		lowPeak := arg.Have(
			"c·ηⁿ is positive",
			"&0 < |f(z)| ^ 2 / &2 * η ^ n",
			ByArith(peakHeight, GroupPremises(sides[0], real_pow.PowPos.At(η, n))))
		cleared := arg.Have(
			"N·c·ηⁿ·e exceeds M",
			"|f(z)| * |B| < &N * (|f(z)| ^ 2 / &2 * η ^ n * e)",
			ByArith(beyond, volume))
		dominates := arg.Have(
			"then the peak dominates: M < c·ηⁿ·A^{2N}",
			"|f(z)| * |B| < |f(z)| ^ 2 / &2 * η ^ n * (&1 + e / &2) ^ (2 * N)",
			ByArith(cleared, bernoulli, lowPeak, volume))
		positive := arg.Have(
			"so the integral of the weight at N is positive",
			"&0 < "+
				"measure_integral({x:num → real | vec⟨n⟩(&0, x)}, "+
				"    borel_sets(euclidean_topology(n)), "+
				"    product_lebesgue(n), "+
				"    λy:(num → real). "+
				"        COND((∀j:num. j < n ⇒ &0 ≤ y(j) ∧ y(j) ≤ &1), "+
				"            re(conj(f(z)) * f(y)) * «kernel»(y) ^ (2 * N), "+
				"            &0))",
			By(
				GroupPremises(
					arg.Conjuncts(
						vanishing.At(N),
						"the weight at N is integrable",
						"with integral 0")[0],
					sides[0],
					peakHeight,
					peakSize,
					floorBound,
					weightBound,
					onBox,
					awayFromPeak,
					dominates,
					At(PeakedIntegralPositive,
						n,
						arg.TermAs[Fun[Fun[Nat, Real], Real]]("λy:(num → real). re(conj(f(z)) * f(y))"),
						arg.TermAs[Fun[Fun[Nat, Real], Real]]("«kernel»"),
						arg.TermAs[Fun[Nat, Real]]("q"),
						η,
						arg.TermAs[Real]("|f(z)| ^ 2 / &2"),
						arg.TermAs[Real]("|f(z)| * |B|"),
						arg.TermAs[Real]("&1 + e / &2"),
						N))))
		arg.Show(
			"but it is 0",
			ByArith(positive, vanishing.At(N)))
	}),
})}
