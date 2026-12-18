package tensor_spectrum_geometry

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_exp_log"
	"github.com/euc-ai/xugo/library/proofs/real/real_sgn_abs"
	"github.com/euc-ai/xugo/library/proofs/real/real_topology"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/topology/compact"
	"github.com/euc-ai/xugo/library/proofs/topology/continuous"
	"github.com/euc-ai/xugo/library/proofs/topology/real_valued"
	"github.com/euc-ai/xugo/library/proofs/topology/separation"
	"github.com/euc-ai/xugo/library/proofs/topology/spectral_separation"
	"github.com/euc-ai/xugo/library/proofs/topology/topological_space"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/asymptotic_spectrum"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/registry"
)

// TensorPairSeparatesCompact — on finitely many sites, at least one, a point of
// the normalized spectrum outside a compact set of it is separated from the set by
// two tensors on the sites, both positive on the normalized spectrum: the point is
// larger at the first, every point of the set at the second. The spectrum is a
// compact Hausdorff space, so a continuous function is −1 at the point and 1 on
// the set; evaluations at tensors form a log-lattice that separates points, so a
// normalized log difference of two of them approximates that function within one,
// and its sign at the point and on the set orders the two tensors.
var TensorPairSeparatesCompact = tensorPairSeparatesCompactThm{family.Add(registry.ProofEntry{
	Name: "TensorPairSeparatesCompact",
	Key:  "prop_b222124a2bf20151",
	Build: family.Sections(Statement{
		Binders: "∀R:comm_ring_on(A). " +
			"∀J:set(B). " +
			"∀K:set(site_tensor(A, B) → real). " +
			"∀p:(site_tensor(A, B) → real).",
		Hypotheses: []string{
			"finite(J)",
			"J ≠ ∅",
			"p ∈ compact_spectrum(R, J)",
			"p ∉ K",
			"compact_in(spectrum_topology(R, J), K)",
		},
		Conclusion: "∃T U:site_tensor(A, B). " +
			"    site_tensor_on(R, J, T) ∧ " +
			"    site_tensor_on(R, J, U) ∧ " +
			"    (∀x:(site_tensor(A, B) → real). x ∈ compact_spectrum(R, J) ⇒ &0 < x(T) ∧ &0 < x(U)) ∧ " +
			"    p(U) < p(T) ∧ " +
			"    (∀x:(site_tensor(A, B) → real). x ∈ K ⇒ x(T) < x(U))",
	}, func(ctx *Script, headline string) *GoalStackNode {
		pointsDiffer := ctx.Lemma(Statement{
			Binders: "∀R:ring_ops(A). ∀J:set(B). ∀x y:(site_tensor(A, B) → real).",
			Hypotheses: []string{
				"x ∈ compact_spectrum(R, J)",
				"y ∈ compact_spectrum(R, J)",
				"x ≠ y",
			},
			Conclusion: "∃T:site_tensor(A, B). site_tensor_on(R, J, T) ∧ x(T) ≠ y(T)",
		}, func(
			a *Argument,
			R *Expr[RingOps[A]],
			J *Expr[Set[B]],
			x, y *Arrow[SiteTensor[A, B], Real],
			xIn, yIn, distinct Fact,
		) {
			xVanishes := a.Have(
				"x vanishes off the tensors on J",
				"∀T:site_tensor(A, B). ¬site_tensor_on(R, J, T) ⇒ x(T) = &0",
				BySets(Normalized, xIn, CompactSpectrumDef.At(R, J)))
			yVanishes := a.Have(
				"y vanishes off the tensors on J",
				"∀T:site_tensor(A, B). ¬site_tensor_on(R, J, T) ⇒ y(T) = &0",
				BySets(Normalized, yIn, CompactSpectrumDef.At(R, J)))
			a.Show(
				"so x and y, which differ somewhere, differ at a tensor on J",
				By(xVanishes, yVanishes, distinct))
		})
		logLattice := ctx.Lemma(Statement{
			Binders: "∀R:comm_ring_on(A). " +
				"∀J:set(B). " +
				"∀priceFunctions:set((site_tensor(A, B) → real) → real).",
			Hypotheses: []string{
				"finite(J)",
				"J ≠ ∅",
				"priceFunctions = " +
					"{g:(site_tensor(A, B) → real) → real | " +
					"    ∃T:site_tensor(A, B). " +
					"        site_tensor_on(R, J, T) ∧ " +
					"        (∀x:(site_tensor(A, B) → real). x ∈ compact_spectrum(R, J) ⇒ g(x) = x(T) ∧ &0 < g(x))}",
			},
			Conclusion: "(λx:(site_tensor(A, B) → real). &1) ∈ priceFunctions ∧ " +
				"(∀g:((site_tensor(A, B) → real) → real). " +
				"    g ∈ priceFunctions ⇒ " +
				"    continuous_map(spectrum_topology(R, J), real_topology, g) ∧ " +
				"    (∀x:(site_tensor(A, B) → real). x ∈ compact_spectrum(R, J) ⇒ &0 < g(x))) ∧ " +
				"(∀g h:((site_tensor(A, B) → real) → real). " +
				"    g ∈ priceFunctions ∧ h ∈ priceFunctions ⇒ " +
				"    (λx:(site_tensor(A, B) → real). g(x) + h(x)) ∈ priceFunctions ∧ " +
				"    (λx:(site_tensor(A, B) → real). g(x) * h(x)) ∈ priceFunctions) ∧ " +
				"(∀x y:(site_tensor(A, B) → real). " +
				"    x ∈ compact_spectrum(R, J) ∧ y ∈ compact_spectrum(R, J) ∧ x ≠ y ⇒ " +
				"    ∃g:((site_tensor(A, B) → real) → real). g ∈ priceFunctions ∧ g(x) ≠ g(y))",
		}, func(
			a *Argument,
			R comm_ring.CommRingFact[on.R],
			J *Expr[Set[B]],
			priceFunctions *Expr[Set[Fun[Fun[SiteTensor[A, B], Real], Real]]],
			finiteJ, nonempty, classDef Fact,
		) {
			ring := a.TermAs[RingOps[A]]("R")
			topology := a.TermAs[Set[Set[Fun[SiteTensor[A, B], Real]]]]("spectrum_topology(R, J)")
			membership := a.Have(
				"a price function is evaluation at a tensor on J, positive on the normalized spectrum",
				"∀g:((site_tensor(A, B) → real) → real). "+
					"    g ∈ priceFunctions ⇔ "+
					"    ∃T:site_tensor(A, B). "+
					"        site_tensor_on(R, J, T) ∧ "+
					"        (∀x:(site_tensor(A, B) → real). x ∈ compact_spectrum(R, J) ⇒ g(x) = x(T) ∧ &0 < g(x))",
				BySets(Normalized, classDef))
			points := a.Have(
				"the points of the spectrum topology are the normalized spectrum",
				"⋃spectrum_topology(R, J) = compact_spectrum(R, J)",
				By(R, finiteJ, nonempty, NormalizedSpectrumSpace.At(ring, J)))
			evaluations := a.Have(
				"evaluation at a tensor on J is continuous on the normalized spectrum",
				Statement{
					Binders: "∀T:site_tensor(A, B).",
					Hypotheses: []string{
						"site_tensor_on(R, J, T)",
					},
					Conclusion: "continuous_map(spectrum_topology(R, J), " +
						"    real_topology, " +
						"    λf:(site_tensor(A, B) → real). f(T))",
				},
				By(R, finiteJ, nonempty, NormalizedSpectrumSpace.At(ring, J)))
			unitOn := a.Have(
				"the unit is a tensor on J",
				"site_tensor_on(R, J, site_unit(R))",
				By(R, finiteJ, site_tensor.UnitOn.Read(R).At(J)))
			a.Show(
				"the price functions contain one, are continuous and positive, "+
					"are closed under sums and products, and separate points",
				SplitConjAll(
					Case(
						"the constant one is evaluation at the unit tensor",
						Derive(func(b *Argument) {
							realized := b.Have(
								"the unit tensor realizes the constant one",
								"∃T:site_tensor(A, B). "+
									"    site_tensor_on(R, J, T) ∧ "+
									"    (∀x:(site_tensor(A, B) → real). x ∈ compact_spectrum(R, J) ⇒ &1 = x(T) ∧ &0 < &1)",
								Witness(b.TermAs[SiteTensor[A, B]]("site_unit(R)")),
								SplitConj(
									Case(
										"the unit is a tensor on J",
										By(unitOn)),
									Case(
										"every normalized point is one at the unit",
										Derive(func(c *Argument) {
											x := c.FixAs[Fun[SiteTensor[A, B], Real]]("x")
											normal := c.Assume()
											spectral := c.Have(
												"x is a spectral point",
												"asymptotic_spectrum(R, J, x)",
												BySets(Normalized, normal, CompactSpectrumDef.At(ring, J)))
											c.Show(
												"a spectral point is one at the unit, and one is positive",
												SplitConj(
													Case(
														"x is one at the unit",
														By(spectral, asymptotic_spectrum.SpectralUnit.At(ring, J, x))),
													Case(
														"one is positive",
														ByArith(Normalized))))
										}))))
							b.Show(
								"so the constant one is a price function",
								By(
									membership.At(
										b.TermAs[Fun[Fun[SiteTensor[A, B], Real], Real]]("λx:(site_tensor(A, B) → real). &1")),
									realized))
						})),
					Case(
						"a price function is continuous and positive",
						Derive(func(b *Argument) {
							g := b.FixAs[Fun[Fun[SiteTensor[A, B], Real], Real]]("g")
							isPrice := b.Assume()
							T, realized := b.ObtainAs[SiteTensor[A, B]](
								"g is evaluation at a tensor T on J",
								"∃T:site_tensor(A, B). "+
									"    site_tensor_on(R, J, T) ∧ "+
									"    (∀x:(site_tensor(A, B) → real). x ∈ compact_spectrum(R, J) ⇒ g(x) = x(T) ∧ &0 < g(x))",
								By(isPrice, membership.At(g)),
								Named("T"))
							parts := b.Conjuncts(
								realized,
								"T is a tensor on J",
								"g is evaluation at T, positive on the spectrum")
							onT, evaluates := parts[0], parts[1]
							b.Show(
								"evaluation at T is continuous, and g is positive",
								SplitConj(
									Case(
										"g agrees with the continuous evaluation at T on the points of the space",
										Derive(func(c *Argument) {
											agrees := c.Have(
												"g is evaluation at T on the points of the space",
												"∀x:(site_tensor(A, B) → real). x ∈ ⋃spectrum_topology(R, J) ⇒ x(T) = g(x)",
												By(Normalized, evaluates, points))
											c.Show(
												"so g is continuous",
												By(
													agrees,
													evaluations.At(T),
													onT,
													continuous.Eq.At(
														topology,
														c.TermAs[Set[Set[Real]]]("real_topology"),
														c.TermAs[Fun[Fun[SiteTensor[A, B], Real], Real]]("λx:(site_tensor(A, B) → real). x(T)"),
														g)))
										})),
									Case(
										"g is positive on the normalized spectrum",
										By(evaluates))))
						})),
					Case(
						"the sum and the product of price functions are evaluations at the direct sum and the product",
						Derive(func(b *Argument) {
							g := b.FixAs[Fun[Fun[SiteTensor[A, B], Real], Real]]("g")
							h := b.FixAs[Fun[Fun[SiteTensor[A, B], Real], Real]]("h")
							both := b.Assume()
							T, gRealized := b.ObtainAs[SiteTensor[A, B]](
								"g is evaluation at a tensor T on J",
								"∃T:site_tensor(A, B). "+
									"    site_tensor_on(R, J, T) ∧ "+
									"    (∀x:(site_tensor(A, B) → real). x ∈ compact_spectrum(R, J) ⇒ g(x) = x(T) ∧ &0 < g(x))",
								By(both, membership.At(g)),
								Named("T"))
							gParts := b.Conjuncts(
								gRealized,
								"T is a tensor on J",
								"g is evaluation at T, positive on the spectrum")
							onT, gEvaluates := gParts[0], gParts[1]
							U, hRealized := b.ObtainAs[SiteTensor[A, B]](
								"h is evaluation at a tensor U on J",
								"∃U:site_tensor(A, B). "+
									"    site_tensor_on(R, J, U) ∧ "+
									"    (∀x:(site_tensor(A, B) → real). x ∈ compact_spectrum(R, J) ⇒ h(x) = x(U) ∧ &0 < h(x))",
								By(both, membership.At(h)),
								Named("U"))
							hParts := b.Conjuncts(
								hRealized,
								"U is a tensor on J",
								"h is evaluation at U, positive on the spectrum")
							onU, hEvaluates := hParts[0], hParts[1]
							b.Show(
								"the sum is evaluation at T ⊕ U and the product at T ⊗ U",
								SplitConj(
									Case(
										"g + h is evaluation at the direct sum of T and U",
										Derive(func(c *Argument) {
											realized := c.Have(
												"the direct sum realizes g + h",
												"∃W:site_tensor(A, B). "+
													"    site_tensor_on(R, J, W) ∧ "+
													"    (∀x:(site_tensor(A, B) → real). "+
													"        x ∈ compact_spectrum(R, J) ⇒ g(x) + h(x) = x(W) ∧ &0 < g(x) + h(x))",
												Witness(c.TermAs[SiteTensor[A, B]]("site_direct_sum(R, J, T, U)")),
												SplitConj(
													Case(
														"the direct sum is a tensor on J",
														By(R, onT, onU, site_tensor.DirectSumOn.Read(R).At(J, T, U))),
													Case(
														"every normalized point is additive on the direct sum",
														Derive(func(d *Argument) {
															x := d.FixAs[Fun[SiteTensor[A, B], Real]]("x")
															normal := d.Assume()
															spectral := d.Have(
																"x is a spectral point",
																"asymptotic_spectrum(R, J, x)",
																BySets(Normalized, normal, CompactSpectrumDef.At(ring, J)))
															d.Show(
																"x adds across the direct sum, and a sum of positives is positive",
																SplitConj(
																	Case(
																		"x is additive on the direct sum",
																		By(
																			Normalized,
																			onT,
																			onU,
																			spectral,
																			normal,
																			gEvaluates.At(x),
																			hEvaluates.At(x),
																			asymptotic_spectrum.SpectralDirectSum.At(ring, J, x, T, U))),
																	Case(
																		"a sum of positives is positive",
																		ByArith(Normalized, normal, gEvaluates.At(x), hEvaluates.At(x)))))
														}))))
											c.Show(
												"so g + h is a price function",
												By(
													membership.At(c.TermAs[Fun[Fun[SiteTensor[A, B], Real], Real]](
														"λx:(site_tensor(A, B) → real). g(x) + h(x)")),
													realized))
										})),
									Case(
										"g · h is evaluation at the product of T and U",
										Derive(func(c *Argument) {
											realized := c.Have(
												"the product realizes g · h",
												"∃W:site_tensor(A, B). "+
													"    site_tensor_on(R, J, W) ∧ "+
													"    (∀x:(site_tensor(A, B) → real). "+
													"        x ∈ compact_spectrum(R, J) ⇒ g(x) * h(x) = x(W) ∧ &0 < g(x) * h(x))",
												Witness(c.TermAs[SiteTensor[A, B]]("site_product(R, T, U)")),
												SplitConj(
													Case(
														"the product is a tensor on J",
														By(R, onT, onU, site_tensor.ProductOn.Read(R).At(J, T, U))),
													Case(
														"every normalized point is multiplicative on the product",
														Derive(func(d *Argument) {
															x := d.FixAs[Fun[SiteTensor[A, B], Real]]("x")
															normal := d.Assume()
															spectral := d.Have(
																"x is a spectral point",
																"asymptotic_spectrum(R, J, x)",
																BySets(Normalized, normal, CompactSpectrumDef.At(ring, J)))
															d.Show(
																"x multiplies across the product, and a product of positives is positive",
																SplitConj(
																	Case(
																		"x is multiplicative on the product",
																		By(
																			onT,
																			onU,
																			spectral,
																			normal,
																			gEvaluates.At(x),
																			hEvaluates.At(x),
																			asymptotic_spectrum.SpectralProduct.At(ring, J, x, T, U))),
																	Case(
																		"a product of positives is positive",
																		ByArith(Normalized, normal, gEvaluates.At(x), hEvaluates.At(x)))))
														}))))
											c.Show(
												"so g · h is a price function",
												By(
													membership.At(c.TermAs[Fun[Fun[SiteTensor[A, B], Real], Real]](
														"λx:(site_tensor(A, B) → real). g(x) * h(x)")),
													realized))
										}))))
						})),
					Case(
						"two distinct normalized points differ at the price function of a tensor plus one",
						Derive(func(b *Argument) {
							x := b.FixAs[Fun[SiteTensor[A, B], Real]]("x")
							y := b.FixAs[Fun[SiteTensor[A, B], Real]]("y")
							distinct := b.Assume()
							T, differ := b.ObtainAs[SiteTensor[A, B]](
								"x and y differ at a tensor T on J",
								"∃T:site_tensor(A, B). site_tensor_on(R, J, T) ∧ x(T) ≠ y(T)",
								By(
									distinct,
									At(ctx.AtTypeVars(pointsDiffer, TypeBinder.BindA[A](), TypeBinder.BindB[B]()), ring, J, x, y)),
								Named("T"))
							differParts := b.Conjuncts(
								differ,
								"T is a tensor on J",
								"x and y differ at T")
							onT, differAtT := differParts[0], differParts[1]
							b.Show(
								"evaluation at T plus one separates x from y",
								Witness(
									b.TermAs[Fun[Fun[SiteTensor[A, B], Real], Real]]("λf:(site_tensor(A, B) → real). f(T) + &1")),
								SplitConj(
									Case(
										"evaluation at T plus one is a price function, realized by T ⊕ unit",
										Derive(func(c *Argument) {
											realized := c.Have(
												"the direct sum of T and the unit realizes it",
												"∃W:site_tensor(A, B). "+
													"    site_tensor_on(R, J, W) ∧ "+
													"    (∀x:(site_tensor(A, B) → real). "+
													"        x ∈ compact_spectrum(R, J) ⇒ x(T) + &1 = x(W) ∧ &0 < x(T) + &1)",
												Witness(c.TermAs[SiteTensor[A, B]]("site_direct_sum(R, J, T, site_unit(R))")),
												SplitConj(
													Case(
														"T ⊕ unit is a tensor on J",
														By(
															R,
															onT,
															unitOn,
															site_tensor.DirectSumOn.Read(R).At(J, T, c.TermAs[SiteTensor[A, B]]("site_unit(R)")))),
													Case(
														"at every normalized point it is the value at T plus one",
														Derive(func(d *Argument) {
															z := d.FixAs[Fun[SiteTensor[A, B], Real]]("z")
															normal := d.Assume()
															spectral := d.Have(
																"z is a spectral point",
																"asymptotic_spectrum(R, J, z)",
																BySets(Normalized, normal, CompactSpectrumDef.At(ring, J)))
															d.Show(
																"z adds across T ⊕ unit, and z(T) + 1 is positive",
																SplitConj(
																	Case(
																		"z is additive there and one at the unit",
																		By(
																			Normalized,
																			onT,
																			unitOn,
																			spectral,
																			asymptotic_spectrum.SpectralUnit.At(ring, J, z),
																			asymptotic_spectrum.SpectralDirectSum.At(
																				ring,
																				J,
																				z,
																				T,
																				d.TermAs[SiteTensor[A, B]]("site_unit(R)")))),
																	Case(
																		"z is nonnegative at T",
																		ByArith(Normalized, onT, spectral, asymptotic_spectrum.SpectralNonneg.At(ring, J, z, T)))))
														}))))
											c.Show(
												"so evaluation at T plus one is a price function",
												By(
													membership.At(c.TermAs[Fun[Fun[SiteTensor[A, B], Real], Real]](
														"λx:(site_tensor(A, B) → real). x(T) + &1")),
													realized))
										})),
									Case(
										"x(T) + 1 and y(T) + 1 differ",
										ByArith(Normalized, differAtT))))
						}))))
		})
		logEstimates := ctx.Lemma(Statement{
			Binders: "∀a b d:real.",
			Hypotheses: []string{
				"&0 < a",
				"&0 < b",
				"&0 < d",
			},
			Conclusion: "(|-&1 - (log(a) - log(b)) / d| < &1 ⇒ a < b) ∧ " +
				"(|&1 - (log(a) - log(b)) / d| < &1 ⇒ b < a)",
		}, func(arg *Argument, a, b, d *Expr[Real], aPositive, bPositive, dPositive Fact) {
			quotient := arg.TermAs[Real]("(log(a) - log(b)) / d")
			arg.Show(
				"within one of ∓1, the normalized log difference has the sign that orders a and b",
				SplitConj(
					Case(
						"within one of −1, the log difference is negative, so a < b",
						Derive(func(c *Argument) {
							near := c.Assume()
							negative := c.Have(
								"the normalized log difference is negative",
								"(log(a) - log(b)) / d < &0",
								ByArith(
									Normalized,
									near,
									real_sgn_abs.AbsBetween.At(quotient, c.TermAs[Real]("-&1"), c.TermAs[Real]("&1"))))
							logs := c.Have(
								"so log(a) < log(b)",
								"log(a) < log(b)",
								ByArith(Normalized, aPositive, bPositive, dPositive, negative))
							c.Show(
								"the logarithm is increasing",
								By(aPositive, bPositive, logs, real_exp_log.LogLessIff.At(a, b)))
						})),
					Case(
						"within one of 1, the log difference is positive, so b < a",
						Derive(func(c *Argument) {
							near := c.Assume()
							positive := c.Have(
								"the normalized log difference is positive",
								"&0 < (log(a) - log(b)) / d",
								ByArith(
									Normalized,
									near,
									real_sgn_abs.AbsBetween.At(quotient, c.TermAs[Real]("&1"), c.TermAs[Real]("&1"))))
							logs := c.Have(
								"so log(b) < log(a)",
								"log(b) < log(a)",
								ByArith(Normalized, aPositive, bPositive, dPositive, positive))
							c.Show(
								"the logarithm is increasing",
								By(aPositive, bPositive, logs, real_exp_log.LogLessIff.At(b, a)))
						}))))
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			R comm_ring.CommRingFact[on.R],
			J *Expr[Set[B]],
			K *Expr[Set[Fun[SiteTensor[A, B], Real]]],
			p *Arrow[SiteTensor[A, B], Real],
			finiteJ, nonempty, normalized, outside, compactK Fact,
		) {
			ring := a.TermAs[RingOps[A]]("R")
			topology := a.TermAs[Set[Set[Fun[SiteTensor[A, B], Real]]]]("spectrum_topology(R, J)")
			space := NormalizedSpectrumSpace.At(ring, J)
			isTopology := a.Have(
				"the spectrum topology is a topology",
				"is_topology(spectrum_topology(R, J))",
				By(R, finiteJ, nonempty, space))
			hausdorff := a.Have(
				"it is Hausdorff",
				"hausdorff(spectrum_topology(R, J))",
				By(R, finiteJ, nonempty, space))
			points := a.Have(
				"its points are the normalized spectrum",
				"⋃spectrum_topology(R, J) = compact_spectrum(R, J)",
				By(R, finiteJ, nonempty, space))
			compactSpectrum := a.Have(
				"the normalized spectrum is compact",
				"compact_in(spectrum_topology(R, J), compact_spectrum(R, J))",
				By(R, finiteJ, nonempty, space))
			compactSpace := a.Have(
				"so the whole space is compact",
				"compact_in(spectrum_topology(R, J), ⋃spectrum_topology(R, J))",
				By(Normalized, points, compactSpectrum))
			normal := a.Have(
				"a compact Hausdorff space is normal",
				"normal_space(spectrum_topology(R, J))",
				By(hausdorff, isTopology, compactSpace, separation.CompactHausdorffNormal.At(topology)))
			t1 := a.Have(
				"a Hausdorff space is T1",
				"t1_space(spectrum_topology(R, J))",
				By(hausdorff, separation.HausdorffImpT1.At(topology)))
			regular := a.Have(
				"a normal T1 space is completely regular",
				"completely_regular_space(spectrum_topology(R, J))",
				By(isTopology, normal, t1, real_valued.NormalT1ImpCompletelyRegular.At(topology)))
			closedK := a.Have(
				"a compact set of a Hausdorff space is closed",
				"closed_in(spectrum_topology(R, J), K)",
				By(hausdorff, isTopology, compactK, compact.CompactClosed.At(topology, K)))
			pPoint := a.Have(
				"p is a point of the space",
				"p ∈ ⋃spectrum_topology(R, J)",
				By(Normalized, points, normalized))
			inSpace := a.Have(
				"K lies in the space",
				"K ⊆ ⋃spectrum_topology(R, J)",
				By(closedK, topological_space.ClosedInDef.At(topology, K)))
			u, urysohn := a.ObtainAs[Fun[Fun[SiteTensor[A, B], Real], Real]](
				"complete regularity gives a continuous u in [0, 1], zero at p and one on K",
				"∃u:((site_tensor(A, B) → real) → real). "+
					"    continuous_map(spectrum_topology(R, J), real_topology, u) ∧ "+
					"    (∀y:(site_tensor(A, B) → real). y ∈ ⋃spectrum_topology(R, J) ⇒ &0 ≤ u(y) ∧ u(y) ≤ &1) ∧ "+
					"    u(p) = &0 ∧ "+
					"    (∀y:(site_tensor(A, B) → real). y ∈ K ⇒ u(y) = &1)",
				regular.Simp(Fwd(real_valued.CompletelyRegularSpaceDef)),
				By(regular.At(K, p), closedK, pPoint, outside),
				Named("u"))
			uFacts := a.Conjuncts(
				urysohn,
				"u is continuous",
				"u takes values in [0, 1]",
				"u vanishes at p",
				"u is one on K")
			uContinuous, uAtP, uOnK := uFacts[0], uFacts[2], uFacts[3]
			w, wDef := a.LetAs[Fun[Fun[SiteTensor[A, B], Real], Real]](
				"w", "λy:(site_tensor(A, B) → real). (u(y) + u(y)) - &1")
			oneReal := a.Have(
				"one is a point of the real line",
				"&1 ∈ ⋃real_topology",
				By(real_topology.RealSpace, set_basic.InUniv.At(a.TermAs[Real]("&1"))))
			doubled := a.Have(
				"u + u is continuous",
				"continuous_map(spectrum_topology(R, J), "+
					"    real_topology, "+
					"    λy:(site_tensor(A, B) → real). u(y) + u(y))",
				By(isTopology, uContinuous, real_valued.ContinuousRealAdd.At(topology, u, u)))
			constant := a.Have(
				"the constant one is continuous",
				"continuous_map(spectrum_topology(R, J), real_topology, λy:(site_tensor(A, B) → real). &1)",
				By(
					isTopology,
					oneReal,
					continuous.Constant.At(topology, a.TermAs[Set[Set[Real]]]("real_topology"), a.TermAs[Real]("&1"))))
			wContinuous := a.Have(
				"so w = 2u − 1 is continuous",
				"continuous_map(spectrum_topology(R, J), real_topology, w)",
				By(
					isTopology,
					wDef,
					doubled,
					constant,
					real_valued.ContinuousRealSub.At(
						topology,
						a.TermAs[Fun[Fun[SiteTensor[A, B], Real], Real]]("λy:(site_tensor(A, B) → real). u(y) + u(y)"),
						a.TermAs[Fun[Fun[SiteTensor[A, B], Real], Real]]("λy:(site_tensor(A, B) → real). &1"))))
			wAtP := a.Have(
				"w is −1 at p",
				"w(p) = -&1",
				ByArith(Normalized, wDef, uAtP))
			wOnK := a.Have(
				"w is 1 on K",
				"∀y:(site_tensor(A, B) → real). y ∈ K ⇒ w(y) = &1",
				ByArith(Normalized, wDef, uOnK))
			prices, pricesDef := a.LetAs[Set[Fun[Fun[SiteTensor[A, B], Real], Real]]](
				"priceFunctions",
				"{g:(site_tensor(A, B) → real) → real | "+
					"    ∃T:site_tensor(A, B). "+
					"        site_tensor_on(R, J, T) ∧ "+
					"        (∀x:(site_tensor(A, B) → real). x ∈ compact_spectrum(R, J) ⇒ g(x) = x(T) ∧ &0 < g(x))}")
			lattice := At(
				ctx.AtTypeVars(logLattice, TypeBinder.BindA[A](), TypeBinder.BindB[B]()), ring, J, prices)
			oneIn := a.Have(
				"the constant one is a price function",
				"(λx:(site_tensor(A, B) → real). &1) ∈ priceFunctions",
				By(R, finiteJ, nonempty, pricesDef, lattice))
			continuousPositive := a.Have(
				"price functions are continuous and positive on the space",
				Statement{
					Binders: "∀g:((site_tensor(A, B) → real) → real).",
					Hypotheses: []string{
						"g ∈ priceFunctions",
					},
					Conclusion: "continuous_map(spectrum_topology(R, J), real_topology, g) ∧ " +
						"(∀x:(site_tensor(A, B) → real). x ∈ ⋃spectrum_topology(R, J) ⇒ &0 < g(x))",
				},
				By(Normalized, R, finiteJ, nonempty, pricesDef, points, lattice))
			closedUnder := a.Have(
				"price functions are closed under sums and products",
				Statement{
					Binders: "∀g h:((site_tensor(A, B) → real) → real).",
					Hypotheses: []string{
						"g ∈ priceFunctions",
						"h ∈ priceFunctions",
					},
					Conclusion: "(λx:(site_tensor(A, B) → real). g(x) + h(x)) ∈ priceFunctions ∧ " +
						"(λx:(site_tensor(A, B) → real). g(x) * h(x)) ∈ priceFunctions",
				},
				By(R, finiteJ, nonempty, pricesDef, lattice))
			separating := a.Have(
				"price functions separate the points of the space",
				Statement{
					Binders: "∀x y:(site_tensor(A, B) → real).",
					Hypotheses: []string{
						"x ∈ ⋃spectrum_topology(R, J)",
						"y ∈ ⋃spectrum_topology(R, J)",
						"x ≠ y",
					},
					Conclusion: "∃g:((site_tensor(A, B) → real) → real). g ∈ priceFunctions ∧ g(x) ≠ g(y)",
				},
				By(Normalized, R, finiteJ, nonempty, pricesDef, points, lattice))
			tolerance := a.Have(
				"the tolerance one is positive",
				"&0 < &1",
				ByArith(Normalized))
			_, g, h, approximation := a.Obtain3As[Nat, Fun[Fun[SiteTensor[A, B], Real], Real], Fun[Fun[SiteTensor[A, B], Real], Real]](
				"the log-lattice separation approximates w within one "+
					"by a normalized log difference of two price functions",
				"∃m:num. ∃g h:((site_tensor(A, B) → real) → real). "+
					"    0 < m ∧ "+
					"    g ∈ priceFunctions ∧ "+
					"    h ∈ priceFunctions ∧ "+
					"    (∀x:(site_tensor(A, B) → real). "+
					"        x ∈ ⋃spectrum_topology(R, J) ⇒ |w(x) - (log(g(x)) - log(h(x))) / &m| < &1)",
				By(
					isTopology,
					compactSpace,
					oneIn,
					continuousPositive,
					closedUnder,
					separating,
					wContinuous,
					tolerance,
					spectral_separation.LogLatticeSeparation.At(topology, prices, w, a.TermAs[Real]("&1"))),
				Named("m", "g", "h"))
			approximates := a.Conjuncts(
				approximation,
				"m is positive",
				"g is a price function",
				"h is a price function",
				"the normalized log difference is within one of w")
			mPositive := a.Have(
				"the scale m is positive",
				"&0 < &m",
				ByArith(Normalized, approximates[0]))
			within := approximates[3]
			membership := a.Have(
				"a price function is evaluation at a tensor on J, positive on the normalized spectrum",
				"∀g:((site_tensor(A, B) → real) → real). "+
					"    g ∈ priceFunctions ⇔ "+
					"    ∃T:site_tensor(A, B). "+
					"        site_tensor_on(R, J, T) ∧ "+
					"        (∀x:(site_tensor(A, B) → real). x ∈ compact_spectrum(R, J) ⇒ g(x) = x(T) ∧ &0 < g(x))",
				BySets(Normalized, pricesDef))
			U, gRealized := a.ObtainAs[SiteTensor[A, B]](
				"g is evaluation at a tensor U on J",
				"∃U:site_tensor(A, B). "+
					"    site_tensor_on(R, J, U) ∧ "+
					"    (∀x:(site_tensor(A, B) → real). x ∈ compact_spectrum(R, J) ⇒ g(x) = x(U) ∧ &0 < g(x))",
				By(approximates[1], membership.At(g)),
				Named("U"))
			gParts := a.Conjuncts(
				gRealized,
				"U is a tensor on J",
				"g is evaluation at U, positive on the spectrum")
			onU, gEvaluates := gParts[0], gParts[1]
			T, hRealized := a.ObtainAs[SiteTensor[A, B]](
				"h is evaluation at a tensor T on J",
				"∃T:site_tensor(A, B). "+
					"    site_tensor_on(R, J, T) ∧ "+
					"    (∀x:(site_tensor(A, B) → real). x ∈ compact_spectrum(R, J) ⇒ h(x) = x(T) ∧ &0 < h(x))",
				By(approximates[2], membership.At(h)),
				Named("T"))
			hParts := a.Conjuncts(
				hRealized,
				"T is a tensor on J",
				"h is evaluation at T, positive on the spectrum")
			onT, hEvaluates := hParts[0], hParts[1]
			a.Show(
				"T and U separate p from K",
				Witness(T),
				Witness(U),
				SplitConjAll(
					Case(
						"T is a tensor on J",
						By(onT)),
					Case(
						"U is a tensor on J",
						By(onU)),
					Case(
						"both are positive on the normalized spectrum",
						By(Normalized, gEvaluates, hEvaluates)),
					Case(
						"w is −1 at p, so g is below h there",
						Derive(func(b *Argument) {
							nearAtP := b.Have(
								"the approximation at p",
								"|-&1 - (log(g(p)) - log(h(p))) / &m| < &1",
								By(within.At(p), wAtP, pPoint))
							below := b.Have(
								"so g(p) < h(p)",
								"g(p) < h(p)",
								By(
									nearAtP,
									normalized,
									mPositive,
									gEvaluates.At(p),
									hEvaluates.At(p),
									At(logEstimates, b.TermAs[Real]("g(p)"), b.TermAs[Real]("h(p)"), b.TermAs[Real]("&m"))))
							b.Show(
								"which is p(U) < p(T)",
								ByArith(Normalized, below, normalized, gEvaluates.At(p), hEvaluates.At(p)))
						})),
					Case(
						"w is 1 on K, so h is below g there",
						Derive(func(b *Argument) {
							x := b.FixAs[Fun[SiteTensor[A, B], Real]]("x")
							inK := b.Assume()
							xPoint := b.Have(
								"x is a point of the space",
								"x ∈ ⋃spectrum_topology(R, J)",
								BySets(Normalized, inK, inSpace))
							xNormal := b.Have(
								"so x is a normalized point",
								"x ∈ compact_spectrum(R, J)",
								By(Normalized, xPoint, points))
							nearAtX := b.Have(
								"the approximation at x",
								"|&1 - (log(g(x)) - log(h(x))) / &m| < &1",
								By(within.At(x), wOnK.At(x), inK, xPoint))
							below := b.Have(
								"so h(x) < g(x)",
								"h(x) < g(x)",
								By(
									nearAtX,
									xNormal,
									mPositive,
									gEvaluates.At(x),
									hEvaluates.At(x),
									At(logEstimates, b.TermAs[Real]("g(x)"), b.TermAs[Real]("h(x)"), b.TermAs[Real]("&m"))))
							b.Show(
								"which is x(T) < x(U)",
								ByArith(Normalized, below, xNormal, gEvaluates.At(x), hEvaluates.At(x)))
						}))))
		})
	}),
})}
