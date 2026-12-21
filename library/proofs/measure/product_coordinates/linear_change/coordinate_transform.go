package linear_change

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/measure/density_measure"
	"github.com/euc-ai/xugo/library/proofs/measure/measurable_function"
	"github.com/euc-ai/xugo/library/proofs/measure/measure_space"
	"github.com/euc-ai/xugo/library/proofs/measure/nonneg_integral"
	"github.com/euc-ai/xugo/library/proofs/measure/product_coordinates/product_coordinates"
	"github.com/euc-ai/xugo/library/proofs/real/extended_nonneg_real"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/measurable_space"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/topology/borel_space"
	"github.com/euc-ai/xugo/library/proofs/topology/continuous"
	"github.com/euc-ai/xugo/library/proofs/topology/real_valued"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean_topology"
	"github.com/euc-ai/xugo/library/proofs/vector/matrix"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
)

type coordinateTransformFacts struct {
	matrixLands, linearMeasurable, affineMeasurable *GoalStackNode
	weightsFromBoxes, massFromBoxes, affineWeight   *GoalStackNode
}

func coordinateTransforms(ctx *Script) coordinateTransformFacts {
	type vector = Fun[Nat, Real]
	type vectorMap = Fun[vector, vector]
	type vectorMeasure = Fun[Set[vector], ExtendedNonnegReal]
	translateContinuous := ctx.Lemma(Statement{
		Binders: "∀n:num. ∀F:((num → real) → num → real). ∀a:(num → real).",
		Hypotheses: []string{
			"continuous_map(«top»(n), «top»(n), F)",
			"vec⟨n⟩(&0, a)",
		},
		Conclusion: "continuous_map(«top»(n), «top»(n), «shift»(F, a))",
	}, func(
		arg *Argument,
		n *Expr[Nat],
		F *Arrow[vector, vector],
		a *Expr[vector],
		continuousMap, vectorShift Fact,
	) {
		top := arg.TermAs[Set[Set[vector]]]("«top»(n)")
		shifted := arg.TermAs[vectorMap]("«shift»(F, a)")
		coordinateData := arg.Have(
			"continuity gives the carrier condition and continuous coordinates",
			"(∀x:(num → real). x ∈ big_union(«top»(n)) ⇒ vec⟨n⟩(&0, F(x))) ∧ "+
				"(∀i:num. i < n ⇒ continuous_map(«top»(n), real_topology, λx:(num → real). F(x, i)))",
			By(
				continuousMap,
				euclidean_topology.EuclideanTopology.At(n),
				euclidean_topology.ContinuousIffCoordinates.At(n, top, F)))
		coordinates := arg.Conjuncts(
			coordinateData,
			"the image lies in the coordinate space",
			"each active coordinate is continuous")

		shiftedCoordinates := arg.Have(
			"the translate has the required carrier and continuous coordinates",
			"(∀x:(num → real). x ∈ big_union(«top»(n)) ⇒ vec⟨n⟩(&0, «shift»(F, a, x))) ∧ "+
				"(∀i:num. i < n ⇒ continuous_map(«top»(n), real_topology, λx:(num → real). «shift»(F, a, x, i)))",
			SplitConj(
				Case(
					"adding a padded vector keeps the image in the carrier",
					Derive(func(b *Argument) {
						x := b.FixAs[vector]("x")
						inSpace := b.Assume()
						b.Show(
							"the sum is padded at dimension n",
							By(
								inSpace,
								vectorShift,
								coordinates[0].At(x),
								At(vec_space.VecAdd.Read(real_ring.CommRing), n, b.TermAs[vector]("F(x)"), a)))
					})),
				Case(
					"each translated coordinate adds a constant",
					Derive(func(b *Argument) {
						i := b.FixAs[Nat]("i")
						below := b.Assume()
						b.Show(
							"the sum of the coordinate and a constant is continuous",
							Simp(Fwd(vec_space.VecAddDef)),
							By(
								below,
								coordinates[1].At(i),
								euclidean_topology.EuclideanTopology.At(n),
								euclidean_topology.ConstantContinuous.At(n, b.TermAs[Real]("a(i)")),
								real_valued.ContinuousRealAdd.At(top,
									b.TermAs[Fun[vector, Real]]("λx:(num → real). F(x, i)"),
									b.TermAs[Fun[vector, Real]]("λx:(num → real). a(i)"))))
					}))))
		arg.Show(
			"continuity is coordinatewise on the padded carrier",
			By(
				shiftedCoordinates,
				euclidean_topology.EuclideanTopology.At(n),
				euclidean_topology.ContinuousIffCoordinates.At(n, top, shifted)))
	})
	continuousBorel := ctx.Lemma(Statement{
		Binders:    "∀n:num. ∀F:((num → real) → num → real).",
		Hypotheses: []string{"continuous_map(«top»(n), «top»(n), F)"},
		Conclusion: "measurable_map(«space»(n), «borel»(n), «space»(n), «borel»(n), F)",
	}, func(a *Argument, n *Expr[Nat], F *Arrow[vector, vector], continuousMap Fact) {
		top := a.TermAs[Set[Set[vector]]]("«top»(n)")
		borelMap := a.Have(
			"a continuous coordinate map is a Borel map",
			"borel_map(«top»(n), «top»(n), F)",
			By(
				continuousMap,
				euclidean_topology.EuclideanTopology.At(n),
				borel_space.ContinuousMapBorel.At(top, top, F)))
		a.Show(
			"the Euclidean topology has the padded carrier",
			By(borelMap, borel_space.BorelMapDef.At(top, top, F), euclidean_topology.EuclideanSpace.At(n)))
	})
	matrixLands := ctx.Lemma(Statement{
		Binders:    "∀n:num. ∀M:(num → num → real). ∀x:(num → real).",
		Hypotheses: []string{"matrix_over(real_ring, n, M)"},
		Conclusion: "vec⟨n⟩(&0, «act»(n, M, x))",
	}, func(a *Argument, n *Expr[Nat], M *Arrow2[Nat, Nat, Real], x *Expr[vector], matrixOver Fact) {
		padded := a.Have(
			"the matrix is padded at size n",
			"matrix⟨n, n⟩(&0, M)",
			By(
				matrixOver,
				At(matrix.MatrixOverDef.Inst[Real](), a.Term("real_ring"), n, M),
				real_ring.RealRingDef))
		a.Show(
			"the matrix action vanishes past the active coordinates",
			By(padded, At(matrix.MatrixActVec.Read(real_ring.CommRing), n, n, M, x)))
	})
	linearContinuous := ctx.Lemma(Statement{
		Binders:    "∀n:num. ∀M:(num → num → real).",
		Hypotheses: []string{"matrix_over(real_ring, n, M)"},
		Conclusion: "continuous_map(«top»(n), «top»(n), «act»(n, M))",
	}, func(a *Argument, n *Expr[Nat], M *Arrow2[Nat, Nat, Real], matrixOver Fact) {
		lands := a.Have(
			"the matrix action takes values in the padded coordinate space",
			"∀x:(num → real). vec⟨n⟩(&0, «act»(n, M, x))",
			Derive(func(b *Argument) {
				x := b.FixAs[vector]("x")
				b.Show(
					"the matrix action has zero tail",
					By(matrixOver, At(matrixLands, n, M, x)))
			}))
		a.Show(
			"linearity gives continuity in Euclidean coordinates",
			By(
				lands,
				At(matrix.MatrixActLinear.Read(real_ring.CommRing), n, M),
				euclidean_topology.LinearContinuous.At(n, n, a.TermAs[vectorMap]("«act»(n, M)"))))
	})
	linearMeasurable := ctx.Lemma(Statement{
		Binders:    "∀n:num. ∀M:(num → num → real).",
		Hypotheses: []string{"matrix_over(real_ring, n, M)"},
		Conclusion: "measurable_map(«space»(n), «borel»(n), «space»(n), «borel»(n), «act»(n, M))",
	}, func(a *Argument, n *Expr[Nat], M *Arrow2[Nat, Nat, Real], matrixOver Fact) {
		a.Show(
			"the continuous matrix action is Borel measurable",
			By(
				matrixOver,
				At(linearContinuous, n, M),
				At(continuousBorel, n, a.TermAs[vectorMap]("«act»(n, M)"))))
	})
	affineMeasurable := ctx.Lemma(Statement{
		Binders: "∀n:num. ∀M:(num → num → real). ∀a:(num → real).",
		Hypotheses: []string{
			"matrix_over(real_ring, n, M)",
			"vec⟨n⟩(&0, a)",
		},
		Conclusion: "measurable_map(«space»(n), " +
			"    «borel»(n), " +
			"    «space»(n), " +
			"    «borel»(n), " +
			"    «shift»(«act»(n, M), a))",
	}, func(
		arg *Argument,
		n *Expr[Nat],
		M *Arrow2[Nat, Nat, Real],
		a *Expr[vector],
		matrixOver, padded Fact,
	) {
		arg.Show(
			"the translation of the continuous matrix action is Borel measurable",
			By(
				matrixOver,
				padded,
				At(linearContinuous, n, M),
				At(translateContinuous, n, arg.TermAs[vectorMap]("«act»(n, M)"), a),
				At(continuousBorel, n, arg.TermAs[vectorMap]("«shift»(«act»(n, M), a)"))))
	})

	weightsFromBoxes := ctx.Lemma(Statement{
		Binders: "∀n:num. ∀F:((num → real) → num → real). ∀c:real. ∀E:set(num → real).",
		Hypotheses: []string{
			"measurable_map(«space»(n), «borel»(n), «space»(n), «borel»(n), F)",
			"∀l u:(num → real). " +
				"    (∀i:num. i < n ⇒ l(i) ≤ u(i)) ⇒ " +
				"    extended_of_real(c) * " +
				"    product_lebesgue(n, preimage_on(«space»(n), F, euclidean_box⟨n⟩(l, u))) = " +
				"    extended_of_real(«volume»(n, l, u))",
			"E ∈ «borel»(n)",
		},
		Conclusion: "extended_of_real(c) * product_lebesgue(n, preimage_on(«space»(n), F, E)) = " +
			"product_lebesgue(n, E)",
	}, func(a *Argument, n *Expr[Nat], F *Arrow[vector, vector], c *Expr[Real], E *Expr[Set[vector]],
		measurable, boxWeights, event Fact) {
		space := a.TermAs[Set[vector]]("«space»(n)")
		events := a.TermAs[Set[Set[vector]]]("«borel»(n)")
		measure := a.TermAs[vectorMeasure]("product_lebesgue(n)")
		density := a.TermAs[Fun[vector, ExtendedNonnegReal]]("λx:(num → real). extended_of_real(c)")
		realWeight := a.TermAs[Fun[vector, Real]]("λx:(num → real). c")
		weight := a.TermAs[ExtendedNonnegReal]("extended_of_real(c)")
		weighted := a.TermAs[vectorMeasure](
			"«scaledMeasure»(«space»(n), «borel»(n), product_lebesgue(n), c)")
		push := a.TermAs[vectorMeasure](
			"pushforward_measure(«space»(n), " +
				"    «scaledMeasure»(«space»(n), «borel»(n), product_lebesgue(n), c), " +
				"    F)")
		sigma := product_coordinates.BorelSetsSigmaAlgebra.At(n)
		weightedMeasure := a.Have(
			"the constant density defines a Borel measure",
			"measure_on(«space»(n), "+
				"    «borel»(n), "+
				"    «scaledMeasure»(«space»(n), «borel»(n), product_lebesgue(n), c))",
			By(
				product_coordinates.ProductLebesgueMeasureOn.At(n),
				sigma,
				measurable_function.RealMeasurableConst.At(space, events, c),
				measurable_function.ExtendedMeasurableOfReal.At(space, events, realWeight),
				density_measure.DensityMeasure.At(space, events, measure, density)))
		pushedMeasure := a.Have(
			"the measurable map transports the weighted measure",
			"measure_on(«space»(n), "+
				"    «borel»(n), "+
				"    pushforward_measure(«space»(n), "+
				"        «scaledMeasure»(«space»(n), «borel»(n), product_lebesgue(n), c), "+
				"        F))",
			By(
				weightedMeasure,
				sigma,
				measurable,
				measure_space.PushforwardMeasure.At(space, events, weighted, space, events, F)))
		pushedMass := a.Have(
			"the transported mass is the weighted preimage mass",
			Statement{
				Binders: "∀J:set(num → real).",
				Hypotheses: []string{
					"J ∈ «borel»(n)",
				},
				Conclusion: "pushforward_measure(«space»(n), " +
					"    «scaledMeasure»(«space»(n), «borel»(n), product_lebesgue(n), c), " +
					"    F, " +
					"    J) = " +
					"extended_of_real(c) * product_lebesgue(n, preimage_on(«space»(n), F, J))",
			},
			Derive(func(b *Argument) {
				J := b.FixAs[Set[vector]]("J")
				inBorel := b.Assume()
				preimage := b.TermAs[Set[vector]]("preimage_on(«space»(n), F, J)")
				measurablePreimage := b.Have(
					"a Borel set pulls back to a Borel set",
					"preimage_on(«space»(n), F, J) ∈ «borel»(n)",
					By(inBorel, measurable, measurable_space.MeasurableMapDef.At(space, events, space, events, F)))
				b.Show(
					"integrating the constant density on the preimage gives its weighted mass",
					By(
						product_coordinates.ProductLebesgueMeasureOn.At(n),
						measurablePreimage,
						measure_space.PushforwardMeasureDef.At(space, weighted, F, J),
						density_measure.DensityMeasureDef.At(space, events, measure, density, preimage),
						nonneg_integral.NonnegIntegralIndicator.At(space, events, measure, preimage, weight)))
			}))
		pushedBoxes := a.Have(
			"the transported measure has the prescribed box volumes",
			Statement{
				Binders:    "∀l u:(num → real).",
				Hypotheses: []string{"∀i:num. i < n ⇒ l(i) ≤ u(i)"},
				Conclusion: "pushforward_measure(«space»(n), " +
					"    «scaledMeasure»(«space»(n), «borel»(n), product_lebesgue(n), c), " +
					"    F, " +
					"    euclidean_box⟨n⟩(l, u)) = " +
					"extended_of_real(«volume»(n, l, u))",
			},
			Derive(func(b *Argument) {
				l, u := b.FixAs[vector]("l"), b.FixAs[vector]("u")
				ordered := b.Assume()
				b.Show(
					"apply the given weight formula to the box",
					By(
						ordered,
						At(product_coordinates.BoxBorel, n, l, u),
						boxWeights.At(l, u),
						pushedMass.At(b.TermAs[Set[vector]]("euclidean_box⟨n⟩(l, u)"))))
			}))
		a.Show(
			"Borel measure uniqueness identifies the mass of the transported event",
			By(
				pushedMeasure,
				pushedBoxes,
				product_coordinates.BoxVolumeMeasureDef,
				product_coordinates.ProductLebesgueBoxVolume.At(n),
				event,
				pushedMass.At(E),
				product_coordinates.BoxMeasureUnique.At(n, push, measure, E)))
	})
	massFromBoxes := ctx.Lemma(Statement{
		Binders: "∀n:num. ∀F:((num → real) → num → real). ∀E:set(num → real).",
		Hypotheses: []string{
			"measurable_map(«space»(n), «borel»(n), «space»(n), «borel»(n), F)",
			"∀l u:(num → real). " +
				"    (∀i:num. i < n ⇒ l(i) ≤ u(i)) ⇒ " +
				"    product_lebesgue(n, preimage_on(«space»(n), F, euclidean_box⟨n⟩(l, u))) = " +
				"    extended_of_real(«volume»(n, l, u))",
			"E ∈ «borel»(n)",
		},
		Conclusion: "product_lebesgue(n, preimage_on(«space»(n), F, E)) = product_lebesgue(n, E)",
	}, func(
		a *Argument,
		n *Expr[Nat],
		F *Arrow[vector, vector],
		E *Expr[Set[vector]],
		measurable, boxMasses, event Fact,
	) {
		one := a.TermAs[ExtendedNonnegReal]("extended_of_real(&1)")
		weighted := a.Have(
			"each box keeps its volume under the weight one",
			Statement{
				Binders:    "∀l u:(num → real).",
				Hypotheses: []string{"∀i:num. i < n ⇒ l(i) ≤ u(i)"},
				Conclusion: "extended_of_real(&1) * " +
					"product_lebesgue(n, preimage_on(«space»(n), F, euclidean_box⟨n⟩(l, u))) = " +
					"extended_of_real(«volume»(n, l, u))",
			},
			Derive(func(b *Argument) {
				l, u := b.FixAs[vector]("l"), b.FixAs[vector]("u")
				ordered := b.Assume()
				mass := b.TermAs[ExtendedNonnegReal](
					"product_lebesgue(n, preimage_on(«space»(n), F, euclidean_box⟨n⟩(l, u)))")
				b.Show(
					"one times a mass is that mass",
					By(
						ordered,
						boxMasses.At(l, u),
						extended_nonneg_real.MulComm.At(one, mass),
						extended_nonneg_real.MulOne.At(mass)))
			}))
		preimage := a.TermAs[ExtendedNonnegReal]("product_lebesgue(n, preimage_on(«space»(n), F, E))")
		a.Show(
			"the weighted law at weight one",
			By(
				measurable,
				weighted,
				event,
				At(weightsFromBoxes, n, F, a.TermAs[Real]("&1"), E),
				extended_nonneg_real.MulComm.At(one, preimage),
				extended_nonneg_real.MulOne.At(preimage)))
	})
	translateMeasurable := ctx.Lemma(Statement{
		Binders:    "∀n:num. ∀a:(num → real).",
		Hypotheses: []string{"vec⟨n⟩(&0, a)"},
		Conclusion: "measurable_map(«space»(n), «borel»(n), «space»(n), «borel»(n), «translate»(a))",
	}, func(arg *Argument, n *Expr[Nat], a *Expr[vector], padded Fact) {
		top := arg.TermAs[Set[Set[vector]]]("«top»(n)")
		identity := arg.TermAs[vectorMap]("λx:(num → real). x")
		continuousIdentity := arg.Have(
			"the identity is continuous in the Euclidean topology",
			"continuous_map(«top»(n), «top»(n), λx:(num → real). x)",
			By(continuous.Identity.At(top), functions.IdentityApply))
		arg.Show(
			"translation is a shifted continuous identity",
			By(
				padded,
				continuousIdentity,
				At(translateContinuous, n, identity, a),
				At(continuousBorel, n, arg.TermAs[vectorMap]("«translate»(a)"))))
	})
	translateBox := ctx.Lemma(Statement{
		Binders:    "∀n:num. ∀a l u:(num → real).",
		Hypotheses: []string{"vec⟨n⟩(&0, a)"},
		Conclusion: "preimage_on(«space»(n), «translate»(a), euclidean_box⟨n⟩(l, u)) = " +
			"euclidean_box⟨n⟩(«minus»(l, a), «minus»(u, a))",
	}, func(arg *Argument, n *Expr[Nat], a, l, u *Expr[vector], padded Fact) {
		arg.Do(Simp(Fwd(set_basic.Extension), Fwd(functions.PreimageOnDef), Fwd(euclidean_topology.BoxDef)))
		x := arg.FixAs[vector]("x")
		arg.Iff()
		arg.Forward(
			"read translation as a shift of the two bounds",
			func(b *Argument, inPreimage Fact) {
				inSpace := b.Have(
					"the source point is padded",
					"vec⟨n⟩(&0, x)",
					BySets(inPreimage))
				bounds := b.Have(
					"all active coordinates satisfy the original bounds after translation",
					"∀i:num. i < n ⇒ l(i) ≤ «translate»(a, x, i) ∧ «translate»(a, x, i) < u(i)",
					BySets(inPreimage))
				shifted := b.Have(
					"subtract the shift from both bounds",
					"∀i:num. i < n ⇒ l(i) - a(i) ≤ x(i) ∧ x(i) < u(i) - a(i)",
					Derive(func(c *Argument) {
						i := c.FixAs[Nat]("i")
						below := c.Assume()
						c.Show(
							"the shifted bound is equivalent to the original bound on the translated point",
							ByArith(below, bounds.At(i), vec_space.VecAddDef))
					}))
				b.Show(
					"the point is in the box with shifted corners",
					BySets(inSpace, shifted))
			})
		arg.Backward(
			"add the shift to recover the original box bounds",
			func(b *Argument, inShifted Fact) {
				inSpace := b.Have(
					"the point in the shifted box is padded",
					"vec⟨n⟩(&0, x)",
					BySets(inShifted))
				sums := b.Have(
					"the translated point is padded",
					"vec⟨n⟩(&0, «translate»(a, x))",
					By(inSpace, padded, At(vec_space.VecAdd.Read(real_ring.CommRing), n, x, a)))
				bounds := b.Have(
					"the shifted corner bounds hold at each active coordinate",
					"∀i:num. i < n ⇒ l(i) - a(i) ≤ x(i) ∧ x(i) < u(i) - a(i)",
					BySets(inShifted))
				original := b.Have(
					"translation restores the original corner bounds",
					"∀i:num. i < n ⇒ l(i) ≤ «translate»(a, x, i) ∧ «translate»(a, x, i) < u(i)",
					Derive(func(c *Argument) {
						i := c.FixAs[Nat]("i")
						below := c.Assume()
						c.Show(
							"add the shift to the inequalities",
							ByArith(below, bounds.At(i), vec_space.VecAddDef))
					}))
				b.Show(
					"the translated point lies in the original box",
					BySets(inSpace, sums, original))
			})
	})
	translateMeasure := ctx.Lemma(Statement{
		Binders: "∀n:num. ∀a:(num → real). ∀E:set(num → real).",
		Hypotheses: []string{
			"vec⟨n⟩(&0, a)",
			"E ∈ «borel»(n)",
		},
		Conclusion: "product_lebesgue(n, preimage_on(«space»(n), «translate»(a), E)) = " +
			"product_lebesgue(n, E)",
	}, func(arg *Argument, n *Expr[Nat], a *Expr[vector], E *Expr[Set[vector]], padded, inBorel Fact) {
		translate := arg.TermAs[vectorMap]("«translate»(a)")
		boxes := arg.Have(
			"translation gives each box the same volume",
			Statement{
				Binders: "∀l u:(num → real).",
				Hypotheses: []string{
					"∀i:num. i < n ⇒ l(i) ≤ u(i)",
				},
				Conclusion: "product_lebesgue(n, " +
					"    preimage_on(«space»(n), «translate»(a), euclidean_box⟨n⟩(l, u))) = " +
					"extended_of_real(«volume»(n, l, u))",
			},
			Derive(func(b *Argument) {
				l, u := b.FixAs[vector]("l"), b.FixAs[vector]("u")
				ordered := b.Assume()
				corners := b.Have(
					"the shifted corners are ordered",
					"∀i:num. i < n ⇒ l(i) - a(i) ≤ u(i) - a(i)",
					Derive(func(c *Argument) {
						i := c.FixAs[Nat]("i")
						below := c.Assume()
						c.Show(
							"subtract the same shift from both corners",
							ByArith(below, ordered.At(i)))
					}))
				lengths := b.Have(
					"the side lengths stay the same",
					"(λi:num. u(i) - a(i) - (l(i) - a(i))) = λi:num. u(i) - l(i)",
					Funext(),
					Derive(func(c *Argument) {
						c.FixAs[Nat]("i")
						c.Show(
							"the shift cancels from the length",
							ByArith())
					}))
				b.Show(
					"the shifted box has the old volume",
					By(
						padded,
						corners,
						lengths,
						At(translateBox, n, a, l, u),
						At(
							product_coordinates.BoxMeasure,
							n,
							b.TermAs[vector]("«minus»(l, a)"),
							b.TermAs[vector]("«minus»(u, a)"))))
			}))
		arg.Show(
			"the box identity extends to every Borel event",
			By(padded, inBorel, boxes, At(translateMeasurable, n, a), At(massFromBoxes, n, translate, E)))
	})
	affineWeight := ctx.Lemma(Statement{
		Binders: "∀n:num. ∀M:(num → num → real). ∀a:(num → real). ∀E:set(num → real). ∀c:real.",
		Hypotheses: []string{
			"matrix_over(real_ring, n, M)",
			"vec⟨n⟩(&0, a)",
			"E ∈ «borel»(n)",
			"∀J:set(num → real). " +
				"    J ∈ «borel»(n) ⇒ " +
				"    extended_of_real(c) * product_lebesgue(n, preimage_on(«space»(n), «act»(n, M), J)) = " +
				"    product_lebesgue(n, J)",
		},
		Conclusion: "extended_of_real(c) * " +
			"product_lebesgue(n, preimage_on(«space»(n), «shift»(«act»(n, M), a), E)) = " +
			"product_lebesgue(n, E)",
	}, func(
		arg *Argument,
		n *Expr[Nat],
		M *Arrow2[Nat, Nat, Real],
		a *Expr[vector],
		E *Expr[Set[vector]],
		c *Expr[Real],
		matrixOver, padded, inBorel, linearWeight Fact,
	) {
		space := arg.TermAs[Set[vector]]("«space»(n)")
		events := arg.TermAs[Set[Set[vector]]]("«borel»(n)")
		translate := arg.TermAs[vectorMap]("«translate»(a)")
		preimage := arg.TermAs[Set[vector]]("preimage_on(«space»(n), «translate»(a), E)")
		preimageBorel := arg.Have(
			"pulling a Borel set back by translation gives a Borel set",
			"preimage_on(«space»(n), «translate»(a), E) ∈ «borel»(n)",
			By(
				padded,
				inBorel,
				At(translateMeasurable, n, a),
				measurable_space.MeasurableMapDef.At(space, events, space, events, translate)))
		lands := arg.Have(
			"the linear part lands in the coordinate carrier",
			"∀x:(num → real). vec⟨n⟩(&0, «act»(n, M, x))",
			Derive(func(b *Argument) {
				x := b.FixAs[vector]("x")
				b.Show(
					"matrix action has zero tail",
					By(matrixOver, At(matrixLands, n, M, x)))
			}))
		composition := arg.Have(
			"an affine preimage pulls back first by translation, then by the matrix",
			"preimage_on(«space»(n), «shift»(«act»(n, M), a), E) = "+
				"preimage_on(«space»(n), «act»(n, M), preimage_on(«space»(n), «translate»(a), E))",
			BySets(lands))
		arg.Show(
			"the matrix contributes the weight and translation preserves mass",
			By(
				composition,
				preimageBorel,
				padded,
				inBorel,
				linearWeight.At(preimage),
				At(translateMeasure, n, a, E)))
	})
	return coordinateTransformFacts{
		matrixLands: matrixLands, linearMeasurable: linearMeasurable, affineMeasurable: affineMeasurable,
		weightsFromBoxes: weightsFromBoxes, massFromBoxes: massFromBoxes, affineWeight: affineWeight,
	}
}
